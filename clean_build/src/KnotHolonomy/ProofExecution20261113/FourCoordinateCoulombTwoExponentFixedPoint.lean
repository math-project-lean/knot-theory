import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakSobolevGraph
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.MetricSpace.Contracting

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false


namespace KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombTwoExponentFixedPoint

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113
open MeasureTheory Set Filter
open scoped _root_.Topology MeasureTheory ContDiff ENNReal NNReal BigOperators Matrix


private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B381:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4e5d198c012a_B381_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B381" then
    IO.FS.withFile "B381_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev roundChartMeasure : Measure E4 := volume

private theorem affine_contraction {U V : Type}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : V →L[ℝ] U) (P : U →L[ℝ] V) (f : V)
    (hSmall : ‖T‖₊ * ‖P‖₊ < 1) :
    ContractingWith (‖T‖₊ * ‖P‖₊) (fun w => T (f + P w)) := by
  refine ⟨hSmall, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  change ‖T (f + P x) - T (f + P y)‖ ≤
    (↑(‖T‖₊ * ‖P‖₊) : ℝ) * ‖x - y‖
  have hSub : (f + P x) - (f + P y) = P (x - y) := by
    rw [P.map_sub]
    abel
  rw [← T.map_sub, hSub]
  calc
    ‖T (P (x - y))‖ ≤ ‖T‖ * ‖P (x - y)‖ := T.le_opNorm _
    _ ≤ ‖T‖ * (‖P‖ * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left (P.le_opNorm _) (norm_nonneg _)
    _ = _ := by simp only [NNReal.coe_mul, coe_nnnorm, mul_assoc]

run_cmd recordBoundary "ACTUAL_AFFINE_CONTRACTION_END"

private theorem compact_memLp_two {K : Set E4} (hK : IsCompact K) {f : E4 → ℝ}
    (hf : MemLp f 3 roundChartMeasure)
    (hSupp : f =ᵐ[roundChartMeasure.restrict Kᶜ] (0 : E4 → ℝ)) :
    MemLp f 2 roundChartMeasure := by
  let : IsFiniteMeasure (roundChartMeasure.restrict K) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hK.measure_lt_top⟩
  have hKmeas := hK.isClosed.measurableSet
  have hK3 : MemLp f 3 (roundChartMeasure.restrict K) :=
    hf.mono_measure Measure.restrict_le_self
  have hK2 : MemLp f 2 (roundChartMeasure.restrict K) := hK3.mono_exponent (by norm_num)
  have hOutside : ∀ᵐ x ∂roundChartMeasure, x ∈ Kᶜ → f x = 0 :=
    (ae_restrict_iff' hKmeas.compl).1 hSupp
  have hIndicator : K.indicator f =ᵐ[roundChartMeasure] f := by
    filter_upwards [hOutside] with x hx
    by_cases hMem : x ∈ K
    · exact indicator_of_mem hMem f
    · rw [indicator_of_notMem hMem f, hx hMem]
  change eLpNorm f 2 roundChartMeasure < ⊤
  calc
    eLpNorm f 2 roundChartMeasure = eLpNorm (K.indicator f) 2 roundChartMeasure :=
      eLpNorm_congr_ae hIndicator.symm
    _ = eLpNorm f 2 (roundChartMeasure.restrict K) := eLpNorm_indicator_eq_eLpNorm_restrict hKmeas
    _ < ⊤ := hK2.eLpNorm_lt_top

run_cmd recordBoundary "ACTUAL_COMPACTLY_SUPPORTED_L3_TO_L2_END"

private abbrev ChartInput (m : ℕ) (p : ENNReal) :=
  Fin m → Fin 4 → Lp ℝ p roundChartMeasure

private abbrev sourceAgrees {m : ℕ} (g₂ : ChartInput m 2) (g₃ : ChartInput m 3) : Prop :=
  ∀ c a, (fun x : E4 => g₂ c a x) =ᵐ[roundChartMeasure] (fun x : E4 => g₃ c a x)

private abbrev sourceSupported {m : ℕ} (K : Set E4) (g₃ : ChartInput m 3) : Prop :=
  ∀ c a, (fun x : E4 => g₃ c a x) =ᵐ[roundChartMeasure.restrict Kᶜ] (0 : E4 → ℝ)

private theorem paired_affine_fixed_points {U₂ U₃ : Type}
    [NormedAddCommGroup U₂] [NormedSpace ℝ U₂] [CompleteSpace U₂]
    [NormedAddCommGroup U₃] [NormedSpace ℝ U₃] [CompleteSpace U₃]
    [Fact (1 ≤ (3 : ENNReal))] {m : ℕ} {K : Set E4} (hK : IsCompact K)
    (same : U₂ → U₃ → Prop)
    (T₂ : ChartInput m 2 →L[ℝ] U₂) (T₃ : ChartInput m 3 →L[ℝ] U₃)
    (P₂ : U₂ →L[ℝ] ChartInput m 2) (P₃ : U₃ →L[ℝ] ChartInput m 3)
    (hSmall₂ : ‖T₂‖₊ * ‖P₂‖₊ < 1) (hSmall₃ : ‖T₃‖₊ * ‖P₃‖₊ < 1)
    (hRight : ∀ g₂ g₃, sourceAgrees g₂ g₃ → sourceSupported K g₃ → same (T₂ g₂) (T₃ g₃))
    (hPerturb : ∀ u₂ u₃, same u₂ u₃ → sourceAgrees (P₂ u₂) (P₃ u₃))
    (hPerturbSupported : ∀ u₃, sourceSupported K (P₃ u₃))
    (f₂ : ChartInput m 2) (f₃ : ChartInput m 3)
    (hForcing : sourceAgrees f₂ f₃) (hForcingSupported : sourceSupported K f₃) :
    ∃ (w₂ : U₂) (w₃ : U₃),
      w₂ = T₂ (f₂ + P₂ w₂) ∧ w₃ = T₃ (f₃ + P₃ w₃) ∧ same w₂ w₃ ∧
      (∀ v₂ : U₂, v₂ = T₂ (f₂ + P₂ v₂) → v₂ = w₂) ∧
      (∀ v₃ : U₃, v₃ = T₃ (f₃ + P₃ v₃) → v₃ = w₃) := by
  let F₂ : U₂ → U₂ := fun w => T₂ (f₂ + P₂ w)
  let F₃ : U₃ → U₃ := fun w => T₃ (f₃ + P₃ w)
  have c₂ : ContractingWith (‖T₂‖₊ * ‖P₂‖₊) F₂ := affine_contraction T₂ P₂ f₂ hSmall₂
  have c₃ : ContractingWith (‖T₃‖₊ * ‖P₃‖₊) F₃ := affine_contraction T₃ P₃ f₃ hSmall₃
  let w₂ : U₂ := ContractingWith.fixedPoint F₂ c₂
  let w₃ : U₃ := ContractingWith.fixedPoint F₃ c₃
  have hw₂ : F₂ w₂ = w₂ := c₂.fixedPoint_isFixedPt
  have hw₃ : F₃ w₃ = w₃ := c₃.fixedPoint_isFixedPt
  let g₃ : ChartInput m 3 := f₃ + P₃ w₃
  have hg₃Supported : sourceSupported K g₃ := by
    intro c a
    have hAdd := (Lp.coeFn_add (f₃ c a) (P₃ w₃ c a)).filter_mono
      (ae_mono (Measure.restrict_le_self (s := Kᶜ)))
    filter_upwards [hAdd, hForcingSupported c a, hPerturbSupported w₃ c a] with x hx hf hp
    change (f₃ c a + P₃ w₃ c a) x = 0
    change (f₃ c a + P₃ w₃ c a) x = f₃ c a x + P₃ w₃ c a x at hx
    rw [hx, show f₃ c a x = 0 from hf, show P₃ w₃ c a x = 0 from hp, add_zero]
  have hg₃Mem (c : Fin m) (a : Fin 4) : MemLp (fun x : E4 => g₃ c a x) 2 roundChartMeasure :=
    compact_memLp_two hK (Lp.memLp (g₃ c a)) (hg₃Supported c a)
  let g₂ : ChartInput m 2 := fun c a => (hg₃Mem c a).toLp (fun x : E4 => g₃ c a x)
  have hgAgree : sourceAgrees g₂ g₃ := fun c a => (hg₃Mem c a).coeFn_toLp
  let v₂ : U₂ := T₂ g₂
  have hw₃Input : T₃ g₃ = w₃ := hw₃
  have hSame : same v₂ w₃ := by
    have h := hRight g₂ g₃ hgAgree hg₃Supported
    rw [hw₃Input] at h
    exact h
  have hPerturbAgree := hPerturb v₂ w₃ hSame
  have hInput₂ : g₂ = f₂ + P₂ v₂ := by
    funext c a
    apply Lp.ext
    have hAdd₂ := Lp.coeFn_add (f₂ c a) (P₂ v₂ c a)
    have hAdd₃ := Lp.coeFn_add (f₃ c a) (P₃ w₃ c a)
    filter_upwards [hgAgree c a, hForcing c a, hPerturbAgree c a, hAdd₂, hAdd₃] with
      x hg hf hp hTwo hThree
    change g₂ c a x = (f₂ c a + P₂ v₂ c a) x
    change g₂ c a x = (f₃ c a + P₃ w₃ c a) x at hg
    change (f₂ c a + P₂ v₂ c a) x = f₂ c a x + P₂ v₂ c a x at hTwo
    change (f₃ c a + P₃ w₃ c a) x = f₃ c a x + P₃ w₃ c a x at hThree
    rw [hg, hTwo, hThree, hf, hp]
  have hv₂ : F₂ v₂ = v₂ := congrArg T₂ hInput₂.symm
  have hEq : v₂ = w₂ := c₂.fixedPoint_unique' hv₂ hw₂
  refine ⟨w₂, w₃, hw₂.symm, hw₃.symm, ?_, ?_, ?_⟩
  · rw [← hEq]
    exact hSame
  · intro u hu
    exact c₂.fixedPoint_unique' hu.symm hw₂
  · intro u hu
    exact c₃.fixedPoint_unique' hu.symm hw₃


run_cmd recordBoundary "ACTUAL_PAIRED_BANACH_FIXED_POINTS_AND_AE_TRANSFER_END"

attribute [local irreducible]
  FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph

private theorem complete_original_color_graph
    (p p' r r' : ENNReal)
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ r)] [Fact (1 ≤ r')]
    [ENNReal.HolderConjugate p p'] [ENNReal.HolderConjugate r r'] (m : ℕ) :
    CompleteSpace
      (Fin m → ↥(FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph p p' r r')) := by
  let : CompleteSpace (FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph p p' r r') :=
    (FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph_closed_complete_unique
      p p' r r').2.1
  infer_instance

run_cmd recordBoundary "ACTUAL_COMPLETE_ORIGINAL_COLOR_GRAPH_END"

theorem original_two_exponent_weak_coulomb_fixed_points :
    let μ : Measure E4 := volume;
      ∀ (p₂' p₃' r₄' r₁₂' : ENNReal)
        [Fact (1 ≤ (3 : ENNReal))] [Fact (1 ≤ (4 : ENNReal))] [Fact (1 ≤ (12 : ENNReal))]
        [Fact (1 ≤ p₂')] [Fact (1 ≤ p₃')] [Fact (1 ≤ r₄')] [Fact (1 ≤ r₁₂')]
        [ENNReal.HolderConjugate 2 p₂'] [ENNReal.HolderConjugate 3 p₃']
        [ENNReal.HolderConjugate 4 r₄'] [ENNReal.HolderConjugate 12 r₁₂'],
        let X₂ := FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph 2 p₂' 4 r₄';
        let X₃ := FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph 3 p₃' 12 r₁₂';
        ∀ (m : ℕ) (K : Set E4), IsCompact K →
          let V₂ := Fin m → Fin 4 → Lp ℝ 2 μ;
          let V₃ := Fin m → Fin 4 → Lp ℝ 3 μ;
          let U₂ := Fin m → X₂;
          let U₃ := Fin m → X₃;
          let agrees := fun (g₂ : V₂) (g₃ : V₃) =>
            ∀ c a, (fun x : E4 => g₂ c a x) =ᵐ[μ] (fun x : E4 => g₃ c a x);
          let supported := fun (g₃ : V₃) =>
            ∀ c a, (fun x : E4 => g₃ c a x) =ᵐ[μ.restrict Kᶜ] (0 : E4 → ℝ);
          let same := fun (u₂ : U₂) (u₃ : U₃) =>
            (∀ c i, (fun x : E4 => (WithLp.ofLp (u₂ c).1).1 i x) =ᵐ[μ]
              (fun x : E4 => (WithLp.ofLp (u₃ c).1).1 i x)) ∧
            (∀ c j i, (fun x : E4 => (WithLp.ofLp (u₂ c).1).2 j i x) =ᵐ[μ]
              (fun x : E4 => (WithLp.ofLp (u₃ c).1).2 j i x));
          ∀ (T₂ : V₂ →L[ℝ] U₂) (T₃ : V₃ →L[ℝ] U₃)
            (P₂ : U₂ →L[ℝ] V₂) (P₃ : U₃ →L[ℝ] V₃),
            ‖T₂‖₊ * ‖P₂‖₊ < 1 → ‖T₃‖₊ * ‖P₃‖₊ < 1 →
            (∀ (g₂ : V₂) (g₃ : V₃), agrees g₂ g₃ → supported g₃ → same (T₂ g₂) (T₃ g₃)) →
            (∀ (u₂ : U₂) (u₃ : U₃), same u₂ u₃ → agrees (P₂ u₂) (P₃ u₃)) →
            (∀ u₃ : U₃, supported (P₃ u₃)) →
            ∀ (f₂ : V₂) (f₃ : V₃), agrees f₂ f₃ → supported f₃ →
              ∃ (w₂ : U₂) (w₃ : U₃),
                w₂ = T₂ (f₂ + P₂ w₂) ∧ w₃ = T₃ (f₃ + P₃ w₃) ∧ same w₂ w₃ ∧
                (∀ v₂ : U₂, v₂ = T₂ (f₂ + P₂ v₂) → v₂ = w₂) ∧
                (∀ v₃ : U₃, v₃ = T₃ (f₃ + P₃ v₃) → v₃ = w₃) := by
  intro μ p₂' p₃' r₄' r₁₂' h3 h4 h12 hp₂' hp₃' hr₄' hr₁₂' hpp₂ hpp₃ hrr₄ hrr₁₂
    X₂ X₃ m K hK V₂ V₃ U₂ U₃ agrees supported same T₂ T₃ P₂ P₃ hSmall₂ hSmall₃
    hRight hPerturb hPerturbSupported f₂ f₃ hForcing hForcingSupported
  let c₂ : CompleteSpace U₂ := complete_original_color_graph 2 p₂' 4 r₄' m
  let c₃ : CompleteSpace U₃ := complete_original_color_graph 3 p₃' 12 r₁₂' m
  let n₂ : NormedAddCommGroup U₂ := inferInstance
  let s₂ : NormedSpace ℝ U₂ := inferInstance
  let n₃ : NormedAddCommGroup U₃ := inferInstance
  let s₃ : NormedSpace ℝ U₃ := inferInstance
  let solve := @paired_affine_fixed_points U₂ U₃ n₂ s₂ c₂ n₃ s₃ c₃ h3 m K hK same
  let withOps := solve T₂ T₃ P₂ P₃
  let withSmallness := withOps hSmall₂ hSmall₃
  let withComparison := withSmallness hRight hPerturb hPerturbSupported
  have hResult := withComparison f₂ f₃ hForcing hForcingSupported
  exact hResult

run_cmd recordBoundary "EXACT_TWO_FIXED_POINTS_WITH_SHARED_COORDINATES_AND_DERIVATIVES_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombTwoExponentFixedPoint

set_option linter.ambiguousOpen false
