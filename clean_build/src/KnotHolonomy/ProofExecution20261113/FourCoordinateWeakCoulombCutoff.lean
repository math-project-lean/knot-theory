import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakSobolevGraph
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false


namespace KnotHolonomy.ProofExecution20261113.FourCoordinateWeakCoulombCutoff

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113
open MeasureTheory Set Filter
open scoped _root_.Topology MeasureTheory ContDiff ENNReal NNReal BigOperators Matrix


private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B389:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_d7a179da1d76_B389_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B389" then
    IO.FS.withFile "B389_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev chartVolume : Measure E4 := volume

private abbrev directional (f : E4 → ℝ) (j : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ f x (basis j)

private theorem directional_smooth {f : E4 → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin 4) :
    ContDiff ℝ ∞ (directional f j) :=
  (ContinuousLinearMap.apply ℝ ℝ (basis j)).contDiff.comp (hf.fderiv_right (by simp))

private theorem directional_compact {f : E4 → ℝ} (hf : HasCompactSupport f) (j : Fin 4) :
    HasCompactSupport (directional f j) :=
  HasCompactSupport.fderiv_apply ℝ hf (basis j)

private theorem directional_mul {f g : E4 → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (j : Fin 4) (x : E4) :
    directional (fun y => f y * g y) j x =
      f x * directional g j x + directional f j x * g x := by
  unfold directional
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

private theorem memLp_compact_multiplier {O : Set E4} {p r : ENNReal} (hpr : p ≤ r)
    {χ u : E4 → ℝ}
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hχO : tsupport χ ⊆ O)
    (hu : MemLp u r (chartVolume.restrict O)) :
    MemLp (fun x : E4 => χ x * u x) p chartVolume := by
  let K := tsupport χ
  have hK : IsCompact K := hχc
  have hKmeas : MeasurableSet K := (isClosed_tsupport χ).measurableSet
  let : IsFiniteMeasure (chartVolume.restrict K) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hK.measure_lt_top⟩
  have huK : MemLp u r (chartVolume.restrict K) :=
    hu.mono_measure (Measure.restrict_mono_set chartVolume hχO)
  have hup : MemLp u p (chartVolume.restrict K) := huK.mono_exponent hpr
  have hχTop : MemLp χ ⊤ chartVolume := hχ.memLp_of_hasCompactSupport hχc
  have hχK : MemLp χ ⊤ (chartVolume.restrict K) := hχTop.mono_measure Measure.restrict_le_self
  have hProduct : MemLp (fun x : E4 => χ x * u x) p (chartVolume.restrict K) :=
    hχK.fun_mul hup
  have hInd : K.indicator (fun x : E4 => χ x * u x) = fun x : E4 => χ x * u x := by
    funext x
    by_cases hx : x ∈ K
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, zero_mul]
  rw [← hInd]
  exact (memLp_indicator_iff_restrict hKmeas).mpr hProduct

run_cmd recordBoundary "TRUE_COMPACT_MULTIPLIER_AND_DIRECTIONAL_PRODUCT_END"

private theorem holder_integrable {p p' : ENNReal} [ENNReal.HolderConjugate p p']
    {u v : E4 → ℝ} (hu : MemLp u p chartVolume) (hv : MemLp v p' chartVolume) :
    Integrable (fun x : E4 => u x * v x) chartVolume :=
  memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hu hv)

private theorem cutoff_weak_scalar_test {p p' r r' : ENNReal}
    [ENNReal.HolderConjugate p p'] [ENNReal.HolderConjugate r r']
    {O : Set E4} {χ u v : E4 → ℝ} (j : Fin 4)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχO : tsupport χ ⊆ O)
    (hU : MemLp (fun x : E4 => χ x * u x) r chartVolume)
    (hV : MemLp (fun x : E4 => χ x * v x) p chartVolume)
    (hCross : MemLp (fun x : E4 => directional χ j x * u x) p chartVolume)
    (hLocal : ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ O →
      (∫ x : E4, v x * ψ x ∂(chartVolume.restrict O)) =
        -(∫ x : E4, u x * directional ψ j x ∂(chartVolume.restrict O)))
    (φ : E4 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    Integrable (fun x : E4 => (χ x * v x + directional χ j x * u x) * φ x) chartVolume ∧
    Integrable (fun x : E4 => (χ x * u x) * directional φ j x) chartVolume ∧
      (∫ x : E4, (χ x * v x + directional χ j x * u x) * φ x ∂chartVolume) =
        -(∫ x : E4, (χ x * u x) * directional φ j x ∂chartVolume) := by
  have hφp : MemLp φ p' chartVolume := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hDφ : MemLp (directional φ j) r' chartVolume :=
    (directional_smooth hφ j).continuous.memLp_of_hasCompactSupport (directional_compact hφc j)
  have hL : Integrable (fun x : E4 => (χ x * v x) * φ x) chartVolume :=
    holder_integrable hV hφp
  have hR : Integrable (fun x : E4 => (χ x * u x) * directional φ j x) chartVolume :=
    holder_integrable hU hDφ
  have hC : Integrable (fun x : E4 => (directional χ j x * u x) * φ x) chartVolume :=
    holder_integrable hCross hφp
  have hNewLeft : Integrable (fun x : E4 => (χ x * v x + directional χ j x * u x) * φ x)
      chartVolume := by
    apply holder_integrable (p := p) _ hφp
    exact hV.add hCross
  let ψ : E4 → ℝ := fun x => χ x * φ x
  have hψ : ContDiff ℝ ∞ ψ := hχ.mul hφ
  have hψc : HasCompactSupport ψ := hχc.mul_right
  have hψO : tsupport ψ ⊆ O := tsupport_mul_subset_left.trans hχO
  have hEq := hLocal ψ hψ hψc hψO
  have hFullLeft : (∫ x : E4, v x * ψ x ∂(chartVolume.restrict O)) =
      ∫ x : E4, v x * ψ x ∂chartVolume :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun h => hx (hψO h)))
  have hFullRight : (∫ x : E4, u x * directional ψ j x ∂(chartVolume.restrict O)) =
      ∫ x : E4, u x * directional ψ j x ∂chartVolume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hOutside : x ∉ tsupport ψ := fun h => hx (hψO h)
    have hDzero : fderiv ℝ ψ x = 0 := fderiv_of_notMem_tsupport ℝ hOutside
    simp only [directional, hDzero, zero_apply, mul_zero]
  have hLeftForm :
      (fun x : E4 => v x * ψ x) = (fun x : E4 => (χ x * v x) * φ x) := by
    funext x
    dsimp [ψ]
    ring
  have hRightForm :
      (fun x : E4 => u x * directional ψ j x) =
        (fun x : E4 => (χ x * u x) * directional φ j x + (directional χ j x * u x) * φ x) := by
    funext x
    change u x * directional (fun y => χ y * φ y) j x = _
    rw [directional_mul hχ hφ]
    ring
  rw [hFullLeft, hFullRight, hLeftForm, hRightForm, integral_add hR hC] at hEq
  refine ⟨hNewLeft, hR, ?_⟩
  have hNewLeftForm : (fun x : E4 => (χ x * v x + directional χ j x * u x) * φ x) =
      (fun x : E4 => (χ x * v x) * φ x + (directional χ j x * u x) * φ x) := by
    funext x
    exact add_mul _ _ _
  rw [hNewLeftForm, integral_add hL hC]
  linarith only [hEq]

run_cmd recordBoundary "ORIGINAL_LOCAL_TEST_TO_GLOBAL_WEAK_LEIBNIZ_END"

theorem original_weak_coulomb_cutoff_graph_and_commutator :
    let μ : Measure E4 := volume;
      let S := fun (ξ : Fin 4 → ℝ) =>
        (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
           -ξ 1,  ξ 0, -ξ 3,  ξ 2;
           -ξ 2,  ξ 3,  ξ 0, -ξ 1;
           -ξ 3, -ξ 2,  ξ 1,  ξ 0] : Matrix (Fin 4) (Fin 4) ℝ);
      let A := fun k : Fin 4 => S (Pi.single k (1 : ℝ));
      let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
      ∀ (p p' r r' : ENNReal)
        [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ r)] [Fact (1 ≤ r')]
        [ENNReal.HolderConjugate p p'] [ENNReal.HolderConjugate r r'],
        p ≤ r →
        let X := FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph p p' r r';
        ∀ (O : Set E4), IsOpen O → ∀ (χ : E4 → ℝ),
          ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ O →
          ∀ (u : Fin 4 → E4 → ℝ) (v : Fin 4 → Fin 4 → E4 → ℝ),
            (∀ i : Fin 4, MemLp (u i) r (μ.restrict O)) →
            (∀ j i : Fin 4, MemLp (v j i) p (μ.restrict O)) →
            (∀ (i j : Fin 4) (φ : E4 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
              tsupport φ ⊆ O →
                Integrable (fun x : E4 => v j i x * φ x) (μ.restrict O) ∧
                Integrable (fun x : E4 => u i x * D φ j x) (μ.restrict O) ∧
                (∫ x : E4, v j i x * φ x ∂(μ.restrict O)) =
                  -(∫ x : E4, u i x * D φ j x ∂(μ.restrict O))) →
            ∃ w : X,
              (∀ i : Fin 4, (fun x : E4 => (WithLp.ofLp w.1).1 i x) =ᵐ[μ]
                (fun x : E4 => χ x * u i x)) ∧
              (∀ j i : Fin 4, (fun x : E4 => (WithLp.ofLp w.1).2 j i x) =ᵐ[μ]
                (fun x : E4 => χ x * v j i x + D χ j x * u i x)) ∧
              (∀ a : Fin 4,
                (fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4, A j a i * (WithLp.ofLp w.1).2 j i x) =ᵐ[μ]
                (fun x : E4 =>
                  χ x * (∑ j : Fin 4, ∑ i : Fin 4, A j a i * v j i x) +
                  (∑ j : Fin 4, ∑ i : Fin 4, A j a i * D χ j x * u i x))) := by
  intro μ S A D p p' r r' hp hp' hr hr' hpp hrr hpr X O hO χ hχ hχc hχO u v hu hv hLocal
  have huCut (i : Fin 4) : MemLp (fun x : E4 => χ x * u i x) r μ :=
    memLp_compact_multiplier le_rfl hχ.continuous hχc hχO (hu i)
  have hvCut (j i : Fin 4) : MemLp (fun x : E4 => χ x * v j i x) p μ :=
    memLp_compact_multiplier le_rfl hχ.continuous hχc hχO (hv j i)
  have hCross (j i : Fin 4) : MemLp (fun x : E4 => D χ j x * u i x) p μ :=
    memLp_compact_multiplier hpr (directional_smooth hχ j).continuous (directional_compact hχc j)
      ((tsupport_fderiv_apply_subset ℝ (basis j)).trans hχO) (hu i)
  have hJetCut (j i : Fin 4) : MemLp (fun x : E4 => χ x * v j i x + D χ j x * u i x) p μ :=
    (hvCut j i).add (hCross j i)
  let uCut (i : Fin 4) : Lp ℝ r μ := (huCut i).toLp (fun x => χ x * u i x)
  let vCut (j i : Fin 4) : Lp ℝ p μ := (hJetCut j i).toLp (fun x => χ x * v j i x + D χ j x * u i x)
  have hUValue (i : Fin 4) : (fun x : E4 => uCut i x) =ᵐ[μ] (fun x : E4 => χ x * u i x) :=
    (huCut i).coeFn_toLp
  have hVValue (j i : Fin 4) :
      (fun x : E4 => vCut j i x) =ᵐ[μ] (fun x : E4 => χ x * v j i x + D χ j x * u i x) :=
    (hJetCut j i).coeFn_toLp
  let z := WithLp.toLp 1 (uCut, vCut)
  have hz : z ∈ X := by
    apply (FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph_value p p' r r' z).mpr
    intro i j φ hφ hφc
    have hRaw := cutoff_weak_scalar_test (p := p) (p' := p') (r := r) (r' := r')
      j hχ hχc hχO (huCut i) (hvCut j i) (hCross j i)
      (fun ψ hψ hψc hψO => (hLocal i j ψ hψ hψc hψO).2.2) φ hφ hφc
    have hVTest : (fun x : E4 => vCut j i x * φ x) =ᵐ[μ]
        (fun x : E4 => (χ x * v j i x + D χ j x * u i x) * φ x) :=
      (hVValue j i).mono fun x hx => congrArg (· * φ x) hx
    have hUTest : (fun x : E4 => uCut i x * D φ j x) =ᵐ[μ]
        (fun x : E4 => (χ x * u i x) * D φ j x) :=
      (hUValue i).mono fun x hx => congrArg (· * D φ j x) hx
    refine ⟨hRaw.1.congr hVTest.symm, hRaw.2.1.congr hUTest.symm, ?_⟩
    exact (integral_congr_ae hVTest).trans <|
      hRaw.2.2.trans (congrArg Neg.neg (integral_congr_ae hUTest).symm)
  refine ⟨⟨z, hz⟩, hUValue, hVValue, ?_⟩
  intro a
  have hAll : ∀ᵐ x : E4 ∂μ, ∀ j i, vCut j i x = χ x * v j i x + D χ j x * u i x :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun i => hVValue j i
  filter_upwards [hAll] with x hx
  change (∑ j : Fin 4, ∑ i : Fin 4, A j a i * vCut j i x) =
    χ x * (∑ j : Fin 4, ∑ i : Fin 4, A j a i * v j i x) +
      (∑ j : Fin 4, ∑ i : Fin 4, A j a i * D χ j x * u i x)
  have hFactor : (∑ j : Fin 4, ∑ i : Fin 4, A j a i * (χ x * v j i x)) =
      χ x * (∑ j : Fin 4, ∑ i : Fin 4, A j a i * v j i x) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  calc
    _ = (∑ j : Fin 4, ∑ i : Fin 4, A j a i * (χ x * v j i x)) +
        (∑ j : Fin 4, ∑ i : Fin 4, A j a i * D χ j x * u i x) := by
      simp only [hx, mul_add, Finset.sum_add_distrib, mul_assoc]
    _ = _ := by rw [hFactor]

run_cmd recordBoundary "EXACT_ORIGINAL_GLOBAL_GRAPH_AND_COULOMB_CUTOFF_COMMUTATOR_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateWeakCoulombCutoff

set_option linter.ambiguousOpen false
