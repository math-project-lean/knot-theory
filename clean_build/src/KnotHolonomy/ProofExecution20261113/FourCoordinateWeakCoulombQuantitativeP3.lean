import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakSobolevGraph
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakCoulombPerturbationNamespaced
import KnotHolonomy.ProofExecution20261113.FourCoordinateCoulombIntoWeakSobolevGraph
import KnotHolonomy.ProofExecution20261113.FourCoordinateWeakSobolevCoulombInjectivity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

local instance KnotHolonomy.ProofExecution20261113.FourCoordinateWeakCoulombQuantitativeP3.b407FactOneLeTop : Fact (1 ≤ (⊤ : ENNReal)) := ⟨le_top⟩

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateWeakCoulombQuantitativeP3

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open KnotHolonomy.ProofExecution20261113
open MeasureTheory Set Filter
open scoped _root_.Topology MeasureTheory ContDiff ENNReal NNReal BigOperators Matrix


private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B407:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_6b1241427973_B407_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B407" then
    IO.FS.withFile "B407_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"


private abbrev EVolume : Measure E4 := volume
private abbrev Coefficients := Fin 4 → Matrix (Fin 4) (Fin 4) ℝ

private def colorLift {m : ℕ} {V U : Type} [NormedAddCommGroup V] [NormedAddCommGroup U]
    [NormedSpace ℝ V] [NormedSpace ℝ U] (T : V →L[ℝ] U) :
    (Fin m → V) →L[ℝ] (Fin m → U) :=
  ContinuousLinearMap.pi fun c : Fin m => T.comp (ContinuousLinearMap.proj (R := ℝ) c)

private abbrev Graph (p p' r r' : ENNReal)
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ r)] [Fact (1 ≤ r')]
    [ENNReal.HolderConjugate p p'] [ENNReal.HolderConjugate r r'] :=
  FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph p p' r r'

private abbrev FlatInjective (A : Coefficients) (p p' r r' : ENNReal)
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ r)] [Fact (1 ≤ r')]
    [ENNReal.HolderConjugate p p'] [ENNReal.HolderConjugate r r'] : Prop :=
  ∀ u v : Graph p p' r r',
    (∀ a : Fin 4,
      (fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4, A j a i * (WithLp.ofLp u.val).2 j i x) =ᵐ[EVolume]
        fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4, A j a i * (WithLp.ofLp v.val).2 j i x) →
    u = v

private theorem flat_injective_of_real (A : Coefficients) (p p' r r' : ENNReal)
    [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ r)] [Fact (1 ≤ r')]
    [ENNReal.HolderConjugate p p'] [ENNReal.HolderConjugate r r']
    (s : ℝ) (he : ENNReal.ofReal s = r)
    (h : letI : Fact (1 ≤ ENNReal.ofReal s) := ⟨he.symm ▸ (Fact.out : 1 ≤ r)⟩
         letI : ENNReal.HolderConjugate (ENNReal.ofReal s) r' :=
           he.symm ▸ inferInstanceAs (ENNReal.HolderConjugate r r')
         FlatInjective A p p' (ENNReal.ofReal s) r') :
    FlatInjective A p p' r r' := by
  subst r
  exact h

private theorem graph_norm_from_perturbation {U V : Type}
    [NormedAddCommGroup U] [NormedAddCommGroup V] [NormedSpace ℝ U] [NormedSpace ℝ V]
    (T : V →L[ℝ] U) (P : U →L[ℝ] V) (C K : ℝ)
    (hT : ‖T‖ ≤ C) (hC : 0 ≤ C) (hP : ‖P‖ ≤ K) (hK : C * K ≤ (1 / 2 : ℝ))
    (f : V) (v : U) (hv : v = T (f + P v)) :
    ‖v‖ ≤ 2 * C * ‖f‖ := by
  have hPv : ‖P v‖ ≤ K * ‖v‖ :=
    (P.le_opNorm v).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg v))
  have hSum : ‖f + P v‖ ≤ ‖f‖ + K * ‖v‖ :=
    (norm_add_le _ _).trans (add_le_add_right hPv _)
  have hCut : ‖v‖ ≤ C * ‖f‖ + (1 / 2 : ℝ) * ‖v‖ := calc
    ‖v‖ = ‖T (f + P v)‖ := congrArg norm hv
    _ ≤ ‖T‖ * ‖f + P v‖ := T.le_opNorm _
    _ ≤ C * ‖f + P v‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg _)
    _ ≤ C * (‖f‖ + K * ‖v‖) := mul_le_mul_of_nonneg_left hSum hC
    _ = C * ‖f‖ + (C * K) * ‖v‖ := by rw [mul_add, mul_assoc]
    _ ≤ C * ‖f‖ + (1 / 2 : ℝ) * ‖v‖ :=
      add_le_add_right (mul_le_mul_of_nonneg_right hK (norm_nonneg v)) _
  linarith only [hCut]

run_cmd recordBoundary "ACTUAL_GRAPH_INJECTIVITY_TRANSPORT_AND_HALF_BOUND_END"

set_option linter.unusedVariables false in
theorem original_weak_coulomb_p3_uniform_graph_bound :
    let μ : Measure E4 := volume;
      let S := fun (ξ : Fin 4 → ℝ) =>
        (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
           -ξ 1,  ξ 0, -ξ 3,  ξ 2;
           -ξ 2,  ξ 3,  ξ 0, -ξ 1;
           -ξ 3, -ξ 2,  ξ 1,  ξ 0] : Matrix (Fin 4) (Fin 4) ℝ);
      let A := fun k : Fin 4 => S (Pi.single k (1 : ℝ));
      let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
      ∀ (p₂' p₃' r₄' r₁₂' : ENNReal)
        [Fact (1 ≤ (3 : ENNReal))] [Fact (1 ≤ (4 : ENNReal))] [Fact (1 ≤ (12 : ENNReal))]
        [Fact (1 ≤ p₂')] [Fact (1 ≤ p₃')] [Fact (1 ≤ r₄')] [Fact (1 ≤ r₁₂')]
        [ENNReal.HolderConjugate 2 p₂'] [ENNReal.HolderConjugate 3 p₃']
        [ENNReal.HolderConjugate 4 r₄'] [ENNReal.HolderConjugate 12 r₁₂']
        [ENNReal.HolderTriple ⊤ 2 2] [ENNReal.HolderTriple ⊤ 3 3]
        [ENNReal.HolderTriple 4 4 2] [ENNReal.HolderTriple 4 12 3],
        let X₃ := FourCoordinateWeakSobolevGraph.originalFourCoordinateWeakSobolevGraph 3 p₃' 12 r₁₂';
        ∀ (m : ℕ),
          let U₃ := Fin m → X₃;
          let V₃ := Fin m → Fin 4 → Lp ℝ 3 μ;
          let L := fun (u : U₃) (c : Fin m) (a : Fin 4) (x : E4) =>
            ∑ j : Fin 4, ∑ i : Fin 4, A j a i * (WithLp.ofLp (u c).1).2 j i x;
          ∃ C : ℝ, 0 < C ∧
          ∀ (K : Set E4), IsCompact K →
          ∀ (E : Fin m → Fin 4 → Fin m → Fin 4 → Fin 4 → Lp ℝ ⊤ μ)
            (B : Fin m → Fin 4 → Fin m → Fin 4 → Lp ℝ 4 μ)
            (M_E M_B : ℝ), 0 ≤ M_E → 0 ≤ M_B →
            (∀ c a d j i, ‖E c a d j i‖ ≤ M_E) → (∀ c a d i, ‖B c a d i‖ ≤ M_B) →
            (∀ c a d j i, (fun x : E4 => E c a d j i x) =ᵐ[μ.restrict Kᶜ] (0 : E4 → ℝ)) →
            (∀ c a d i, (fun x : E4 => B c a d i x) =ᵐ[μ.restrict Kᶜ] (0 : E4 → ℝ)) →
            C * ((m : ℝ) * (16 * M_E + 4 * M_B)) ≤ (1 / 2 : ℝ) →
            ∀ (f : V₃) (v : U₃),
              (∀ c a, L v c a =ᵐ[μ] (fun x : E4 => f c a x +
                (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4,
                  E c a d j i x * (WithLp.ofLp (v d).1).2 j i x) -
                (∑ d : Fin m, ∑ i : Fin 4, B c a d i x * (WithLp.ofLp (v d).1).1 i x))) →
              ‖v‖ ≤ 2 * C * ‖f‖ := by
  intro μ S A D p₂' p₃' r₄' r₁₂' hp₃ hr₄ hr₁₂ hp₂' hp₃' hr₄' hr₁₂'
    hpp₂ hpp₃ hrr₄ hrr₁₂ htTop₂ htTop₃ htProd₂ htProd₃ X₃ m U₃ V₃ L
  obtain ⟨_, _, _, q₃, _, g₃, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hWeak₃, _, _, _, _, t₃, _, ht₃, _, _⟩ :=
    FourCoordinateCoulombIntoWeakSobolevGraph.original_common_coulomb_into_weak_sobolev_graph
      p₂' p₃' r₄' r₁₂'
  let T₃ : V₃ →L[ℝ] U₃ := colorLift t₃
  have hT₃Val (f : V₃) (c : Fin m) :
      (T₃ f c).val = WithLp.toLp 1 (q₃ (f c), g₃ (f c)) := ht₃ (f c)
  have hFlat (f : V₃) (c : Fin m) (a : Fin 4) :
      L (T₃ f) c a =ᵐ[μ] fun x : E4 => f c a x := by
    change (fun x : E4 => ∑ j : Fin 4, ∑ i : Fin 4,
      A j a i * (WithLp.ofLp (T₃ f c).val).2 j i x) =ᵐ[μ] _
    rw [hT₃Val f c]
    exact (hWeak₃ (f c)).2 a
  have hInject : FlatInjective A 3 p₃' 12 r₁₂' := by
    have e : ENNReal.ofReal (12 : ℝ) = (12 : ENNReal) := ENNReal.ofReal_ofNat 12
    let hOfRealFact : Fact (1 ≤ ENNReal.ofReal (12 : ℝ)) :=
      ⟨e.symm ▸ (Fact.out : 1 ≤ (12 : ENNReal))⟩
    let hOfRealHolder : ENNReal.HolderConjugate (ENNReal.ofReal (12 : ℝ)) r₁₂' :=
      e.symm ▸ inferInstanceAs (ENNReal.HolderConjugate 12 r₁₂')
    exact flat_injective_of_real A 3 p₃' 12 r₁₂' 12 e
      (FourCoordinateWeakSobolevCoulombInjectivity.original_weak_sobolev_coulomb_green_and_injective
        3 p₃' 12 r₁₂' (by norm_num)).2
  run_tac do
    let _ ← recordBoundary "ACTUAL_COLOR_RIGHT_INVERSE_AND_INJECTIVITY_READY"
    pure ()
  let C : ℝ := ‖T₃‖ + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (norm_nonneg T₃) zero_lt_one
  have hTC : ‖T₃‖ ≤ C := le_add_of_nonneg_right zero_le_one
  refine ⟨C, hC, ?_⟩
  intro K hK E B M_E M_B hME hMB hNormE hNormB hSuppE hSuppB hSmall f v hEquation
  obtain ⟨P, hPBound, hP⟩ :=
    FourCoordinateWeakCoulombPerturbationNamespaced.original_finite_color_weak_coulomb_perturbation
      3 p₃' 12 r₁₂' m K hK E B M_E M_B hME hMB hNormE hNormB hSuppE hSuppB
  run_tac do
    let _ ← recordBoundary "ACTUAL_P3_METRIC_POTENTIAL_PERTURBATION_READY"
    pure ()
  have hSum (c : Fin m) (a : Fin 4) :
      (fun x : E4 => (f + P v) c a x) =ᵐ[μ] (fun x : E4 => f c a x +
        (∑ d : Fin m, ∑ j : Fin 4, ∑ i : Fin 4,
          E c a d j i x * (WithLp.ofLp (v d).1).2 j i x) -
        (∑ d : Fin m, ∑ i : Fin 4, B c a d i x * (WithLp.ofLp (v d).1).1 i x)) := by
    have hAdd : (fun x : E4 => (f + P v) c a x) =ᵐ[μ]
        (fun x : E4 => f c a x + P v c a x) :=
      Lp.coeFn_add (f c a) (P v c a)
    filter_upwards [hAdd, (hP v c a).1] with x hAddAt hPAt
    change P v c a x = _ at hPAt
    calc
      (f + P v) c a x = f c a x + P v c a x := hAddAt
      _ = _ := by rw [hPAt, add_sub_assoc]
  run_tac do
    let _ ← recordBoundary "EXACT_SIGNED_LP_SUM_READOUT_READY"
    pure ()
  have hv : v = T₃ (f + P v) := by
    funext c
    exact hInject (v c) (T₃ (f + P v) c) fun a =>
      (hEquation c a).trans ((hSum c a).symm.trans (hFlat (f + P v) c a).symm)
  exact graph_norm_from_perturbation T₃ P C ((m : ℝ) * (16 * M_E + 4 * M_B))
    hTC hC.le hPBound hSmall f v hv

run_cmd recordBoundary "SAME_ORIGINAL_P3_GRAPH_UNIFORM_ESTIMATE_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateWeakCoulombQuantitativeP3

set_option linter.ambiguousOpen false
set_option linter.unusedVariables false
