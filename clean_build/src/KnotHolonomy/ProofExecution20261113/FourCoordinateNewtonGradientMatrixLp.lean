import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonStrongLpExtension

noncomputable section

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory Set
open scoped Topology MeasureTheory ContDiff ENNReal BigOperators Matrix

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonGradientMatrixLp

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B360:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_366b08b68fbb_B360_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B360" then
    IO.FS.withFile "B360_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"


private def coefficient (k : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let ξ : Fin 4 → ℝ := Pi.single k (1 : ℝ)
  !![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
     -ξ 1,  ξ 0, -ξ 3,  ξ 2;
     -ξ 2,  ξ 3,  ξ 0, -ξ 1;
     -ξ 3, -ξ 2,  ξ 1,  ξ 0]

private theorem coefficient_abs (k a i : Fin 4) : |coefficient k a i| ≤ 1 := by
  fin_cases k <;> fin_cases a <;> fin_cases i <;>
    norm_num [coefficient, Pi.single_apply]

run_cmd recordBoundary "ACTUAL_LITERAL_FLAT_COEFFICIENT_BOUNDS_END"

section Assembly

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def assemble (A : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (T : Fin 4 → Fin 4 → V →L[ℝ] V) :
    (Fin 4 → V) →L[ℝ] (Fin 4 → Fin 4 → V) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.pi fun i =>
    ∑ k : Fin 4, ∑ a : Fin 4, A k a i • (T j k).comp (ContinuousLinearMap.proj a)

private theorem assemble_apply (A : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (T : Fin 4 → Fin 4 → V →L[ℝ] V) (f : Fin 4 → V) (j i : Fin 4) :
    assemble A T f j i = ∑ k : Fin 4, ∑ a : Fin 4, A k a i • T j k (f a) := by
  simp only [assemble, ContinuousLinearMap.pi_apply, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

private theorem assemble_norm (A : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (hA : ∀ k a i, |A k a i| ≤ 1) (T : Fin 4 → Fin 4 → V →L[ℝ] V)
    (B : ℝ) (hB : 0 ≤ B) (hT : ∀ j k, ‖T j k‖ ≤ B) :
    ‖assemble A T‖ ≤ 16 * B := by
  have hConst : 0 ≤ 16 * B := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hConst
  intro f
  have hPos : 0 ≤ (16 * B) * ‖f‖ := mul_nonneg hConst (norm_nonneg f)
  apply (pi_norm_le_iff_of_nonneg hPos).2
  intro j
  apply (pi_norm_le_iff_of_nonneg hPos).2
  intro i
  rw [assemble_apply]
  calc
    _ ≤ ∑ k : Fin 4, ∑ a : Fin 4, ‖A k a i • T j k (f a)‖ := by
      refine (norm_sum_le _ _).trans ?_
      exact Finset.sum_le_sum fun k _ => norm_sum_le _ _
    _ ≤ ∑ _k : Fin 4, ∑ _a : Fin 4, B * ‖f‖ := by
      apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro a _
      rw [norm_smul, Real.norm_eq_abs]
      calc
        _ ≤ 1 * ‖T j k (f a)‖ := mul_le_mul_of_nonneg_right (hA k a i) (norm_nonneg _)
        _ = ‖T j k (f a)‖ := one_mul _
        _ ≤ ‖T j k‖ * ‖f a‖ := (T j k).le_opNorm (f a)
        _ ≤ B * ‖f‖ := mul_le_mul (hT j k) (norm_le_pi_norm f a) (norm_nonneg _) hB
    _ = (16 * B) * ‖f‖ := by
      norm_num [Finset.sum_const, nsmul_eq_mul]
      ring

end Assembly

run_cmd recordBoundary "ACTUAL_FINITE_COORDINATE_OPERATOR_AND_SUP_NORM_END"

theorem original_newton_gradient_matrix_whole_lp :
    let μ : Measure E4 := volume;
      let H := Lp ℝ 2 μ;
      let A0 := (36 / (2 * Real.pi ^ 2)) * (32 : ℝ);
      let C := A0 * (2 * μ.real (Metric.ball (0 : E4) 1));
      let S0 := fun (ξ : Fin 4 → ℝ) =>
        (!![-ξ 0, -ξ 1, -ξ 2, -ξ 3;
           -ξ 1,  ξ 0, -ξ 3,  ξ 2;
           -ξ 2,  ξ 3,  ξ 0, -ξ 1;
           -ξ 3, -ξ 2,  ξ 1,  ξ 0] : Matrix (Fin 4) (Fin 4) ℝ);
      let A := fun k : Fin 4 => S0 (Pi.single k (1 : ℝ));
      ∃ (T : Fin 4 → Fin 4 → H →L[ℝ] H)
        (G₂ : (Fin 4 → H) →L[ℝ] (Fin 4 → Fin 4 → H)),
        (∀ j k : Fin 4, ‖T j k‖ ≤ 1 ∧
          ∀ f : E4 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ hf : MemLp f 2 μ,
            let Φ := fun x : E4 => -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹;
            let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
            let u := fun x : E4 => ∫ y : E4, Φ y * f (x - y) ∂μ;
            (fun x : E4 => (T j k (hf.toLp f)) x) =ᵐ[μ] D (D u k) j) ∧
        (∀ f : Fin 4 → H, ∀ j i : Fin 4, G₂ f j i =
          ∑ k : Fin 4, ∑ a : Fin 4, A k a i • T j k (f a)) ∧ ‖G₂‖ ≤ 16 ∧
        ∀ (p : ℝ) (hp : 2 < p),
          let q : ℝ := p / (p - 1);
          let K : ℝ := q * (2 * (689 + 4 * C) / (q - 1) + 4 / (2 - q));
          let r := ENNReal.ofReal p;
          letI : Fact (1 ≤ r) := ⟨by
            simpa only [ENNReal.ofReal_one] using
              (ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith))⟩;
          let F := Lp ℝ r μ;
          let L := (ENNReal.ofReal (K ^ (p / q))) ^ (1 / p);
          ∃ (S : Fin 4 → Fin 4 → F →L[ℝ] F)
            (G : (Fin 4 → F) →L[ℝ] (Fin 4 → Fin 4 → F)),
            (∀ j k : Fin 4, ‖S j k‖ ≤ L.toReal ∧
              ∀ (f : H) (hf : MemLp (fun x : E4 => f x) r μ),
                (fun x : E4 => S j k (hf.toLp (fun y : E4 => f y)) x) =ᵐ[μ]
                  fun x : E4 => T j k f x) ∧
            (∀ f : Fin 4 → F, ∀ j i : Fin 4, G f j i =
              ∑ k : Fin 4, ∑ a : Fin 4, A k a i • S j k (f a)) ∧ ‖G‖ ≤ 16 * L.toReal := by
  intro μ H A0 C S0 A
  have hCoeff : ∀ k a i : Fin 4, |A k a i| ≤ 1 := coefficient_abs
  have hScalar (j k : Fin 4) :=
    KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonStrongLpExtension.original_four_coordinate_newton_whole_lp_above_two
      k j
  choose T hT using hScalar
  let G₂ := assemble A T
  refine ⟨T, G₂, ?_, assemble_apply A T, ?_, ?_⟩
  · intro j k
    exact ⟨(hT j k).1, (hT j k).2.1⟩
  · simpa only [mul_one] using assemble_norm A hCoeff T 1 zero_le_one (fun j k => (hT j k).1)
  · intro p hp q K r F L
    let rFact : Fact (1 ≤ r) := ⟨by simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith))⟩
    have hScalarLp (j k : Fin 4) := (hT j k).2.2 p hp
    choose S hS using hScalarLp
    let G := assemble A S
    refine ⟨S, G, hS, assemble_apply A S, ?_⟩
    exact assemble_norm A hCoeff S L.toReal ENNReal.toReal_nonneg (fun j k => (hS j k).1)

run_cmd recordBoundary "ACTUAL_SAME_SCALAR_COMPONENTS_BOTH_WHOLE_MATRIX_OPERATORS_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonGradientMatrixLp
