import KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph
import KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ContDiff ENNReal NNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow bracket)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeObservedEnergyDensity)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (metricTwoSquare)
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalLinearPullbackKeepsTheActualCurvatureEnergyDensity

private abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
private abbrev Idx := Fin 4 × Fin 4

private def coeff (P : Mat) (a i : Idx) : ℝ := P a.1 i.1 * P a.2 i.2

private theorem coeff_mul (P Q : Mat) (a b : Idx) :
    (∑ i : Idx, coeff P a i * coeff Q i b) = coeff (P * Q) a b := by
  simp only [Fintype.sum_prod_type, coeff, Matrix.mul_apply]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem coeff_contract (P Q : Mat) (a b : Idx) :
    (∑ ij : Idx × Idx,
      coeff Q ij.1 ij.2 * (coeff P a ij.1 * coeff P b ij.2)) =
    coeff (P * (Q * Pᵀ)) a b := by
  rw [Fintype.sum_prod_type, ← coeff_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← coeff_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [coeff, Matrix.transpose_apply]
  ring

private theorem weighted_inner_expand {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P Q : Mat) (f : Idx → E) (ij : Idx × Idx) :
    coeff Q ij.1 ij.2 * inner ℝ
      (∑ a : Idx, coeff P a ij.1 • f a) (∑ b : Idx, coeff P b ij.2 • f b) =
    ∑ ab : Idx × Idx,
      (coeff Q ij.1 ij.2 * (coeff P ab.1 ij.1 * coeff P ab.2 ij.2)) *
        inner ℝ (f ab.1) (f ab.2) := by
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [sum_inner, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [inner_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

private theorem ordered_contraction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P Q : Mat) (f : Idx → E) :
    (∑ ij : Idx × Idx, coeff Q ij.1 ij.2 * inner ℝ
      (∑ a : Idx, coeff P a ij.1 • f a) (∑ b : Idx, coeff P b ij.2 • f b)) =
    ∑ ab : Idx × Idx, coeff (P * (Q * Pᵀ)) ab.1 ab.2 * inner ℝ (f ab.1) (f ab.2) := by
  simp only [weighted_inner_expand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ab _
  rw [← Finset.sum_mul, coeff_contract]

private theorem metric_pullback (P Q : Mat) (F Fp : Fin 4 → Fin 4 → V)
    (h : ∀ i j, Fp i j = ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • F a b) :
    metricTwoSquare Q Fp = metricTwoSquare (P * (Q * Pᵀ)) F := by
  let : InnerProductSpace ℝ V :=
    ASDAdjoint.instInnerProductSpaceRealSubtypeFrobeniusEndMemSubmoduleAdjointFiber ASDSectors.SU2Model
  unfold metricTwoSquare
  apply congrArg ((1 / 2 : ℝ) * ·)
  simpa only [Fintype.sum_prod_type, coeff, h] using
    (ordered_contraction (E := V) P Q (fun a => F a.1 a.2))

private theorem pullback_inverse (G P : Mat) (hP : P.det ≠ 0) :
    let H := Pᵀ * (G * P)
    H.PosDef → P * (H⁻¹ * Pᵀ) = G⁻¹ := by
  intro H hH
  have ht : IsUnit Pᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hP
  have hgp : G * P = (Pᵀ)⁻¹ * H := by
    dsimp only [H]
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ht, Matrix.one_mul]
  symm
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.mul_assoc, hgp, Matrix.mul_assoc, ← Matrix.mul_assoc H H⁻¹,
    Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hH.det_pos.ne'), Matrix.one_mul,
    Matrix.nonsing_inv_mul _ ht]

private theorem curvature_pullback (P : Mat) (A : Fin 4 → V) (J : Fin 4 → Fin 4 → V) :
    let Ap := fun i => ∑ a : Fin 4, P a i • A a
    let Jp := fun i j => ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • J a b
    ∀ i j, curvatureRow Ap Jp i j =
      ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • curvatureRow A J a b := by
  intro Ap Jp i j
  have hBracket : bracket (Ap i) (Ap j) = ∑ a : Fin 4, ∑ b : Fin 4,
      (P a i * P b j) • bracket (A a) (A b) := by
    calc
      _ = ∑ a : Fin 4, P a i • bracket (A a) (Ap j) := by
        change bracket.flip (Ap j) (∑ a : Fin 4, P a i • A a) = _
        simp only [map_sum, map_smul, ContinuousLinearMap.flip_apply]
      _ = _ := by
        simp only [Ap, map_sum, map_smul, Finset.smul_sum, smul_smul]
  have hReverse : Jp j i =
      ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • J b a := by
    change (∑ b : Fin 4, ∑ a : Fin 4, (P b j * P a i) • J b a) = _
    rw [Finset.sum_comm]
    simp only [mul_comm]
  simp only [curvatureRow]
  rw [hBracket, hReverse]
  simp only [Jp, smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]

theorem the_actual_linear_pullback_preserves_the_ordered_curvature_contraction_and_density :
  ∀ (G P : Matrix (Fin 4) (Fin 4) ℝ) (A : Fin 4 → V) (J : Fin 4 → Fin 4 → V),
    let H := Pᵀ * (G * P)
    let Ap := fun i => ∑ a : Fin 4, P a i • A a
    let Jp := fun i j => ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • J a b
    let F := curvatureRow A J
    let Fp := curvatureRow Ap Jp
    G.PosDef → P.det ≠ 0 →
    H.PosDef ∧
    (∀ i j, Fp i j = ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • F a b) ∧
    metricTwoSquare H⁻¹ Fp = metricTwoSquare G⁻¹ F ∧
    Real.sqrt H.det * (Real.sqrt (metricTwoSquare H⁻¹ Fp)) ^ 2 =
      |P.det| * (Real.sqrt G.det * (Real.sqrt (metricTwoSquare G⁻¹ F)) ^ 2) := by
  intro G P A J H Ap Jp F Fp hG hP
  have hH : H.PosDef := by
    simpa only [H, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      (hG.conjTranspose_mul_mul_same (B := P) (Matrix.mulVec_injective_of_det_ne_zero hP))
  have hcurv : ∀ i j, Fp i j = ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • F a b :=
    curvature_pullback P A J
  have hmetric : metricTwoSquare H⁻¹ Fp = metricTwoSquare G⁻¹ F := by
    rw [metric_pullback P H⁻¹ F Fp hcurv, pullback_inverse G P hP hH]
  have hdet : H.det = P.det ^ 2 * G.det := by
    dsimp only [H]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  refine ⟨hH, hcurv, hmetric, ?_⟩
  rw [hmetric, hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, mul_assoc]

end KnotHolonomy.ProofExecution20261113.OriginalLinearPullbackKeepsTheActualCurvatureEnergyDensity
