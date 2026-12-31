import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit
import KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapWindowsShareTheirActualSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball V)
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 15000000
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
open scoped BoundedContinuousFunction
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open OriginalGoodBallCoulombHasItsSameHolderFields (WholeWeakRow)
set_option maxHeartbeats 34000000
set_option maxRecDepth 18000
set_option maxHeartbeats 56000000
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra (the_actual_adjoint_matrix_read_has_its_skew_trace_projection)
set_option maxHeartbeats 47000000
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra (the_actual_su2_matrix_algebra_has_its_real_continuous_maps)
set_option maxHeartbeats 68000000
set_option maxHeartbeats 92000000
set_option maxRecDepth 28000

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoClassicalGaugesOfTheSameSamplesCancelThePhysicalRowsBeforeEstimation

private theorem ordered_product_first_jet
    {X : Set E4}
    {P Y : E4 → Matrix2}
    (hX : IsOpen X)
    (hP : ContDiffOn ℝ 1 P X)
    (hY : ContDiffOn ℝ 1 Y X) :
    ContDiffOn ℝ 1 (fun z => P z * Y z) X ∧
    ∀ z ∈ X, ∀ v : E4,
      fderiv ℝ (fun x => P x * Y x) z v =
        P z * fderiv ℝ Y z v + fderiv ℝ P z v * Y z := by
  obtain ⟨mulR, _, _, hmul, _, _, _⟩ :=
    the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  let L : E4 → Matrix2 →L[ℝ] Matrix2 := fun x => mulR (P x)
  have hL : ContDiffOn ℝ 1 L X :=
    mulR.contDiff.comp_contDiffOn hP
  have hprod : (fun x => P x * Y x) = (fun x => L x (Y x)) := by
    funext x
    exact (hmul (P x) (Y x)).symm
  rw [hprod]
  refine ⟨hL.clm_apply hY, ?_⟩
  intro z hz v
  have hneigh : X ∈ 𝓝 z := hX.mem_nhds hz
  have hdP : DifferentiableAt ℝ P z :=
    (hP.differentiableOn_one z hz).differentiableAt hneigh
  have hdY : DifferentiableAt ℝ Y z :=
    (hY.differentiableOn_one z hz).differentiableAt hneigh
  have hleft :
      HasFDerivAt L (mulR.comp (fderiv ℝ P z)) z :=
    mulR.hasFDerivAt.comp z hdP.hasFDerivAt
  have heval :
      HasFDerivAt (fun x => L x (Y x))
        ((L z).comp (fderiv ℝ Y z) +
          (mulR.comp (fderiv ℝ P z)).flip (Y z)) z :=
    hleft.clm_apply hdY.hasFDerivAt
  rw [heval.fderiv]
  have hright_action :
      ((L z).comp (fderiv ℝ Y z)) v =
        P z * fderiv ℝ Y z v :=
    hmul (P z) (fderiv ℝ Y z v)
  have hleft_action :
      ((mulR.comp (fderiv ℝ P z)).flip (Y z)) v =
        fderiv ℝ P z v * Y z :=
    hmul (fderiv ℝ P z v) (Y z)
  rw [_root_.add_apply, hright_action, hleft_action]

private theorem two_entry_product_estimate
    (A B : Matrix2) :
    ‖A * B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  have hA (i k : Fin 2) : ‖A i k‖ ≤ ‖A‖ :=
    (Matrix.norm_le_iff (norm_nonneg A)).mp le_rfl i k
  have hB (k j : Fin 2) : ‖B k j‖ ≤ ‖B‖ :=
    (Matrix.norm_le_iff (norm_nonneg B)).mp le_rfl k j
  have hnonneg : 0 ≤ (2 : ℝ) * ‖A‖ * ‖B‖ :=
    mul_nonneg (mul_nonneg zero_le_two (norm_nonneg A)) (norm_nonneg B)
  apply (Matrix.norm_le_iff hnonneg).mpr
  intro i j
  have hterm (k : Fin 2) :
      ‖A i k * B k j‖ ≤ ‖A‖ * ‖B‖ := by
    calc
      ‖A i k * B k j‖ = ‖A i k‖ * ‖B k j‖ :=
        norm_mul _ _
      _ ≤ ‖A‖ * ‖B k j‖ :=
        mul_le_mul_of_nonneg_right (hA i k)
          (norm_nonneg (B k j))
      _ ≤ ‖A‖ * ‖B‖ :=
        mul_le_mul_of_nonneg_left (hB k j)
          (norm_nonneg A)
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  calc
    ‖A i 0 * B 0 j + A i 1 * B 1 j‖ ≤
        ‖A i 0 * B 0 j‖ + ‖A i 1 * B 1 j‖ :=
      norm_add_le _ _
    _ ≤ ‖A‖ * ‖B‖ + ‖A‖ * ‖B‖ :=
      add_le_add (hterm 0) (hterm 1)
    _ = 2 * ‖A‖ * ‖B‖ := by ring

/-- The diagonal of the right inverse identity controls both entries
in each row. This estimate also applies to the adjoint of a unitary. -/
private theorem row_unitary_entrywise_bound
    {U : Matrix2}
    (hu : U * star U = 1) :
    ‖U‖ ≤ 1 := by
  apply (Matrix.norm_le_iff zero_le_one).mpr
  intro i j
  have hdiag := congrArg (fun C : Matrix2 => (C i i).re) hu
  change ((U * Uᴴ) i i).re = ((1 : Matrix2) i i).re at hdiag
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq, Fin.sum_univ_two, Complex.add_re,
    Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.one_re] at hdiag
  have hrow :
      ‖U i 0‖ ^ 2 + ‖U i 1‖ ^ 2 = 1 := by
    simp only [Complex.sq_norm, Complex.normSq_apply]
    nlinarith only [hdiag]
  have hfirst : ‖U i 0‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
    calc
      ‖U i 0‖ ^ 2 ≤ ‖U i 0‖ ^ 2 + ‖U i 1‖ ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      _ = 1 := hrow
      _ = (1 : ℝ) ^ 2 := (one_pow 2).symm
  have hsecond : ‖U i 1‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
    calc
      ‖U i 1‖ ^ 2 ≤ ‖U i 0‖ ^ 2 + ‖U i 1‖ ^ 2 :=
        le_add_of_nonneg_left (sq_nonneg _)
      _ = 1 := hrow
      _ = (1 : ℝ) ^ 2 := (one_pow 2).symm
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  exact Fin.cases (motive := fun k => ‖U i k‖ ^ 2 ≤ (1 : ℝ) ^ 2) hfirst (fun k => by
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    exact hsecond) j

/-- The product rule is used on the open set where the two gauges are
defined. The equality with the first gauge is needed only as a germ. -/
private theorem comparison_first_jet
    {X : Set E4}
    (hX : IsOpen X)
    (u Q : E4 → Matrix2)
    (hu : ContDiffOn ℝ 1 u X)
    (hQ : ContDiffOn ℝ 1 Q X)
    (hg : ∀ z ∈ X, u z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      Q z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    let H := fun z => u z * star (Q z)
    ContDiffOn ℝ 1 H X ∧
    (∀ z ∈ X, H z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      ‖H z‖ ≤ 1 ∧ H z * Q z = u z) ∧
    ∀ z ∈ X, ∀ v : E4,
      H z * fderiv ℝ Q z v + fderiv ℝ H z v * Q z =
        fderiv ℝ u z v := by
  intro H
  obtain ⟨_, starR, _, _, hstar, _, _⟩ :=
    the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  have hQstar : ContDiffOn ℝ 1 (fun z => star (Q z)) X := by
    have heq : (fun z => star (Q z)) = starR ∘ Q := by
      funext z
      exact (hstar (Q z)).symm
    rw [heq]
    exact starR.contDiff.comp_contDiffOn hQ
  have hH : ContDiffOn ℝ 1 H X :=
    (ordered_product_first_jet hX hu hQstar).1
  have hvalues : ∀ z ∈ X, H z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      ‖H z‖ ≤ 1 ∧ H z * Q z = u z := by
    intro z hz
    obtain ⟨huG, hQG⟩ := hg z hz
    let q : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨Q z, hQG⟩
    have hQinv : star (Q z) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
      (star q).property
    have hHG : H z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
      (Matrix.specialUnitaryGroup (Fin 2) ℂ).mul_mem huG hQinv
    have hQR : star (Q z) * Q z = 1 := hQG.1.1
    refine ⟨hHG, row_unitary_entrywise_bound hHG.1.2, ?_⟩
    change u z * star (Q z) * Q z = u z
    rw [mul_assoc, hQR, mul_one]
  refine ⟨hH, hvalues, ?_⟩
  intro z hz v
  have hlocal : (fun y => H y * Q y) =ᶠ[𝓝 z] u := by
    filter_upwards [hX.mem_nhds hz] with y hy
    exact (hvalues y hy).2.2
  calc
    H z * fderiv ℝ Q z v + fderiv ℝ H z v * Q z =
        fderiv ℝ (fun y => H y * Q y) z v :=
      ((ordered_product_first_jet hX hH hQ).2 z hz v).symm
    _ = fderiv ℝ u z v := by rw [hlocal.fderiv_eq]

/-- Keep the common right factor until both appearances of the physical
row have disappeared. No bound on that row is used. -/
private theorem cancel_common_physical_row
    (u Q H A W B du dQ dH : Matrix2)
    (hunit : Q * star Q = 1)
    (hvalue : H * Q = u)
    (hjet : H * dQ + dH * Q = du)
    (hu : du = u * A - W * u)
    (hQ : dQ + B * Q = Q * A) :
    dH = H * B - W * H := by
  have htransport :
      H * dQ + (H * B - W * H) * Q = u * A - W * u := by
    calc
      H * dQ + (H * B - W * H) * Q =
          H * dQ + (H * B * Q - W * H * Q) := by
        rw [sub_mul]
      _ = (H * dQ + H * (B * Q)) - W * (H * Q) := by
        rw [mul_assoc H B Q, mul_assoc W H Q, add_sub_assoc]
      _ = H * (dQ + B * Q) - W * (H * Q) := by
        rw [mul_add]
      _ = H * (Q * A) - W * (H * Q) := by rw [hQ]
      _ = u * A - W * u := by rw [← mul_assoc H Q A, hvalue]
  have hright : dH * Q = (H * B - W * H) * Q :=
    add_left_cancel ((hjet.trans hu).trans htransport.symm)
  calc
    dH = dH * (Q * star Q) := by rw [hunit, mul_one]
    _ = dH * Q * star Q := (mul_assoc _ _ _).symm
    _ = (H * B - W * H) * Q * star Q := by rw [hright]
    _ = H * B - W * H := by rw [mul_assoc, hunit, mul_one]

theorem the_actual_coulomb_to_aligned_comparison_cancels_the_original_connection_and_controls_each_derivative :
  ∀ (X : Set E4) (A W B : ℕ → Fin 4 → E4 → V) (u Q : ℕ → E4 → Matrix2),
    let e := S4StereographicMetric.basis
    let H := fun n z => u n z * star (Q n z)
    IsOpen X →
    (∀ n, ContDiffOn ℝ 1 (u n) X ∧ ContDiffOn ℝ 1 (Q n) X) →
    (∀ n z, z ∈ X → u n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      Q n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ n j z, z ∈ X →
      fderiv ℝ (u n) z (e j) = u n z * matrixRead (A n j z) - matrixRead (W n j z) * u n z) →
    (∀ n j z, z ∈ X →
      fderiv ℝ (Q n) z (e j) + matrixRead (B n j z) * Q n z = Q n z * matrixRead (A n j z)) →
    (∀ n, ContDiffOn ℝ 1 (H n) X) ∧
    (∀ n z, z ∈ X → H n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      ‖H n z‖ ≤ 1 ∧ H n z * Q n z = u n z) ∧
    (∀ n j z, z ∈ X → fderiv ℝ (H n) z (e j) =
      H n z * matrixRead (B n j z) - matrixRead (W n j z) * H n z) ∧
    ∀ n j z, z ∈ X → ‖fderiv ℝ (H n) z (e j)‖ ≤
      2 * (‖matrixRead (B n j z)‖ + ‖matrixRead (W n j z)‖) := by
  intro X A W B u Q e H hX hreg hg hu hQ
  have hcomparison (n : ℕ) :
      ContDiffOn ℝ 1 (H n) X ∧
      (∀ z ∈ X, H n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
        ‖H n z‖ ≤ 1 ∧ H n z * Q n z = u n z) ∧
      ∀ z ∈ X, ∀ v : E4,
        H n z * fderiv ℝ (Q n) z v + fderiv ℝ (H n) z v * Q n z =
          fderiv ℝ (u n) z v :=
    comparison_first_jet hX (u n) (Q n)
      (hreg n).1 (hreg n).2 (hg n)
  have hderivative (n : ℕ) (j : Fin 4) (z : E4) (hz : z ∈ X) :
      fderiv ℝ (H n) z (e j) =
        H n z * matrixRead (B n j z) - matrixRead (W n j z) * H n z := by
    have hunit : Q n z * star (Q n z) = 1 :=
      (hg n z hz).2.1.2
    have hvalue : H n z * Q n z = u n z :=
      ((hcomparison n).2.1 z hz).2.2
    exact cancel_common_physical_row
      (u n z) (Q n z) (H n z)
      (matrixRead (A n j z)) (matrixRead (W n j z)) (matrixRead (B n j z))
      (fderiv ℝ (u n) z (e j)) (fderiv ℝ (Q n) z (e j))
      (fderiv ℝ (H n) z (e j))
      hunit hvalue ((hcomparison n).2.2 z hz (e j))
      (hu n j z hz) (hQ n j z hz)
  refine ⟨fun n => (hcomparison n).1,
    fun n => (hcomparison n).2.1, hderivative, ?_⟩
  intro n j z hz
  have hbound : ‖H n z‖ ≤ 1 := ((hcomparison n).2.1 z hz).2.1
  let b := matrixRead (B n j z)
  let w := matrixRead (W n j z)
  have hleft : ‖H n z * b‖ ≤ 2 * ‖b‖ := by
    calc
      ‖H n z * b‖ ≤ 2 * ‖H n z‖ * ‖b‖ :=
        two_entry_product_estimate _ _
      _ ≤ 2 * 1 * ‖b‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hbound zero_le_two) (norm_nonneg _)
      _ = 2 * ‖b‖ := by rw [mul_one]
  have hright : ‖w * H n z‖ ≤ 2 * ‖w‖ := by
    calc
      ‖w * H n z‖ ≤ 2 * ‖w‖ * ‖H n z‖ :=
        two_entry_product_estimate _ _
      _ ≤ 2 * ‖w‖ * 1 :=
        mul_le_mul_of_nonneg_left hbound
          (mul_nonneg zero_le_two (norm_nonneg _))
      _ = 2 * ‖w‖ := mul_one _
  rw [hderivative n j z hz]
  calc
    ‖H n z * b - w * H n z‖ ≤ ‖H n z * b‖ + ‖w * H n z‖ :=
      norm_sub_le _ _
    _ ≤ 2 * ‖b‖ + 2 * ‖w‖ := add_le_add hleft hright
    _ = 2 * (‖b‖ + ‖w‖) := (mul_add _ _ _).symm

end KnotHolonomy.ProofExecution20261113.OriginalTwoClassicalGaugesOfTheSameSamplesCancelThePhysicalRowsBeforeEstimation
