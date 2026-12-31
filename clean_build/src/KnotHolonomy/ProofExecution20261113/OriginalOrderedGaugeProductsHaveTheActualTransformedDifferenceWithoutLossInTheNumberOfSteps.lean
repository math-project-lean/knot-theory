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

namespace KnotHolonomy.ProofExecution20261113.OriginalOrderedGaugeProductsHaveTheActualTransformedDifferenceWithoutLossInTheNumberOfSteps

/-- Multiplication is taken in the real entrywise matrix space.  Keeping the
two summands in evaluation order makes the direction of each action explicit. -/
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

/-- Move the old row onto the same right factor as the new row.  The
derivative of the old frame then cancels before any norm is taken. -/
private theorem subtract_in_the_product_frame
    (p y a b dp dy : Matrix2)
    (hy : y * star y = 1) :
    (p * a - dp) * star p -
      (p * y * b - (p * dy + dp * y)) * star (p * y) =
        p * (dy + a * y - y * b) * star (p * y) := by
  have hinverse : y * star (p * y) = star p := by
    calc
      y * star (p * y) = y * (star y * star p) := by
        rw [star_mul]
      _ = (y * star y) * star p := (mul_assoc _ _ _).symm
      _ = star p := by rw [hy, one_mul]
  have hold :
      (p * a - dp) * star p =
        (p * a - dp) * y * star (p * y) := by
    rw [mul_assoc (p * a - dp) y, hinverse]
  have hnew :
      p * y * b - (p * dy + dp * y) =
        (p * (y * b) - p * dy) - dp * y := by
    rw [mul_assoc p y b, sub_add_eq_sub_sub]
  have hcancel :
      (p * a - dp) * y - (p * y * b - (p * dy + dp * y)) =
        p * (dy + a * y - y * b) := by
    calc
      _ = (p * a * y - dp * y) -
          ((p * (y * b) - p * dy) - dp * y) := by
        rw [sub_mul, hnew]
      _ = p * a * y - (p * (y * b) - p * dy) :=
        sub_sub_sub_cancel_right _ _ _
      _ = p * dy + p * a * y - p * (y * b) := by
        simp only [sub_eq_add_neg, neg_add_rev, neg_neg,
          add_assoc, add_left_comm]
      _ = p * (dy + a * y - y * b) := by
        rw [mul_sub, mul_add, mul_assoc p a y]
  calc
    _ = (p * a - dp) * y * star (p * y) -
          (p * y * b - (p * dy + dp * y)) * star (p * y) := by
      rw [hold]
    _ = ((p * a - dp) * y -
          (p * y * b - (p * dy + dp * y))) * star (p * y) :=
      (sub_mul _ _ _).symm
    _ = p * (dy + a * y - y * b) * star (p * y) := by
      rw [hcancel]

/-- Two terms in each matrix entry give one factor of two. -/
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

/-- Both outside factors are estimated as single unitary matrices.
In particular no estimate of a factorization of p occurs. -/
private theorem fixed_transport_bound
    {p q : Matrix2}
    (hp : p ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hq : q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (D : Matrix2) :
    ‖p * D * star q‖ ≤ 4 * ‖D‖ := by
  have hpRight : p * star p = 1 := hp.1.2
  have hqLeft : star q * q = 1 := hq.1.1
  have hqRight : star q * star (star q) = 1 := by
    rw [star_star, hqLeft]
  have hpNorm : ‖p‖ ≤ 1 :=
    row_unitary_entrywise_bound hpRight
  have hqNorm : ‖star q‖ ≤ 1 :=
    row_unitary_entrywise_bound hqRight
  have hleft : ‖p * D‖ ≤ 2 * ‖D‖ := by
    calc
      ‖p * D‖ ≤ 2 * ‖p‖ * ‖D‖ :=
        two_entry_product_estimate p D
      _ ≤ 2 * 1 * ‖D‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpNorm zero_le_two)
          (norm_nonneg D)
      _ = 2 * ‖D‖ := by rw [mul_one]
  have hnonneg : 0 ≤ 2 * ‖p * D‖ :=
    mul_nonneg zero_le_two (norm_nonneg _)
  calc
    ‖p * D * star q‖ ≤ 2 * ‖p * D‖ * ‖star q‖ :=
      two_entry_product_estimate (p * D) (star q)
    _ ≤ 2 * ‖p * D‖ * 1 :=
      mul_le_mul_of_nonneg_left hqNorm hnonneg
    _ = 2 * ‖p * D‖ := mul_one _
    _ ≤ 2 * (2 * ‖D‖) :=
      mul_le_mul_of_nonneg_left hleft zero_le_two
    _ = 4 * ‖D‖ := by ring

theorem one_classical_unitary_step_changes_the_aligned_connection_by_the_actual_transported_error_with_a_fixed_entrywise_bound :
  ∀ (X : Set E4) (P Y : E4 → Matrix2) (A B : Fin 4 → E4 → V),
    let e := S4StereographicMetric.basis
    let row := fun (U : E4 → Matrix2) (F : Fin 4 → E4 → V) (j : Fin 4) (z : E4) =>
      (U z * matrixRead (F j z) - fderiv ℝ U z (e j)) * star (U z)
    let Q := fun z => P z * Y z
    let err := fun j z => fderiv ℝ Y z (e j) + matrixRead (A j z) * Y z - Y z * matrixRead (B j z)
    IsOpen X → ContDiffOn ℝ 1 P X → ContDiffOn ℝ 1 Y X →
    (∀ z ∈ X, P z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ z ∈ X, Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    ContDiffOn ℝ 1 Q X ∧ (∀ z ∈ X, Q z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    ∀ z ∈ X, ∀ j,
      row P A j z - row Q B j z = P z * err j z * star (Q z) ∧
      ‖row P A j z - row Q B j z‖ ≤ 4 * ‖err j z‖ := by
  intro X P Y A B e row Q err hX hP hY hp hy
  obtain ⟨hQ, hjet⟩ := ordered_product_first_jet hX hP hY
  have hq : ∀ z ∈ X, Q z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    intro z hz
    have hleft : P z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
      hp z hz
    have hright : Y z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
      hy z hz
    exact (Matrix.specialUnitaryGroup (Fin 2) ℂ).mul_mem
      hleft hright
  refine ⟨hQ, hq, ?_⟩
  intro z hz j
  have hdir :
      fderiv ℝ Q z (e j) =
        P z * fderiv ℝ Y z (e j) + fderiv ℝ P z (e j) * Y z :=
    hjet z hz (e j)
  have hinv : Y z * star (Y z) = 1 :=
    (hy z hz).1.2
  have hidentity :
      row P A j z - row Q B j z =
        P z * err j z * star (Q z) := by
    change (P z * matrixRead (A j z) - fderiv ℝ P z (e j)) * star (P z) -
      (Q z * matrixRead (B j z) - fderiv ℝ Q z (e j)) * star (Q z) = _
    rw [hdir]
    calc
      _ = P z * (fderiv ℝ Y z (e j) +
            matrixRead (A j z) * Y z -
            Y z * matrixRead (B j z)) * star (P z * Y z) :=
        subtract_in_the_product_frame
          (P z) (Y z)
          (matrixRead (A j z)) (matrixRead (B j z))
          (fderiv ℝ P z (e j)) (fderiv ℝ Y z (e j)) hinv
      _ = P z * err j z * star (Q z) := rfl
  refine ⟨hidentity, ?_⟩
  calc
    ‖row P A j z - row Q B j z‖ =
        ‖P z * err j z * star (Q z)‖ := congrArg norm hidentity
    _ ≤ 4 * ‖err j z‖ :=
      fixed_transport_bound (hp z hz) (hq z hz) (err j z)

end KnotHolonomy.ProofExecution20261113.OriginalOrderedGaugeProductsHaveTheActualTransformedDifferenceWithoutLossInTheNumberOfSteps
