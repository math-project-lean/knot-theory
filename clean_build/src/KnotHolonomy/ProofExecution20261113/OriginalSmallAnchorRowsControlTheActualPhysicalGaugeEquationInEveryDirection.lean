import KnotHolonomy.ProofExecution20261113.OriginalPhysicalComparisonHasItsExactWeakIntertwiningDefect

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
open OriginalPhysicalComparisonHasItsExactWeakIntertwiningDefect
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra (the_actual_adjoint_matrix_read_has_its_skew_trace_projection)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (the_actual_special_unitary_chart_matrices_have_their_uniform_bounds)
set_option maxHeartbeats 56000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSmallAnchorRowsControlTheActualPhysicalGaugeEquationInEveryDirection

private theorem readDifference (a b : V) :
    matrixRead (a - b) = matrixRead a - matrixRead b := by
  obtain ⟨r, _, hr, _, _, _⟩ :=
    the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  rw [← hr, ← hr, ← hr, map_sub]

private theorem middleEstimate
    (K C δ : ℝ) (hK : 0 < K) (hC : 0 ≤ C) (hd : 0 < δ)
    (readBound : ∀ v : V, ‖matrixRead v‖ ≤ K * ‖v‖)
    (mulBound : ∀ X Y : Matrix2, ‖X * Y‖ ≤ K * ‖X‖ * ‖Y‖)
    (a b : V) (H R : Matrix2)
    (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C) (hab : ‖a - b‖ < δ)
    (hh : ‖H - 1‖ < δ) (hr : ‖R‖ < δ) :
    ‖R + matrixRead a * H - H * matrixRead b‖ ≤
      (1 + K + 2 * K * K * C) * δ := by
  have ab : ‖matrixRead (a - b)‖ ≤ K * δ :=
    (readBound _).trans (mul_le_mul_of_nonneg_left hab.le hK.le)
  have ma : ‖matrixRead a‖ ≤ K * C :=
    (readBound _).trans (mul_le_mul_of_nonneg_left ha hK.le)
  have mb : ‖matrixRead b‖ ≤ K * C :=
    (readBound _).trans (mul_le_mul_of_nonneg_left hb hK.le)
  have left : ‖matrixRead a * (H - 1)‖ ≤ K * (K * C) * δ :=
    (mulBound _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left ma hK.le) hh.le (norm_nonneg _) (by positivity))
  have right : ‖(H - 1) * matrixRead b‖ ≤ K * δ * (K * C) :=
    (mulBound _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hh.le hK.le) mb (norm_nonneg _) (by positivity))
  have expand : R + matrixRead a * H - H * matrixRead b =
      R + matrixRead (a - b) + matrixRead a * (H - 1) - (H - 1) * matrixRead b := by
    rw [readDifference, mul_sub, sub_mul, mul_one, one_mul]
    abel
  rw [expand]
  calc
    _ ≤ ‖R + matrixRead (a - b) + matrixRead a * (H - 1)‖ +
        ‖(H - 1) * matrixRead b‖ := norm_sub_le _ _
    _ ≤ δ + K * δ + K * (K * C) * δ + K * δ * (K * C) := by
      apply add_le_add _ right
      apply (norm_add_le _ _).trans
      exact add_le_add ((norm_add_le _ _).trans (add_le_add hr.le ab)) left
    _ = _ := by ring

private theorem outerEstimate
    (K : ℝ) (hK : 0 < K)
    (unitBound : ∀ U : SU2, ‖(U : Matrix2)‖ ≤ 1 ∧ ‖(↑(U⁻¹ : SU2) : Matrix2)‖ ≤ 1)
    (mulBound : ∀ X Y : Matrix2, ‖X * Y‖ ≤ K * ‖X‖ * ‖Y‖)
    (U W : SU2) (M : Matrix2) :
    ‖star (U : Matrix2) * M * (W : Matrix2)‖ ≤ K * K * ‖M‖ := by
  have inv : (↑(U⁻¹ : SU2) : Matrix2) * (U : Matrix2) = 1 := by
    change ((U⁻¹ * U : SU2) : Matrix2) = 1
    simp
  have adj : star (U : Matrix2) = (↑(U⁻¹ : SU2) : Matrix2) := by
    calc
      _ = (↑(U⁻¹ : SU2) : Matrix2) * (U : Matrix2) * star (U : Matrix2) := by
        rw [inv, one_mul]
      _ = _ := by rw [mul_assoc, Unitary.mul_star_self_of_mem U.property.1, mul_one]
  rw [adj]
  have l := (unitBound U).2
  have r := (unitBound W).1
  have inner : ‖(↑(U⁻¹ : SU2) : Matrix2) * M‖ ≤ K * ‖M‖ := by
    apply (mulBound _ _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_of_le_one_right hK.le l
  calc
    _ ≤ K * ‖(↑(U⁻¹ : SU2) : Matrix2) * M‖ * ‖(W : Matrix2)‖ := mulBound _ _
    _ ≤ K * (K * ‖M‖) * 1 := mul_le_mul
      (mul_le_mul_of_nonneg_left inner hK.le) r (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem a_single_tolerance_for_the_changed_rows_and_the_anchor_gives_the_full_small_weak_intertwining_error :
  ∀ C : ℝ, 0 ≤ C → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (O : Set E4) (G F : GaugeSecondJet) (U W : E4 → SU2)
    (A B a b : Fin 4 → E4 → V) (H : E4 → Matrix2),
    let ν := (volume : Measure E4).restrict O
    let e := S4StereographicMetric.basis
    let Z := fun x => star (U x : Matrix2) * H x * (W x : Matrix2)
    IsOpen O → O ⊆ Ball → weakMatrixSecond G → weakMatrixSecond F →
    ((fun x => G.1 x) =ᵐ[μ] fun x => (U x : Matrix2)) →
    ((fun x => F.1 x) =ᵐ[μ] fun x => (W x : Matrix2)) →
    (∀ᵐ x ∂μ, ∀ k, G.2.1 k x = (U x : Matrix2) * matrixRead (A k x) -
      matrixRead (a k x) * (U x : Matrix2)) →
    (∀ᵐ x ∂μ, ∀ k, F.2.1 k x = (W x : Matrix2) * matrixRead (B k x) -
      matrixRead (b k x) * (W x : Matrix2)) →
    ContDiffOn ℝ 1 H O →
    (∀ x ∈ O, ‖H x - 1‖ < δ ∧ ∀ k, ‖fderiv ℝ H x (e k)‖ < δ) →
    (∀ᵐ x ∂ν, ∀ k, ‖a k x‖ ≤ C ∧ ‖b k x‖ ≤ C ∧ ‖a k x - b k x‖ < δ) →
    MemLp Z ⊤ ν ∧
    ∃ D : Fin 4 → E4 → Matrix2,
      (∀ k, MemLp (D k) 2 ν ∧ overlapWeakDerivative O Z (D k) k) ∧
      ∀ᵐ x ∂ν, ∀ k,
        ‖D k x + matrixRead (A k x) * Z x - Z x * matrixRead (B k x)‖ < ε := by
  intro C hC ε hε
  obtain ⟨unitBound, K, hK, readBound, mulBound⟩ :=
    the_actual_special_unitary_chart_matrices_have_their_uniform_bounds
  let L := K * K * (1 + K + 2 * K * K * C)
  have hL : 0 < L := by unfold L; positivity
  let δ := ε / (2 * L)
  have hd : 0 < δ := by unfold δ; positivity
  have tol : L * δ < ε := by
    calc
      _ = ε / 2 := by unfold δ; field_simp
      _ < ε := half_lt_self hε
  refine ⟨δ, hd, ?_⟩
  intro O G F U W A B a b H ν e Z hO hOB hG hF hU hW hP hQ hH hclose hrows
  have bound : ∃ c : ℝ, ∀ x ∈ O, ‖H x‖ ≤ c ∧
      ∀ k, ‖fderiv ℝ H x (e k)‖ ≤ c := by
    refine ⟨δ + ‖(1 : Matrix2)‖, fun x hx => ?_⟩
    obtain ⟨hv, hdv⟩ := hclose x hx
    constructor
    · calc
        ‖H x‖ = ‖H x - 1 + 1‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add hv.le le_rfl)
    · intro k
      exact (hdv k).le.trans (le_add_of_nonneg_right (norm_nonneg _))
  obtain ⟨ztop, D, drows, deq⟩ :=
    the_actual_inverse_middle_and_forward_gauges_have_one_weak_derivative_and_their_exact_physical_error_row
      O G F U W A B a b H hO hOB hG hF hU hW hP hQ hH bound
  refine ⟨ztop, D, drows, ?_⟩
  filter_upwards [ae_restrict_mem hO.measurableSet, hrows, deq] with x hx hcoeff heq k
  rw [heq k]
  obtain ⟨ha, hb, hab⟩ := hcoeff k
  obtain ⟨hh, hr⟩ := hclose x hx
  have middle := middleEstimate K C δ hK hC hd readBound mulBound
    (a k x) (b k x) (H x) (fderiv ℝ H x (e k)) ha hb hab hh (hr k)
  apply lt_of_le_of_lt (outerEstimate K hK unitBound mulBound (U x) (W x) _)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left middle (mul_nonneg hK.le hK.le))
  change K * K * ((1 + K + 2 * K * K * C) * δ) < ε
  rw [← mul_assoc]
  exact tol

end KnotHolonomy.ProofExecution20261113.OriginalSmallAnchorRowsControlTheActualPhysicalGaugeEquationInEveryDirection
