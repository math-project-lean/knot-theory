import KnotHolonomy.ProofExecution20261113.OriginalTheInteractionOfTwoUnitaryTransportIncrementsUsesOnlyThePhysicalTimeMass

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise BigOperators ENNReal NNReal _root_.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.ProofExecution20261113
open OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian
open B2825ActualDiskDirectionMassPhysicalL2
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 6000000
open KnotHolonomy.Dots.Development.FlatCorrespondence
open B2825NativeVolterraTimeMassBounds
open scoped unitInterval
open private actual_su2_norm_le_one from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative
set_option maxRecDepth 30000
set_option maxHeartbeats 64000000
set_option synthInstance.maxHeartbeats 950000
set_option synthInstance.maxSize 4096
open OriginalTheInteractionOfTwoUnitaryTransportIncrementsUsesOnlyThePhysicalTimeMass

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoConstantConjugateDirectionsHaveNearbyIncrementsOnTheirActualNonzeroSet

private theorem product_bound (A B : Matrix2) :
    ‖A * B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  have entry (T : Matrix2) (i j : Fin 2) : ‖T i j‖ ≤ ‖T‖ :=
    (Matrix.norm_le_iff (norm_nonneg T)).mp le_rfl i j
  apply (Matrix.norm_le_iff (show 0 ≤ (2 : ℝ) * ‖A‖ * ‖B‖ from by positivity)).2
  intro i j
  have term (k : Fin 2) : ‖A i k * B k j‖ ≤ ‖A‖ * ‖B‖ := by
    rw [norm_mul]
    exact mul_le_mul (entry A i k) (entry B k j) (norm_nonneg _) (norm_nonneg _)
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  calc
    _ ≤ ‖A i 0 * B 0 j‖ + ‖A i 1 * B 1 j‖ := norm_add_le _ _
    _ ≤ ‖A‖ * ‖B‖ + ‖A‖ * ‖B‖ := add_le_add (term 0) (term 1)
    _ = _ := by ring

private theorem sandwich_bound (A Y B : Matrix2) (a y b : ℝ)
    (ha : ‖A‖ ≤ a) (hy : ‖Y‖ ≤ y) (hb : ‖B‖ ≤ b) :
    ‖Aᴴ * Y * B‖ ≤ 4 * a * y * b := by
  have ha0 := (norm_nonneg _).trans ha
  have hy0 := (norm_nonneg _).trans hy
  have ha' : ‖Aᴴ‖ ≤ a := by rw [Matrix.norm_conjTranspose]; exact ha
  have hleft : ‖Aᴴ * Y‖ ≤ 2 * a * y := by
    calc
      _ ≤ 2 * ‖Aᴴ‖ * ‖Y‖ := product_bound _ _
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left ha' (by norm_num))
        hy (norm_nonneg _) (by positivity)
  calc
    _ ≤ 2 * ‖Aᴴ * Y‖ * ‖B‖ := product_bound _ _
    _ ≤ 2 * (2 * a * y) * b :=
      mul_le_mul (mul_le_mul_of_nonneg_left hleft (by norm_num)) hb
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Only the two moving frames at the original test point occur here.
For a vanishing test both sandwich terms vanish identically. -/
private theorem conjugate_bounds
    (H K Y : Matrix2) (t ε w : ℝ) (hε : 0 ≤ ε)
    (hH : ‖H‖ ≤ 1) (hK : ‖K‖ ≤ 1) (hw : ‖Y‖ ≤ w)
    (hclose : Y ≠ 0 → ‖H - K‖ ≤ ε) :
    ‖t • (Hᴴ * Y * H)‖ ≤ 8 * |t| * w ∧
    ‖t • (Hᴴ * Y * H) - t • (Kᴴ * Y * K)‖ ≤ ε * (8 * |t|) * w := by
  have hw0 := (norm_nonneg _).trans hw
  constructor
  · rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |t| * (4 * 1 * w * 1) :=
        mul_le_mul_of_nonneg_left (sandwich_bound H Y H 1 w 1 hH hw hH) (abs_nonneg _)
      _ = 4 * |t| * w := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 8) (abs_nonneg _)) hw0
  · by_cases hzero : Y = 0
    · simp only [hzero, mul_zero, zero_mul, smul_zero, sub_self, norm_zero]
      positivity
    have hc := hclose hzero
    have hexpand : Hᴴ * Y * H - Kᴴ * Y * K =
        (H - K)ᴴ * Y * H + Kᴴ * Y * (H - K) := by
      rw [Matrix.conjTranspose_sub, sub_mul, sub_mul, mul_sub]
      abel
    have hleft := sandwich_bound (H - K) Y H ε w 1 hc hw hH
    have hright := sandwich_bound K Y (H - K) 1 w ε hK hw hc
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, hexpand]
    calc
      _ ≤ |t| * (‖(H - K)ᴴ * Y * H‖ + ‖Kᴴ * Y * (H - K)‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)
      _ ≤ |t| * (4 * ε * w * 1 + 4 * 1 * w * ε) :=
        mul_le_mul_of_nonneg_left (add_le_add hleft hright) (abs_nonneg _)
      _ = _ := by ring

private theorem test_bound (X : MatrixTimePath) (u : I) :
    ‖X u‖ ≤ actualTimeCoefficientNorm (matrixMultiplicationPath X) u := by
  have h1 : ‖(1 : Matrix2)‖ ≤ 1 := actual_su2_norm_le_one (1 : SU2)
  have hext : ‖matrixTimeExtend X u‖ ≤
      actualTimeCoefficientNorm (matrixMultiplicationPath X) u := by
    let v : I := projIcc 0 1 zero_le_one (u : ℝ)
    change ‖X v‖ ≤ ‖matrixMultiplicationPath X v‖
    calc
      _ = ‖matrixMultiplicationPath X v (1 : Matrix2)‖ := by
        rw [matrixMultiplicationPath_apply, mul_one]
      _ ≤ ‖matrixMultiplicationPath X v‖ * ‖(1 : Matrix2)‖ :=
        (matrixMultiplicationPath X v).le_opNorm _
      _ ≤ ‖matrixMultiplicationPath X v‖ * 1 :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = _ := mul_one _
  rw [matrixTimeExtend_coe] at hext
  exact hext

/-- The order L P a⁻¹ is dictated by the side of the original insertion. -/
private theorem aligned_coefficient
    (B C X : MatrixTimePath) (hB : ∀ u, B u ∈ su2)
    (a L : SU2) (t : ℝ)
    (hC : ∀ u, C u = B u + t • (star (L : Matrix2) * X u * (L : Matrix2)))
    (u : I) :
    let P := nonflatMatrixTransport B hB u
    let H := (L : Matrix2) * P * star (a : Matrix2)
    ‖H‖ ≤ 1 ∧
    (a : Matrix2) * (Pᴴ * (matrixTimeExtend C u - matrixTimeExtend B u) * P) *
      star (a : Matrix2) = t • (Hᴴ * X u * H) := by
  intro P H
  constructor
  · let p : SU2 := ⟨P, nonflatMatrixTransport_mem_SU2 B hB u.property⟩
    exact actual_su2_norm_le_one (L * p * a⁻¹)
  · rw [matrixTimeExtend_coe, matrixTimeExtend_coe, hC, add_sub_cancel_left]
    simp only [H, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, mul_smul_comm, smul_mul_assoc, mul_assoc]

theorem closeness_only_where_the_test_is_nonzero_controls_both_true_transport_increments :
  ∀ (B C B₀ C₀ X : MatrixTimePath) (hB : ∀ u, B u ∈ su2)
    (hC : ∀ u, C u ∈ su2) (hB₀ : ∀ u, B₀ u ∈ su2) (hC₀ : ∀ u, C₀ u ∈ su2)
    (a b : SU2),
    let move := fun (q H : SU2) => q * H * q⁻¹
    let R := (move a (nonflatMatrixHolonomy B hB))⁻¹ * move a (nonflatMatrixHolonomy C hC)
    let R₀ := (move b (nonflatMatrixHolonomy B₀ hB₀))⁻¹ * move b (nonflatMatrixHolonomy C₀ hC₀)
    let M := actualTimeCoefficientMass (matrixMultiplicationPath X)
    ∀ (L L₀ : SU2) (t ε : ℝ), 0 ≤ ε →
      (∀ u, C u = B u + t • (star (L : Matrix2) * X u * (L : Matrix2))) →
      (∀ u, C₀ u = B₀ u + t • (star (L₀ : Matrix2) * X u * (L₀ : Matrix2))) →
      (∀ u : I, X u ≠ 0 →
        ‖(L : Matrix2) * nonflatMatrixTransport B hB u * star (a : Matrix2) -
          (L₀ : Matrix2) * nonflatMatrixTransport B₀ hB₀ u * star (b : Matrix2)‖ ≤ ε) →
      ‖(R : Matrix2) - 1‖ ≤ 64 * |t| * M ∧
      ‖(R : Matrix2) - (R₀ : Matrix2)‖ ≤ ε * (64 * |t| * M) := by
  intro B C B₀ C₀ X hB hC hB₀ hC₀ a b move R R₀ M L L₀ t ε hε htest htest₀ hclose
  let D := fun (A Z : MatrixTimePath) (hA : ∀ u, A u ∈ su2) (q : SU2) (s : ℝ) =>
    let P := nonflatMatrixTransport A hA s
    (q : Matrix2) * (Pᴴ * (matrixTimeExtend Z s - matrixTimeExtend A s) * P) * star (q : Matrix2)
  let w := actualTimeCoefficientNorm (matrixMultiplicationPath X)
  let r := 8 * |t|
  let d := ε * r
  have hr : 0 ≤ r := mul_nonneg (by norm_num) (abs_nonneg _)
  have hd : 0 ≤ d := mul_nonneg hε hr
  have hcoeff (u : I) :
      ‖D B C hB a u‖ ≤ r * w u ∧
      ‖D B C hB a u - D B₀ C₀ hB₀ b u‖ ≤ d * w u := by
    let H := (L : Matrix2) * nonflatMatrixTransport B hB u * star (a : Matrix2)
    let K := (L₀ : Matrix2) * nonflatMatrixTransport B₀ hB₀ u * star (b : Matrix2)
    obtain ⟨hH, heq⟩ := aligned_coefficient B C X hB a L t htest u
    obtain ⟨hK, heq₀⟩ := aligned_coefficient B₀ C₀ X hB₀ b L₀ t htest₀ u
    have hD : D B C hB a u = t • (Hᴴ * X u * H) := heq
    have hD₀ : D B₀ C₀ hB₀ b u = t • (Kᴴ * X u * K) := heq₀
    rw [hD, hD₀]
    exact conjugate_bounds H K (X u) t ε (w u) hε hH hK (test_bound X u) (hclose u)
  have hsmall (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖D B C hB a s‖ ≤ r * w s :=
    (hcoeff ⟨s, hs⟩).1
  have hdiff (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖D B C hB a s - D B₀ C₀ hB₀ b s‖ ≤ d * w s :=
    (hcoeff ⟨s, hs⟩).2
  have h := the_actual_relative_right_increments_are_controlled_by_their_two_aligned_interaction_coefficients
    B C B₀ C₀ X hB hC hB₀ hC₀ a b r d hr hd hsmall hdiff
  constructor
  · calc
      _ ≤ 8 * r * M := h.1
      _ = 64 * |t| * M := by dsimp only [r]; ring
  · calc
      _ ≤ 8 * d * M := h.2
      _ = ε * (64 * |t| * M) := by dsimp only [d, r]; ring

end KnotHolonomy.ProofExecution20261113.OriginalTwoConstantConjugateDirectionsHaveNearbyIncrementsOnTheirActualNonzeroSet
