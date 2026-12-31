import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyAtomHasItsActualPhysicalMixedL2Hessian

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

namespace KnotHolonomy.ProofExecution20261113.OriginalTheInteractionOfTwoUnitaryTransportIncrementsUsesOnlyThePhysicalTimeMass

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

/-- The moving frame removes the common part of the two transport equations.
The coefficient multiplies the relative path on the left. -/
private theorem moving_frame_equation
    (B C : MatrixTimePath) (hB : ∀ t, B t ∈ su2) (hC : ∀ t, C t ∈ su2)
    (a : SU2) :
    let P := nonflatMatrixTransport B hB
    let Q := nonflatMatrixTransport C hC
    let A := (a : Matrix2)
    let R := fun t => A * ((P t)ᴴ * Q t) * Aᴴ
    let D := fun t => A * ((P t)ᴴ * (matrixTimeExtend C t - matrixTimeExtend B t) * P t) * Aᴴ
    R 0 = 1 ∧
    R 1 = (((a * nonflatMatrixHolonomy B hB * a⁻¹)⁻¹ *
      (a * nonflatMatrixHolonomy C hC * a⁻¹) : SU2) : Matrix2) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, R t ∈ SU2) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, (D t)ᴴ = -D t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt R (-(D t * R t)) (Icc 0 1) t) := by
  intro P Q A R D
  have ha := (Matrix.mem_specialUnitaryGroup_iff.mp a.property).1
  have ha₁ : A * Aᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp ha
  have ha₂ : Aᴴ * A = 1 := Matrix.mem_unitaryGroup_iff'.mp ha
  have hmove (p q : SU2) :
      A * ((p : Matrix2)ᴴ * (q : Matrix2)) * Aᴴ =
        (((a * p * a⁻¹)⁻¹ * (a * q * a⁻¹) : SU2) : Matrix2) := by
    have hgroup : (a * p * a⁻¹)⁻¹ * (a * q * a⁻¹) =
        a * (p⁻¹ * q) * a⁻¹ := by
      rw [mul_inv_rev, inv_inv, mul_inv_rev]
      simp only [mul_assoc, inv_mul_cancel_left]
    rw [hgroup]
    rfl
  refine ⟨?_, hmove (nonflatMatrixHolonomy B hB) (nonflatMatrixHolonomy C hC),
    ?_, ?_, ?_⟩
  · simp only [R, P, Q, nonflatMatrixTransport_initial, Matrix.conjTranspose_one,
      mul_one, ha₁]
  · intro t ht
    let p : SU2 := ⟨P t, nonflatMatrixTransport_mem_SU2 B hB ht⟩
    let q : SU2 := ⟨Q t, nonflatMatrixTransport_mem_SU2 C hC ht⟩
    change A * ((p : Matrix2)ᴴ * (q : Matrix2)) * Aᴴ ∈ SU2
    rw [hmove]
    exact ((a * p * a⁻¹)⁻¹ * (a * q * a⁻¹)).property
  · intro t _
    have hb : (matrixTimeExtend B t)ᴴ = -matrixTimeExtend B t :=
      (hB (projIcc (0 : ℝ) 1 zero_le_one t)).1
    have hc : (matrixTimeExtend C t)ᴴ = -matrixTimeExtend C t :=
      (hC (projIcc (0 : ℝ) 1 zero_le_one t)).1
    have hsk : (matrixTimeExtend C t - matrixTimeExtend B t)ᴴ =
        -(matrixTimeExtend C t - matrixTimeExtend B t) := by
      rw [Matrix.conjTranspose_sub, hc, hb]
      abel
    simp only [D, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hsk, neg_mul, mul_neg, mul_assoc]
  · intro t ht
    have hP := nonflatMatrixTransport_hasDerivWithinAt B hB ht
    have hQ := nonflatMatrixTransport_hasDerivWithinAt C hC ht
    have hb : (matrixTimeExtend B t)ᴴ = -matrixTimeExtend B t :=
      (hB (projIcc (0 : ℝ) 1 zero_le_one t)).1
    have hPQ : HasDerivWithinAt (fun s => (P s)ᴴ * Q s)
        ((P t)ᴴ * (matrixTimeExtend B t - matrixTimeExtend C t) * Q t)
        (Icc (0 : ℝ) 1) t := by
      apply (matrix_hasDerivWithinAt_mul
        (matrix_hasDerivWithinAt_conjTranspose hP) hQ).congr_deriv
      simp only [P, Q, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, hb,
        mul_neg, neg_neg, sub_eq_add_neg, mul_add, add_mul, neg_mul, mul_assoc]
    have hR := matrix_hasDerivWithinAt_mul
      (matrix_hasDerivWithinAt_mul (hasDerivWithinAt_const t (Icc 0 1) A) hPQ)
      (hasDerivWithinAt_const t (Icc 0 1) Aᴴ)
    have hunit : P t * (P t)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp ((Matrix.mem_specialUnitaryGroup_iff.mp
        (nonflatMatrixTransport_mem_SU2 B hB ht)).1)
    have hcutA (Z : Matrix2) : Aᴴ * (A * Z) = Z := by
      rw [← mul_assoc, ha₂, one_mul]
    have hcutP (Z : Matrix2) : P t * ((P t)ᴴ * Z) = Z := by
      rw [← mul_assoc, hunit, one_mul]
    have hprod : D t * R t =
        A * ((P t)ᴴ * (matrixTimeExtend C t - matrixTimeExtend B t) * Q t) * Aᴴ := by
      simp only [D, R, mul_assoc, hcutA, hcutP]
    apply hR.congr_deriv
    rw [hprod, ← neg_sub (matrixTimeExtend C t) (matrixTimeExtend B t)]
    simp only [zero_mul, mul_zero, add_zero, zero_add, mul_neg, neg_mul]

/-- Compare to the scalar primitive without differentiating a matrix norm
at zero or extending either equation through the interval endpoints. -/
private theorem primitive_comparison
    (F G : ℝ → Matrix2) (X : MatrixCoefficientPath) (c : ℝ)
    (h0 : F 0 = 1)
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (G t) (Icc 0 1) t)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, ‖G t‖ ≤ c * actualTimeCoefficientNorm X t) :
    ‖F 1 - 1‖ ≤ c * actualTimeCoefficientMass X := by
  let f := fun t => F t - 1
  let w := actualTimeCoefficientNorm X
  let b := fun t => c * ∫ s in (0 : ℝ)..t, w s
  have hw : Continuous w := actualTimeCoefficientNorm_continuous X
  have hb (t : ℝ) : HasDerivAt b (c * w t) t := by
    have hp : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, w s) (w t) t :=
      intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 0 t)
        hw.aestronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt
    exact hp.const_mul c
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt f (G t) (Icc 0 1) t :=
    (hF t ht).sub_const 1
  have hf : ContinuousOn f (Icc (0 : ℝ) 1) :=
    fun t ht => (hd t ht).continuousWithinAt
  have hr (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      HasDerivWithinAt f (G t) (Ici t) t :=
    (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have hstart : ‖f 0‖ ≤ b 0 := by simp [f, h0, b]
  have hbound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : ‖G t‖ ≤ c * w t :=
    hG t (Ico_subset_Icc_self ht)
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary hf hr hstart hb hbound
    (right_mem_Icc.mpr zero_le_one)

/-- A second change of frame leaves only the discrepancy of the two
interaction coefficients. Both paths take values in the original SU2. -/
private theorem compare_frames
    (R S D E : ℝ → Matrix2) (X : MatrixCoefficientPath) (d : ℝ)
    (hR0 : R 0 = 1) (hS0 : S 0 = 1)
    (hR : ∀ t ∈ Icc (0 : ℝ) 1, R t ∈ SU2)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, S t ∈ SU2)
    (hE : ∀ t ∈ Icc (0 : ℝ) 1, (E t)ᴴ = -E t)
    (hRd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt R (-(D t * R t)) (Icc 0 1) t)
    (hSd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt S (-(E t * S t)) (Icc 0 1) t)
    (hDE : ∀ t ∈ Icc (0 : ℝ) 1, ‖D t - E t‖ ≤ d * actualTimeCoefficientNorm X t) :
    ‖R 1 - S 1‖ ≤ 8 * d * actualTimeCoefficientMass X := by
  let F := fun t => (S t)ᴴ * R t
  let G := fun t => (S t)ᴴ * (E t - D t) * R t
  have hF0 : F 0 = 1 := by
    simp only [F, hS0, hR0, Matrix.conjTranspose_one, one_mul]
  have hF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt F (G t) (Icc 0 1) t := by
    have h := matrix_hasDerivWithinAt_mul
      (matrix_hasDerivWithinAt_conjTranspose (hSd t ht)) (hRd t ht)
    apply h.congr_deriv
    simp only [G, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, hE t ht,
      mul_neg, neg_neg, sub_eq_add_neg, mul_add, add_mul, neg_mul, mul_assoc]
  have hG (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖G t‖ ≤ 4 * d * actualTimeCoefficientNorm X t := by
    have hs : ‖(S t)ᴴ‖ ≤ 1 := by
      rw [Matrix.norm_conjTranspose]
      exact actual_su2_norm_le_one ⟨S t, hS t ht⟩
    have hr : ‖R t‖ ≤ 1 := actual_su2_norm_le_one ⟨R t, hR t ht⟩
    have hleft : ‖(S t)ᴴ * (E t - D t)‖ ≤ 2 * ‖E t - D t‖ := by
      calc
        _ ≤ 2 * ‖(S t)ᴴ‖ * ‖E t - D t‖ := product_bound _ _
        _ ≤ 2 * 1 * ‖E t - D t‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num))
            (norm_nonneg _)
        _ = _ := by rw [mul_one]
    calc
      _ ≤ 2 * ‖(S t)ᴴ * (E t - D t)‖ * ‖R t‖ := product_bound _ _
      _ ≤ 2 * (2 * ‖E t - D t‖) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hleft (by norm_num)) hr
          (norm_nonneg _) (by positivity)
      _ = 4 * ‖D t - E t‖ := by rw [norm_sub_rev (E t) (D t)]; ring
      _ ≤ 4 * (d * actualTimeCoefficientNorm X t) :=
        mul_le_mul_of_nonneg_left (hDE t ht) (by norm_num)
      _ = _ := by ring
  have hdist := primitive_comparison F G X (4 * d) hF0 hF hG
  have hmem := hS 1 (right_mem_Icc.mpr zero_le_one)
  have hunit : S 1 * (S 1)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp ((Matrix.mem_specialUnitaryGroup_iff.mp hmem).1)
  have hnorm : ‖S 1‖ ≤ 1 := actual_su2_norm_le_one ⟨S 1, hmem⟩
  have hrestore : S 1 * (F 1 - 1) = R 1 - S 1 := by
    simp only [F, mul_sub, ← mul_assoc, hunit, one_mul, mul_one]
  calc
    _ = ‖S 1 * (F 1 - 1)‖ := congrArg norm hrestore.symm
    _ ≤ 2 * ‖S 1‖ * ‖F 1 - 1‖ := product_bound _ _
    _ ≤ 2 * 1 * (4 * d * actualTimeCoefficientMass X) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hnorm (by norm_num)) hdist
        (norm_nonneg _) (by norm_num)
    _ = _ := by ring

theorem the_actual_relative_right_increments_are_controlled_by_their_two_aligned_interaction_coefficients :
  ∀ (B C B₀ C₀ X : MatrixTimePath) (hB : ∀ u, B u ∈ su2)
    (hC : ∀ u, C u ∈ su2) (hB₀ : ∀ u, B₀ u ∈ su2) (hC₀ : ∀ u, C₀ u ∈ su2)
    (a b : SU2),
    let move := fun (q H : SU2) => q * H * q⁻¹
    let R := (move a (nonflatMatrixHolonomy B hB))⁻¹ * move a (nonflatMatrixHolonomy C hC)
    let R₀ := (move b (nonflatMatrixHolonomy B₀ hB₀))⁻¹ * move b (nonflatMatrixHolonomy C₀ hC₀)
    let M := actualTimeCoefficientMass (matrixMultiplicationPath X)
    let D := fun (A Z : MatrixTimePath) (hA : ∀ u, A u ∈ su2) (q : SU2) (s : ℝ) =>
      let P := nonflatMatrixTransport A hA s
      (q : Matrix2) * (Pᴴ * (matrixTimeExtend Z s - matrixTimeExtend A s) * P) * star (q : Matrix2)
    let w := actualTimeCoefficientNorm (matrixMultiplicationPath X)
    ∀ r d : ℝ, 0 ≤ r → 0 ≤ d →
      (∀ s ∈ Icc (0 : ℝ) 1, ‖D B C hB a s‖ ≤ r * w s) →
      (∀ s ∈ Icc (0 : ℝ) 1, ‖D B C hB a s - D B₀ C₀ hB₀ b s‖ ≤ d * w s) →
      ‖(R : Matrix2) - 1‖ ≤ 8 * r * M ∧
      ‖(R : Matrix2) - (R₀ : Matrix2)‖ ≤ 8 * d * M := by
  intro B C B₀ C₀ X hB hC hB₀ hC₀ a b move R R₀ M D w r d _hr _hd hsmall hdiff
  let U := fun t => (a : Matrix2) *
    ((nonflatMatrixTransport B hB t)ᴴ * nonflatMatrixTransport C hC t) * star (a : Matrix2)
  let V := fun t => (b : Matrix2) *
    ((nonflatMatrixTransport B₀ hB₀ t)ᴴ * nonflatMatrixTransport C₀ hC₀ t) * star (b : Matrix2)
  obtain ⟨hU0, hU1, hU, _, hUd⟩ := moving_frame_equation B C hB hC a
  obtain ⟨hV0, hV1, hV, hsk, hVd⟩ := moving_frame_equation B₀ C₀ hB₀ hC₀ b
  have hu : U 1 = (R : Matrix2) := hU1
  have hv : V 1 = (R₀ : Matrix2) := hV1
  rw [← hu, ← hv]
  constructor
  · let Iden := fun _ : ℝ => (1 : Matrix2)
    let Z := fun _ : ℝ => (0 : Matrix2)
    have hI (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) : Iden t ∈ SU2 :=
      (1 : SU2).property
    have hZ (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) : (Z t)ᴴ = -Z t := by
      simp only [Z, Matrix.conjTranspose_zero, neg_zero]
    have hId (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt Iden (-(Z t * Iden t)) (Icc 0 1) t := by
      simp only [Z, zero_mul, neg_zero]
      exact hasDerivWithinAt_const t (Icc 0 1) (1 : Matrix2)
    have hDZ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        ‖D B C hB a t - Z t‖ ≤ r * w t := by
      rw [show Z t = 0 from rfl, sub_zero]
      exact hsmall t ht
    exact compare_frames U Iden (D B C hB a) Z (matrixMultiplicationPath X) r
      hU0 rfl hU hI hZ hUd hId hDZ
  · exact compare_frames U V (D B C hB a) (D B₀ C₀ hB₀ b) (matrixMultiplicationPath X) d
      hU0 hV0 hU hV hsk hUd hVd hdiff

end KnotHolonomy.ProofExecution20261113.OriginalTheInteractionOfTwoUnitaryTransportIncrementsUsesOnlyThePhysicalTimeMass
