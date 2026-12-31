import KnotHolonomy.ProofExecution20261113.OriginalSmoothPathAndFrameEvaluationPreservesTheSameHolderAndDifferentiatedBoundsOnCompactParameters

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function
open scoped Topology
set_option maxRecDepth 12000
set_option maxHeartbeats 12500000
open scoped ContDiff
set_option maxHeartbeats 46000000
set_option maxRecDepth 26000
set_option synthInstance.maxSize 4096
open KnotHolonomy.ProofExecution20261113.OriginalSmoothPathAndFrameEvaluationPreservesTheSameHolderAndDifferentiatedBoundsOnCompactParameters
set_option maxHeartbeats 109000000
set_option maxRecDepth 45000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheLiftedPathCoefficientHasTheMixedRectangularEstimateEvenForTheActualApproximants

section Rectangles

variable {E H : Type} [NormedAddCommGroup E] [NormedAddCommGroup H]

-- Subtraction of two readings doubles the absolute error. Apply this
-- twice to handle the four corners without any derivative of the readings.
private theorem subtraction_error
    {a b c d : H} {ε : ℝ} (ha : ‖a - c‖ ≤ ε) (hb : ‖b - d‖ ≤ ε) :
    ‖(a - b) - (c - d)‖ ≤ 2 * ε := by
  rw [sub_sub_sub_comm, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add ha hb)

private theorem absorb_error
    {a b : H} {ε C r : ℝ} (he : 0 ≤ ε) (hr : 0 ≤ r)
    (hab : ‖a - b‖ ≤ 4 * ε) (hb : ‖b‖ ≤ C * r) :
    ‖a‖ ≤ max C 4 * (r + ε) := by
  calc
    ‖a‖ = ‖a - b + b‖ := by rw [sub_add_cancel]
    _ ≤ ‖a - b‖ + ‖b‖ := norm_add_le _ _
    _ ≤ 4 * ε + C * r := add_le_add hab hb
    _ ≤ max C 4 * ε + max C 4 * r :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) he)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hr)
    _ = max C 4 * (r + ε) := by rw [add_comm, mul_add]

variable [NormedSpace ℝ E] [NormedSpace ℝ H]

-- The common domain of u and its translate can be lower dimensional.
-- Convexity gives all the segments needed for the mean value estimate.
private theorem translated_domain
    {K : Set E} (hc : Convex ℝ K) (k : E) :
    Convex ℝ {z : E | z ∈ K ∧ z + k ∈ K} := by
  intro x hx y hy a b ha hb hab
  refine ⟨hc hx.1 hy.1 ha hb hab, ?_⟩
  have heq : a • x + b • y + k = a • (x + k) + b • (y + k) := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  rw [heq]
  exact hc hx.2 hy.2 ha hb hab

private theorem translated_derivative
    {u : E → H} {x k : E}
    (hx : HasFDerivAt u (fderiv ℝ u x) x)
    (hk : HasFDerivAt u (fderiv ℝ u (x + k)) (x + k)) :
    HasFDerivAt (fun z => u (z + k) - u z)
      (fderiv ℝ u (x + k) - fderiv ℝ u x) x := by
  have ht : HasFDerivAt (fun z => z + k) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).add_const k
  have hshift : HasFDerivAt (fun z => u (z + k)) (fderiv ℝ u (x + k)) x := by
    exact hk.comp x ht
  exact hshift.sub hx

private theorem exact_rectangle
    {K : Set E} (hc : Convex ℝ K)
    {u : E → H} {C p : ℝ}
    (hd : ∀ z ∈ K, HasFDerivAt u (fderiv ℝ u z) z)
    (hi : ∀ a ∈ K, ∀ b ∈ K,
      ‖fderiv ℝ u a - fderiv ℝ u b‖ ≤ C * dist a b ^ p)
    {x h k : E} (hx : x ∈ K) (hh : x + h ∈ K)
    (hk : x + k ∈ K) (hkh : (x + k) + h ∈ K) :
    ‖(u ((x + k) + h) - u (x + k)) - (u (x + h) - u x)‖ ≤
      C * (‖h‖ * ‖k‖ ^ p) := by
  let S := {z : E | z ∈ K ∧ z + k ∈ K}
  let g : E → H := fun z => u (z + k) - u z
  let A := fun z => fderiv ℝ u (z + k) - fderiv ℝ u z
  have hs : Convex ℝ S := translated_domain hc k
  have hxS : x ∈ S := ⟨hx, hk⟩
  have hhS : x + h ∈ S := by
    refine ⟨hh, ?_⟩
    rw [add_right_comm]
    exact hkh
  have hg : ∀ z ∈ S, HasFDerivWithinAt g (A z) S z := by
    intro z hz
    exact (translated_derivative (k := k) (hd z hz.1)
      (hd (z + k) hz.2)).hasFDerivWithinAt
  have hb : ∀ z ∈ S, ‖A z‖ ≤ C * ‖k‖ ^ p := by
    intro z hz
    have hbound := hi (z + k) hz.2 z hz.1
    rw [dist_eq_norm, add_sub_cancel_left] at hbound
    exact hbound
  have hmean := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hg hb hxS hhS
  rw [add_sub_cancel_left] at hmean
  have heq : (u ((x + k) + h) - u (x + k)) - (u (x + h) - u x) =
      g (x + h) - g x := by
    dsimp [g]
    rw [add_right_comm x k h, sub_sub_sub_comm]
  rw [heq]
  exact hmean.trans_eq (by ring)

end Rectangles

 
theorem uniformly_close_approximations_of_a_smooth_graph_read_have_both_the_first_and_the_rectangular_estimate :
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H],
    ∀ (Ω K : Set E), IsOpen Ω → IsCompact K → Convex ℝ K → K ⊆ Ω →
    ∀ (Q : E → F) (P : E × G → H),
      ContDiffOn ℝ ∞ Q Ω → ContDiffOn ℝ ∞ P (Ω ×ˢ Set.univ) →
    ∀ p L : ℝ, 0 < p → p ≤ 1 → 0 ≤ L →
      let J := Q '' K
      ∃ M : ℝ, 0 < M ∧
      ∀ v : F → G,
      (∀ x ∈ J, ‖v x‖ ≤ L) →
      (∀ x ∈ J, ∀ y ∈ J, ‖v x - v y‖ ≤ L * dist x y ^ p) →
        let u := fun x => P (x, v (Q x))
        ∀ (ε : ℝ), 0 ≤ ε → ∀ W : E → H, (∀ x ∈ K, ‖W x - u x‖ ≤ ε) →
        (∀ x ∈ K, ∀ h : E, x + h ∈ K →
          ‖W (x + h) - W x‖ ≤ M * (‖h‖ ^ p + ε)) ∧
        ((∀ x ∈ J, HasFDerivAt v (fderiv ℝ v x) x ∧ ‖fderiv ℝ v x‖ ≤ L) →
        (∀ x ∈ J, ∀ y ∈ J, ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ L * dist x y ^ p) →
          (∀ x ∈ K, ∀ h : E, x + h ∈ K →
            ‖W (x + h) - W x‖ ≤ M * (‖h‖ + ε)) ∧
          ∀ x ∈ K, ∀ h k : E, x + h ∈ K → x + k ∈ K → (x + k) + h ∈ K →
            ‖(W ((x + k) + h) - W (x + k)) - (W (x + h) - W x)‖ ≤
              M * (‖h‖ * ‖k‖ ^ p + ε)) := by
  intro E F _ _ _ _ G H _ _ _ _ _ Ω K ho hk hc hs Q P hQ hP p L hp hp1 hl
  obtain ⟨C, hC, hread⟩ :=
    the_same_compact_graph_read_after_an_arbitrary_smooth_parameter_map_preserves_both_estimates
      Ω K ho hk hc hs Q P hQ hP p L hp hp1 hl
  refine ⟨max C 4, hC.trans_le (le_max_left _ _), ?_⟩
  intro v hv hiv u ε he W hw
  obtain ⟨_, hi, hderiv⟩ := hread v hv hiv
  have herr : ∀ a ∈ K, ∀ b ∈ K,
      ‖(W a - W b) - (u a - u b)‖ ≤ 2 * ε := by
    intro a ha b hb
    exact subtraction_error (hw a ha) (hw b hb)
  have htwo : 2 * ε ≤ 4 * ε :=
    mul_le_mul_of_nonneg_right (by norm_num) he
  constructor
  · intro x hx h hh
    have hi' : ‖u (x + h) - u x‖ ≤ C * ‖h‖ ^ p := by
      have ha := hi (x + h) hh x hx
      rw [dist_eq_norm, add_sub_cancel_left] at ha
      exact ha
    exact absorb_error he (Real.rpow_nonneg (norm_nonneg _) _)
      ((herr _ hh _ hx).trans htwo) hi'
  · intro hdv hidv
    obtain ⟨hd, hdiff⟩ := hderiv hdv hidv
    have hdu : ∀ x ∈ K, HasFDerivAt u (fderiv ℝ u x) x :=
      fun x hx => (hd x hx).1
    have hbound : ∀ x ∈ K, ‖fderiv ℝ u x‖ ≤ C :=
      fun x hx => (hd x hx).2.2
    constructor
    · intro x hx h hh
      have hmean := hc.norm_image_sub_le_of_norm_fderiv_le
        (fun z hz => (hdu z hz).differentiableAt) hbound hx hh
      rw [add_sub_cancel_left] at hmean
      exact absorb_error he (norm_nonneg h)
        ((herr _ hh _ hx).trans htwo) hmean
    · intro x hx h k hh hmem hkh
      have hrect := exact_rectangle (u := u) (h := h) (k := k)
        hc hdu hdiff hx hh hmem hkh
      have hfour := subtraction_error
        (herr _ hkh _ hmem) (herr _ hh _ hx)
      rw [show 2 * (2 * ε) = 4 * ε by ring] at hfour
      have hr : 0 ≤ ‖h‖ * ‖k‖ ^ p :=
        mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
      exact absorb_error he hr hfour hrect

end KnotHolonomy.ProofExecution20261113.OriginalTheLiftedPathCoefficientHasTheMixedRectangularEstimateEvenForTheActualApproximants
