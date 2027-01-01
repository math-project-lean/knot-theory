import CorePiece
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1300000
open Set Function Filter Topology
namespace Knot036.Tail

variable {X Y : Type*} [TopologicalSpace X] (π : X → Y) (r : X → ℝ) (w : ℝ → Y → ℝ)
  (compact : IsCompact {p | r p ≤ 0})
  (pos : ∀ t p, 0 < w t (π p)) (cts : ∀ t, Continuous (fun p => w t (π p)))
  (out : ∀ t p, 0 < r p → w t (π p) = Real.exp (t * r p))

include compact pos cts out in
theorem end_ratio (onto : Surjective π) (t b : ℝ) (ht : t ≤ b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y, (w b y)⁻¹ * w t y ≤ K := by
  obtain ⟨L,hL⟩ := compact.bddAbove_image
    (((cts b).inv₀ (fun p => (pos b p).ne')).mul (cts t)).continuousOn
  refine ⟨max 1 L,le_max_of_le_left zero_le_one,?_⟩
  intro y
  obtain ⟨p,rfl⟩ := onto y
  by_cases hp : r p ≤ 0
  · exact le_max_of_le_right (hL ⟨p,hp,rfl⟩)
  have h := lt_of_not_ge hp
  apply le_max_of_le_left
  rw [out b p h, out t p h, inv_mul_le_iff₀ (Real.exp_pos _), mul_one, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right ht h.le

include compact pos cts out in
theorem end_bounds (hc : Continuous r) (t : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ p,
      (w t (π p) ≤ K * Real.exp (t * r p)) ∧
        ((w t (π p))⁻¹ ≤ K * Real.exp (-t * r p)) :=
  by
    classical
    have h : ContinuousOn r {p | r p ≤ 0} := hc.continuousOn
    · have h₁ : ContinuousOn (fun p => w t (π p) / Real.exp (t * r p)) {p | r p ≤ 0} :=
        (cts t).continuousOn.div (continuousOn_const.mul h).rexp (fun _ _ => (Real.exp_pos _).ne')
      have h₂ : ContinuousOn (fun p => (w t (π p))⁻¹ / Real.exp (-t * r p)) {p | r p ≤ 0} :=
        ((cts t).inv₀ (fun p => (pos t p).ne')).continuousOn.div
          (continuousOn_const.mul h).rexp (fun _ _ => (Real.exp_pos _).ne')
      obtain ⟨M,hM⟩ := compact.bddAbove_image h₁
      obtain ⟨N,hN⟩ := compact.bddAbove_image h₂
      set K := max 1 (max M N)
      have hK : 1 ≤ K := le_max_left _ _
      refine ⟨K,hK,?_⟩
      intro p
      by_cases hp : r p ≤ 0
      · exact ⟨(div_le_iff₀ (Real.exp_pos _)).mp
          (le_max_of_le_right (le_max_of_le_left (hM ⟨p,hp,rfl⟩))),
           (div_le_iff₀ (Real.exp_pos _)).mp
          (le_max_of_le_right (le_max_of_le_right (hN ⟨p,hp,rfl⟩)))⟩
      rw [out t p (lt_of_not_ge hp), neg_mul, Real.exp_neg]
      exact ⟨le_mul_of_one_le_left (Real.exp_pos _).le hK,
        le_mul_of_one_le_left (inv_pos.mpr (Real.exp_pos _)).le hK⟩

#print axioms end_ratio
#print axioms end_bounds
end Knot036.Tail
end
