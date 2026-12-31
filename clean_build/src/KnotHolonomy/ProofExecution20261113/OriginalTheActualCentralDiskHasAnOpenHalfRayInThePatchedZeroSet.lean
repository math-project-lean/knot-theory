import KnotHolonomy.ProofExecution20261113.OriginalCompactZeroSurgeryNeedsOnlyTheActualArrowsAtTheCenter

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped Topology NNReal

open KnotHolonomy.ProofExecution20261113.OriginalCompactZeroSurgeryNeedsOnlyTheActualArrowsAtTheCenter

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualCentralDiskHasAnOpenHalfRayInThePatchedZeroSet

universe u v

set_option maxHeartbeats 1950000000

private theorem half_angle_rotation (z : ℂ) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ w ^ 2 * ((‖z‖ : ℝ) : ℂ) = z := by
  let w := Circle.exp (Complex.arg z / 2)
  refine ⟨(w : ℂ), w.norm_coe, ?_⟩
  have hs : w * w = Circle.exp (Complex.arg z) := by
    unfold w
    rw [← Circle.exp_add, add_halves]
  rw [sq, ← Circle.coe_mul, hs, Circle.coe_exp, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

private theorem radial_size (t : ℝ≥0) :
    ‖((t : ℝ) : ℂ)‖₊ = t := by
  apply NNReal.coe_injective
  change ‖Complex.ofReal t.val‖ = t.val
  exact Complex.norm_of_nonneg (r := t.val) t.property

theorem the_actual_central_disk_has_an_open_half_ray_in_the_patched_zero_set :
  ∀ (X : Type u) [TopologicalSpace X] [Zero X] (Q : Type v) [TopologicalSpace Q] [T2Space Q]
    (π₀ : X → Q) (K : Set X) (C : Set Q) (κ : X → ℂ) (ξ : ℂ → X) (ε : ℝ≥0),
    Continuous π₀ → IsCompact K → IsCompact C → π₀ 0 ∉ C →
    Continuous κ → κ 0 = 0 → 0 < ε →
    let D := {z : ℂ | ‖z‖₊ < ε}
    ContinuousOn ξ D → ξ 0 = 0 →
    (∀ᶠ z in 𝓝 (0 : ℂ), ξ z ∈ K ∧ κ (ξ z) = z) →
    (∀ᶠ x in 𝓝 (0 : X), x ∈ K → κ x ∈ D ∧ ξ (κ x) = x) →
    (∀ x ∈ K, π₀ x = π₀ 0 → x = 0) →
    (∀ z ∈ D, ∀ w : ℂ, ‖w‖ = 1 → π₀ (ξ (w ^ 2 * z)) = π₀ (ξ z)) →
    (∀ x ∈ K, ∀ y ∈ K, π₀ x = π₀ y → ‖κ x‖ = ‖κ y‖) →
    let s := fun t : ℝ≥0 => ξ ((t : ℝ) : ℂ)
    let Z := C ∪ π₀ '' K
    IsCompact Z ∧ π₀ 0 ∈ Z ∧
    ∃ d : ℝ≥0, 0 < d ∧ Set.MapsTo (π₀ ∘ s) (Set.Iic d) Z ∧
      Set.InjOn (π₀ ∘ s) (Set.Iic d) ∧
      IsOpen {z : Z | z.val ∈ (π₀ ∘ s) '' Set.Iio d} ∧
      ∃ e : Set.Iio d ≃ₜ {z : Z | z.val ∈ (π₀ ∘ s) '' Set.Iio d},
        ∀ t, (e t).val.val = π₀ (s t.val) := by
  intro X _ _ Q _ _ π₀ K C κ ξ ε hp hk hc hout hκ hκ0 hε D hξ hξ0 hsec hinv hcenter hrot hnorm s
  let r : ℝ≥0 → ℂ := fun t => ((t : ℝ) : ℂ)
  let f : X → ℝ≥0 := fun x => ‖κ x‖₊
  have hr : Continuous r := Complex.continuous_ofReal.comp NNReal.continuous_coe
  have hr0 : r 0 = 0 := by simp [r]
  have hs0 : s 0 = 0 := by
    change ξ (r 0) = 0
    rw [hr0, hξ0]
  have hf : ContinuousAt f 0 := hκ.nnnorm.continuousAt
  have hf0 : f 0 = 0 := by simp [f, hκ0]
  refine compact_zero_surgery_needs_only_the_actual_arrows_at_the_center
    X Q π₀ K C s f hp hk hc hout hs0 hf hf0 hcenter ?_ ?_
  · have hlim : Tendsto r (𝓝 0) (𝓝 0) := by
      have h := hr.tendsto 0
      rwa [hr0] at h
    have hgood : ∀ᶠ t in 𝓝 (0 : ℝ≥0), s t ∈ K ∧ κ (s t) = r t :=
      hlim.eventually hsec
    obtain ⟨b, hb, hbsub⟩ := NNReal.nhds_zero_basis.mem_iff.mp hgood
    obtain ⟨a, ha, ha'⟩ := exists_between (lt_min hε hb)
    have hrD : MapsTo r (Iic a) D := by
      intro t ht
      change ‖((t : ℝ) : ℂ)‖₊ < ε
      rw [radial_size]
      exact lt_of_le_of_lt ht (lt_min_iff.mp ha').1
    have hks : ∀ t ≤ a, s t ∈ K ∧ f (s t) = t := by
      intro t ht
      have h : s t ∈ K ∧ κ (s t) = r t := hbsub (ht.trans_lt (lt_min_iff.mp ha').2)
      refine ⟨h.1, ?_⟩
      change ‖κ (s t)‖₊ = t
      rw [h.2]
      exact radial_size t
    refine ⟨a, ha, hξ.comp hr.continuousOn hrD, hks, ?_⟩
    intro t ht u hu he
    have ht' := hks t ht
    have hu' := hks u hu
    have he' : f (s t) = f (s u) :=
      NNReal.coe_injective (hnorm _ ht'.1 _ hu'.1 he)
    exact ht'.2.symm.trans (he'.trans hu'.2)
  · exact hinv.mono fun x hx hxK => by
      obtain ⟨hxD, hback⟩ := hx hxK
      have hrD : r (f x) ∈ D := by
        change ‖(((f x) : ℝ) : ℂ)‖₊ < ε
        rw [radial_size]
        exact hxD
      obtain ⟨w, hw, he⟩ := half_angle_rotation (κ x)
      have hwx : w ^ 2 * r (f x) = κ x := he
      have h := hrot (r (f x)) hrD w hw
      rw [hwx, hback] at h
      exact h

private theorem checkedExpected :
  ∀ (X : Type u) [TopologicalSpace X] [Zero X] (Q : Type v) [TopologicalSpace Q] [T2Space Q]
    (π₀ : X → Q) (K : Set X) (C : Set Q) (κ : X → ℂ) (ξ : ℂ → X) (ε : ℝ≥0),
    Continuous π₀ → IsCompact K → IsCompact C → π₀ 0 ∉ C →
    Continuous κ → κ 0 = 0 → 0 < ε →
    let D := {z : ℂ | ‖z‖₊ < ε}
    ContinuousOn ξ D → ξ 0 = 0 →
    (∀ᶠ z in 𝓝 (0 : ℂ), ξ z ∈ K ∧ κ (ξ z) = z) →
    (∀ᶠ x in 𝓝 (0 : X), x ∈ K → κ x ∈ D ∧ ξ (κ x) = x) →
    (∀ x ∈ K, π₀ x = π₀ 0 → x = 0) →
    (∀ z ∈ D, ∀ w : ℂ, ‖w‖ = 1 → π₀ (ξ (w ^ 2 * z)) = π₀ (ξ z)) →
    (∀ x ∈ K, ∀ y ∈ K, π₀ x = π₀ y → ‖κ x‖ = ‖κ y‖) →
    let s := fun t : ℝ≥0 => ξ ((t : ℝ) : ℂ)
    let Z := C ∪ π₀ '' K
    IsCompact Z ∧ π₀ 0 ∈ Z ∧
    ∃ d : ℝ≥0, 0 < d ∧ Set.MapsTo (π₀ ∘ s) (Set.Iic d) Z ∧
      Set.InjOn (π₀ ∘ s) (Set.Iic d) ∧
      IsOpen {z : Z | z.val ∈ (π₀ ∘ s) '' Set.Iio d} ∧
      ∃ e : Set.Iio d ≃ₜ {z : Z | z.val ∈ (π₀ ∘ s) '' Set.Iio d},
        ∀ t, (e t).val.val = π₀ (s t.val) := the_actual_central_disk_has_an_open_half_ray_in_the_patched_zero_set.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualCentralDiskHasAnOpenHalfRayInThePatchedZeroSet
