import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06UniformInterpolation
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
open GC03 GC04
variable {m : ℕ} {g : MetricCoeff m} {I : Set (Coord m)}
theorem closed_chart_unique (hs : ∀ p ∈ I, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p)
    (hn : ∀ p ∈ I, (g p).det ≠ 0) (a b : ℝ) (Y Z : ℝ → Phase m) (he : Y a = Z a)
    (hy : ∀ t ∈ Icc a b, (Y t).1 ∈ I ∧ HasDerivAt Y (spray g (Y t)) t)
    (hz : ∀ t ∈ Icc a b, (Z t).1 ∈ I ∧ HasDerivAt Z (spray g (Z t)) t) :
    EqOn Y Z (Icc a b) := by
  let S := Y '' Icc a b ∪ Z '' Icc a b
  have yC : ContinuousOn Y (Icc a b) := fun t ht => (hy t ht).2.continuousAt.continuousWithinAt
  have zC : ContinuousOn Z (Icc a b) := fun t ht => (hz t ht).2.continuousAt.continuousWithinAt
  have comp : IsCompact S := (isCompact_Icc.image_of_continuousOn yC).union (isCompact_Icc.image_of_continuousOn zC)
  have inc (u : Phase m) (hu : u ∈ S) : u.1 ∈ I := by
    rcases hu with ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩
    · exact (hy t ht).1
    · exact (hz t ht).1
  have loc : LocallyLipschitzOn S (spray g) := by
    intro x hx
    have C := (spray_contDiffAt g x (hs _ (inc _ hx)) (hn _ (inc _ hx))).of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
    obtain ⟨L,V,hV,hL⟩ := C.exists_lipschitzOnWith
    exact ⟨L,V,mem_nhdsWithin_of_mem_nhds hV,hL⟩
  obtain ⟨M,lip⟩ := loc.exists_lipschitzOnWith_of_compact comp
  let Δ := fun s => Y s - Z s
  have d (s) (h : s ∈ Icc a b) : HasDerivAt Δ (spray g (Y s)-spray g (Z s)) s := (hy s h).2.sub (hz s h).2
  intro t ht
  have bnd (s) (h : s ∈ Ico a b) : ‖spray g (Y s)-spray g (Z s)‖ ≤ ((M:ℝ)+1)*‖Δ s‖ + 0 := by
    have hh : s ∈ Icc a b := ⟨h.1,h.2.le⟩
    have y : Y s ∈ S := Or.inl ⟨s,hh,rfl⟩
    have z : Z s ∈ S := Or.inr ⟨s,hh,rfl⟩
    have l := lip.dist_le_mul (x := Y s) y (y := Z s) z
    rw [dist_eq_norm,dist_eq_norm] at l
    change _ ≤ _*‖Y s-Z s‖ + 0
    linarith [norm_nonneg (Y s-Z s)]
  have H := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun s hs => (d s hs).continuousAt.continuousWithinAt)
    (fun s (hs : s ∈ Ico a b) => (d s ⟨hs.1,hs.2.le⟩).hasDerivWithinAt)
    (show ‖Δ a‖ ≤ 0 by simp [Δ,he]) bnd t ht
  rw [gronwallBound_of_K_ne_0 (show (M:ℝ)+1 ≠ 0 by positivity)] at H
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa [Δ] using H) (norm_nonneg _)))
#print axioms closed_chart_unique
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
