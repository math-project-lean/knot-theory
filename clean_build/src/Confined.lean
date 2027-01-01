import LocalPair

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 970000

open MeasureTheory Filter Set Topology
open scoped ContDiff
namespace Knot036.Chart

abbrev Kernel := ℝ → Plane → Plane → Fibre

structure Confined (K : Set Plane) (F : Kernel) : Prop where
  compact : IsCompact K
  jointly : ContinuousOn (fun p : ℝ × Plane × Plane => F p.1 p.2.1 p.2.2)
    (Ioi 0 ×ˢ univ)
  left : ∀ t, 0 < t → ∀ y ∉ K, ∀ z, F t y z = 0
  right : ∀ t, 0 < t → ∀ y z, z ∉ K → F t y z = 0

namespace Confined
variable {K : Set Plane} {F : Kernel} (h : Confined K F)
include h
theorem centre (t : ℝ) (ht : 0 < t) (y : Plane) : Continuous (F t y) := by
  have hmap : MapsTo (fun z : Plane => (t,y,z)) univ (Ioi 0 ×ˢ univ) := fun _ _ => ⟨ht,trivial⟩
  exact continuousOn_univ.mp (h.jointly.comp (by fun_prop) hmap)

theorem supported (t : ℝ) (ht : 0 < t) (y : Plane) : tsupport (F t y) ⊆ K := by
  apply closure_minimal _ h.compact.isClosed
  intro z hz
  exact Classical.byContradiction fun he => hz (h.right t ht y z he)

theorem compactly (t : ℝ) (ht : 0 < t) (y : Plane) : HasCompactSupport (F t y) :=
  h.compact.of_isClosed_subset (isClosed_tsupport _) (h.supported t ht y)

theorem section_mem (t : ℝ) (ht : 0 < t) (y : Plane) : MemLp (F t y) 2 volume :=
  (h.centre t ht y).memLp_of_hasCompactSupport (h.compactly t ht y)

theorem section_rep (t : ℝ) (ht : 0 < t) (y : Plane) :
    (bin (F t y) : Plane → Fibre) =ᵐ[volume] F t y := by
  rw [bin, dite_eq_left (h.section_mem t ht y)]
  exact (h.section_mem t ht y).coeFn_toLp

theorem bound (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (t/2) (2*t), ∀ y z, ‖F s y z‖ ≤ C := by
  let U := Icc (t/2) (2*t)
  have hcomp : IsCompact (U ×ˢ (K ×ˢ K)) := isCompact_Icc.prod (h.compact.prod h.compact)
  have hs : U ×ˢ (K ×ˢ K) ⊆ Ioi (0:ℝ) ×ˢ (univ : Set (Plane × Plane)) := by
    intro p hp
    exact ⟨lt_of_lt_of_le (half_pos ht) hp.1.1,trivial⟩
  obtain ⟨C,hC⟩ := hcomp.exists_bound_of_continuousOn (h.jointly.mono hs)
  refine ⟨max C 0, le_max_right _ _,?_⟩
  intro s hs' y z
  have hsp := lt_of_lt_of_le (half_pos ht) hs'.1
  by_cases hy : y ∈ K
  · by_cases hz : z ∈ K
    · exact (hC (s,y,z) ⟨hs',hy,hz⟩).trans (le_max_left _ _)
    · rw [h.right s hsp y z hz,norm_zero]; exact le_max_right _ _
  · rw [h.left s hsp y hy z,norm_zero]; exact le_max_right _ _
end Confined

#print axioms Confined
#print axioms Confined.centre
#print axioms Confined.supported
#print axioms Confined.compactly
#print axioms Confined.section_mem
#print axioms Confined.section_rep
#print axioms Confined.bound
end Knot036.Chart
end
