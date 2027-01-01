import FormFace036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace Knot036.Tail

open Knot036.Chart
open Set
open Filter
open Topology
open scoped ContDiff

/-- Move a point of a convex set into its interior by a smooth deformation
supported in a prescribed neighborhood. -/
theorem half_bump (S : Set Plane) (hS : Convex ℝ S) (hi : (interior S).Nonempty)
    (p : Plane) (hp : p ∈ S) (W : Set Plane) (hw : W ∈ 𝓝 p) :
    ∃ (f : Plane → Plane) (K : Set Plane),
      ContDiff ℝ ∞ f ∧ IsCompact K ∧ K ⊆ W ∧
        (∀ z ∉ K, f z = z) ∧ f p ∈ interior S ∧
        (∀ z ∈ S, f z = z ∨ f z ∈ interior S) ∧ ∀ z ∈ K, f z ∈ W := by
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp hw
  have hrHalf : 0 < r / 2 := by linarith
  let K := Metric.closedBall p (r / 2)
  have hKW : K ⊆ W :=
    (Metric.closedBall_subset_ball (show r / 2 < r by linarith)).trans hrW
  have hpClosure : p ∈ closure (interior S) := by
    rw [hS.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure hp
  have hKn : K ∈ 𝓝 p := Metric.closedBall_mem_nhds p hrHalf
  obtain ⟨q, hq⟩ := mem_closure_iff_nhds.mp hpClosure K hKn
  have hqK : q ∈ K := hq.1
  have hqInterior : q ∈ interior S := hq.2
  let b : ContDiffBump p := ⟨r / 4, r / 2, by linarith, by linarith⟩
  let f : Plane → Plane := fun z ↦ (1 - b z) • z + b z • q
  have hb : ContDiff ℝ ∞ (b : Plane → ℝ) := b.contDiff
  have hbSub : ContDiff ℝ ∞ (fun z : Plane ↦ (1 : ℝ) - b z) :=
    contDiff_const.sub hb
  have hf : ContDiff ℝ ∞ f :=
    (hbSub.smul contDiff_id).add (hb.smul contDiff_const)
  have hbLe (z : Plane) : b z ≤ 1 := b.le_one
  refine ⟨f, K, hf, isCompact_closedBall p (r / 2), hKW, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hbDist : b.rOut ≤ dist z p := by
      change r / 2 ≤ dist z p
      exact (lt_of_not_ge (fun h ↦ hz (Metric.mem_closedBall.mpr h))).le
    have hbZero : b z = 0 := b.zero_of_le_dist hbDist
    simp [f, hbZero]
  · have hbOne : b p = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    simpa [f, hbOne] using hqInterior
  · intro z hz
    by_cases hzero : b z = 0
    · exact Or.inl (by simp [f, hzero])
    · exact Or.inr (hS.combo_self_interior_mem_interior hz hqInterior
        (sub_nonneg.mpr (hbLe z)) (lt_of_le_of_ne (b.nonneg' z) (Ne.symm hzero))
        (sub_add_cancel 1 (b z)))
  · intro z hz
    exact hKW ((convex_closedBall p (r / 2)) hz hqK
      (sub_nonneg.mpr (hbLe z)) (b.nonneg' z) (sub_add_cancel 1 (b z)))

#print axioms half_bump

end Knot036.Tail
