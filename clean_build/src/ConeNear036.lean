import RetainedCone036

noncomputable section

open Set Filter Topology
open scoped BigOperators
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

namespace Knot036.Chart

open private planeFirst_apply from AxialDet036

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

private theorem plane_norm_sq_split (v : Plane) :
    ‖v‖ ^ 2 = ‖planeFirst v‖ ^ 2 + ‖planeLast v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq v, EuclideanSpace.norm_sq_eq (planeFirst v),
    EuclideanSpace.norm_sq_eq (planeLast v), Fin.sum_univ_add (a := 2) (b := 2)] <;>
    simp only [planeFirst_apply, planeLast_apply]

theorem cone_ball (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    Metric.ball (0 : Plane) (ε / 2) ⊆ coneModel n '' Metric.ball (0 : Plane) ε := by
  intro v hv
  obtain ⟨z, hz⟩ := coverMap_surjective (n := n) hn.ne' (planeLast v)
  let w := axisBase (planeFirst v) + axisNorm z
  have hFirst : planeFirst w = planeFirst v := by
    dsimp only [w]
    rw [map_add, planeFirst_left, planeFirst_norm, add_zero]
  have hLast : planeLast w = z := by
    dsimp only [w]
    rw [map_add, planeLast_base, planeLast_right, zero_add]
  have hzNorm : ‖z‖ = ‖planeLast v‖ :=
    (coverMap_norm n z).symm.trans (congrArg (fun a : Axis2 => ‖a‖) hz)
  have hSq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [plane_norm_sq_split w, plane_norm_sq_split v, hFirst, hLast, hzNorm]
  have hNorm : ‖w‖ = ‖v‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq
  refine ⟨w, ?_, ?_⟩
  · have hvNorm : ‖v‖ < ε / 2 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hv
    change dist w 0 < ε
    rw [dist_zero_right, hNorm]
    linarith only [hvNorm, hε]
  · rw [coneModel, hFirst, hLast, hz, lastFirst_sum]

theorem cone_eventually (n : ℕ) (hn : 0 < n) (P : Plane → Prop)
    (he : ∀ᶠ v in 𝓝 (0 : Plane), P (coneModel n v)) :
    ∀ᶠ v in 𝓝 (0 : Plane), P v := by
  have hNear : {v : Plane | P (coneModel n v)} ∈ 𝓝 (0 : Plane) := he
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  change {v : Plane | P v} ∈ 𝓝 (0 : Plane)
  refine Metric.mem_nhds_iff.mpr ⟨ε / 2, half_pos hε, ?_⟩
  intro v hv
  obtain ⟨w, hw, rfl⟩ := cone_ball n hn ε hε hv
  exact hBall hw

#print axioms cone_ball
#print axioms cone_eventually

end Knot036.Chart
end
