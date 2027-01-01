import SC25CoordinateCube

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Filter Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry

/-- Closed coordinate cubes shrink to every Euclidean point. -/
theorem exists_coordinateCube_subset (c : E4) (W : Set E4) (hW : W ∈ 𝓝 c) :
    ∃ r : ℝ, 0 < r ∧
      coordinateBox (centeredCubeLower c r) (centeredCubeUpper c r) ⊆ W := by
  have hpre : coordinatesToE4 ⁻¹' W ∈ 𝓝 c.ofLp :=
    coordinatesToE4.continuous.continuousAt.preimage_mem_nhds hW
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨ε/2,by positivity,?_⟩
  intro z hz
  have hdist : dist z.ofLp c.ofLp ≤ ε/2 := by
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    rw [Real.dist_eq,abs_le]
    have h := hz i
    change c i - ε/2 ≤ z i ∧ z i ≤ c i + ε/2 at h
    constructor <;> linarith
  exact hsub (show z.ofLp ∈ Metric.ball c.ofLp ε from lt_of_le_of_lt hdist (by linarith))

/-- The center belongs to the interior of each positive coordinate cube. -/
theorem coordinateCube_mem_nhds (c : E4) (r : ℝ) (hr : 0 < r) :
    coordinateBox (centeredCubeLower c r) (centeredCubeUpper c r) ∈ 𝓝 c := by
  have hpre : (WithLp.ofLp : E4 → (Fin 4 → ℝ)) ⁻¹' Metric.ball c.ofLp r ∈ 𝓝 c :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin 4 => ℝ)).continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds c.ofLp hr)
  apply mem_of_superset hpre
  intro z hz i
  have hdist : dist (z.ofLp i) (c.ofLp i) ≤ dist z.ofLp c.ofLp :=
    (dist_pi_le_iff dist_nonneg).mp le_rfl i
  have hi : dist (z.ofLp i) (c.ofLp i) < r := lt_of_le_of_lt hdist hz
  rw [Real.dist_eq,abs_lt] at hi
  change c i - r ≤ z i ∧ z i ≤ c i + r
  constructor <;> linarith

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
