import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalBlowupRegular

/-! # Actual strictly interior half-space coordinates for ordinary smooth charts

A translation places the chosen point at first coordinate 1. The source is
restricted to positive first coordinate, so no artificial boundary is introduced.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

/-- A genuine Euclidean-to-half-space local homeomorphism on the strictly positive translated half-space. -/
def positiveHalfspaceChart (a : E4) : OpenPartialHomeomorph E4 (EuclideanHalfSpace 4) where
  toFun v := (𝓡∂ 4).symm (a + v)
  invFun u := -a + (𝓡∂ 4) u
  source := {v | 0 < (a + v) 0}
  target := {u | 0 < ((𝓡∂ 4) u) 0}
  map_source' v hv := by
    have h : a + v ∈ range (𝓡∂ 4) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact (show 0 < (a + v) 0 from hv).le
    change 0 < ((𝓡∂ 4) ((𝓡∂ 4).symm (a + v))) 0
    rwa [(𝓡∂ 4).right_inv h]
  map_target' u hu := by
    change 0 < (a + (-a + (𝓡∂ 4) u)) 0
    change 0 < ((𝓡∂ 4) u) 0 at hu
    simpa only [add_neg_cancel_left] using hu
  left_inv' v hv := by
    have h : a + v ∈ range (𝓡∂ 4) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact (show 0 < (a + v) 0 from hv).le
    rw [(𝓡∂ 4).right_inv h]
    abel
  right_inv' u _ := by
    rw [add_neg_cancel_left]
    exact (𝓡∂ 4).left_inv u
  open_source := isOpen_lt continuous_const (by fun_prop)
  open_target := isOpen_lt continuous_const (by fun_prop)
  continuousOn_toFun := ((𝓡∂ 4).continuous_symm.comp (continuous_const.add continuous_id)).continuousOn
  continuousOn_invFun := (continuous_const.add (𝓡∂ 4).continuous).continuousOn

theorem positiveHalfspaceChart_model_apply (a v : E4) (hv : v ∈ (positiveHalfspaceChart a).source) :
    (𝓡∂ 4) (positiveHalfspaceChart a v) = a + v := by
  apply (𝓡∂ 4).right_inv
  rw [range_modelWithCornersEuclideanHalfSpace]
  exact (show 0 < (a + v) 0 from hv).le

@[simp] theorem positiveHalfspaceChart_inverse (a : E4) (u : EuclideanHalfSpace 4) :
    (positiveHalfspaceChart a).symm u = -a + (𝓡∂ 4) u := rfl

theorem positiveHalfspaceChart_smooth (a : E4) :
    ContMDiffOn 𝓘(ℝ, E4) (𝓡∂ 4) ∞ (positiveHalfspaceChart a) (positiveHalfspaceChart a).source := by
  have ht : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ (fun v : E4 => a + v) :=
    (contDiff_const.add contDiff_id).contMDiff
  exact (𝓡∂ 4).contMDiffOn_symm.comp ht.contMDiffOn (by
    intro v hv
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact (show 0 < (a + v) 0 from hv).le)

theorem positiveHalfspaceChart_inverse_smooth (a : E4) :
    ContMDiff (𝓡∂ 4) 𝓘(ℝ, E4) ∞ (positiveHalfspaceChart a).symm :=
  contMDiff_const.add (𝓡∂ 4).contMDiff

/-- The center-dependent translation is explicit and has no orientation reversal. -/
def interiorChartShift (v : E4) : E4 := EuclideanSpace.single 0 1 - v

theorem interiorChartShift_first (v : E4) : (interiorChartShift v + v) 0 = 1 := by
  simp [interiorChartShift]

theorem mem_positiveHalfspaceChart_at_center (v : E4) :
    v ∈ (positiveHalfspaceChart (interiorChartShift v)).source := by
  change 0 < (interiorChartShift v + v) 0
  rw [interiorChartShift_first]
  exact zero_lt_one

/-- Smoothness of a model-space coordinate change implies the exact corner-coordinate test. -/
theorem halfspace_coordinate_test_of_smooth (e : OpenPartialHomeomorph (EuclideanHalfSpace 4) (EuclideanHalfSpace 4))
    (he : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ e e.source) :
    ContDiffOn ℝ ∞ ((𝓡∂ 4) ∘ e ∘ (𝓡∂ 4).symm)
      ((𝓡∂ 4).symm ⁻¹' e.source ∩ range (𝓡∂ 4)) := by
  exact ((𝓡∂ 4).contMDiff.comp_contMDiffOn
    (he.comp ((𝓡∂ 4).contMDiffOn_symm.mono inter_subset_right) (fun _ hx => hx.1))).contDiffOn

end KnotHolonomy.Dots.Development.ImmersedCobordism
