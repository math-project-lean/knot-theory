import KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceTransitionInverseJacobian

/-! # The reverse actual mixed transition has the same coherent orientation -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry HalfspaceAtlas

theorem positive_weight_of_inverse_product (A B R : ℝ) (hAB : A * B = 1) (hRA : 0 < R * A) : 0 < R * B := by
  have hB : B ≠ 0 := by
    intro h
    rw [h, mul_zero] at hAB
    exact zero_ne_one hAB
  have he : R * B = (R * A) * (B * B) := by
    calc
      R * B = R * (A * B) * B := by rw [hAB, mul_one]
      _ = (R * A) * (B * B) := by ring
  rw [he]
  exact mul_pos hRA (mul_self_pos.mpr hB)

def globalExteriorToLocalCoordinates (d : ImmersedDisk K) (a : globalExteriorOpen d)
    (y : ActualDoublePoint d) (x : globalLocalOpen d y) (v : E4) : E4 :=
  (𝓡∂ 4) (((globalExteriorChart d a).symm.trans (globalLocalChart d y x)) ((𝓡∂ 4).symm v))

def globalExteriorToLocalDomain (d : ImmersedDisk K) (a : globalExteriorOpen d)
    (y : ActualDoublePoint d) (x : globalLocalOpen d y) : Set E4 :=
  (𝓡∂ 4).symm ⁻¹' ((globalExteriorChart d a).symm.trans (globalLocalChart d y x)).source ∩ range (𝓡∂ 4)

/-- Actual old-to-local transition positivity follows from the actual within-derivative inverse identity. -/
theorem globalExteriorToLocal_orientation_positive (d : ImmersedDisk K) (a : globalExteriorOpen d)
    (y : ActualDoublePoint d) (x : globalLocalOpen d y) {v : E4}
    (hv : v ∈ globalExteriorToLocalDomain d a y x) :
    0 < orientationDensity (oldShellAmbientChartAt d a.val) v *
      LinearMap.det (fderivWithin ℝ (globalExteriorToLocalCoordinates d a y x) (range (𝓡∂ 4)) v).toLinearMap := by
  let e := (globalExteriorChart d a).symm.trans (globalLocalChart d y x)
  let u := (𝓡∂ 4).symm v
  have hu : u ∈ e.source := hv.1
  have hmodel : (𝓡∂ 4) u = v := (𝓡∂ 4).right_inv hv.2
  have hw : (𝓡∂ 4) (e u) ∈ globalLocalToExteriorDomain d y x a := by
    refine ⟨?_, ⟨e u, rfl⟩⟩
    change (𝓡∂ 4).symm ((𝓡∂ 4) (e u)) ∈ e.target
    rw [(𝓡∂ 4).left_inv]
    exact e.map_source hu
  have hvalue : globalLocalToExteriorCoordinates d y x a ((𝓡∂ 4) (e u)) = v := by
    change (𝓡∂ 4) (e.symm ((𝓡∂ 4).symm ((𝓡∂ 4) (e u)))) = v
    rw [(𝓡∂ 4).left_inv, e.left_inv hu, hmodel]
  have hpos := globalLocalToExterior_orientation_positive d y x a hw
  rw [hvalue] at hpos
  have hprod := halfspaceCoordinateMap_inverse_jacobian e (global_old_to_local_smooth d a y x)
    (global_local_to_old_smooth d y x a) u hu
  rw [hmodel] at hprod
  exact positive_weight_of_inverse_product _ _ _ hprod hpos

end KnotHolonomy.Dots.Development.ImmersedCobordism
