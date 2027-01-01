import P044CompactSurfaceSourceGeometry
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The literal original source-boundary and angular/time cuts carry no
mass in the exact original measures. These facts justify including the
whole compact source, using both full signed angle-time end domains, and
moving finite cuts without a hidden seam contribution. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open Set Function Manifold MeasureTheory
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044SurfaceSeams
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 Completion EndpointIndexContracts
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
local notation "V2" => EuclideanSpace ℝ (Fin 2)

/-- A genuine coordinate affine line in the original end parameter plane. -/
def coordinateLine (i : Fin 2) (c : ℝ) : AffineSubspace ℝ V2 where
  carrier := {z | z i = c}
  smul_vsub_vadd_mem' a p q r hp hq hr := by
    change a * (p i - q i) + r i = c
    change p i = c at hp
    change q i = c at hq
    change r i = c at hr
    rw [hp,hq,hr]
    ring

theorem coordinateLine_ne_top (i : Fin 2) (c : ℝ) : coordinateLine i c ≠ ⊤ := by
  intro h
  let z : V2 := WithLp.toLp 2 (fun _ : Fin 2 => c + 1)
  have hz : z ∈ coordinateLine i c := by rw [h]; trivial
  change c + 1 = c at hz
  linarith

theorem coordinate_line_volume_zero (i : Fin 2) (c : ℝ) :
    volume {z : Model 2 | z i = c} = 0 :=
  Measure.addHaar_affineSubspace volume (coordinateLine i c) (coordinateLine_ne_top i c)

/-- Both sides use the same full angular interval. Its missing endpoints
are null in the literal two-dimensional Lebesgue parameter measure. -/
theorem angular_seams_volume_zero :
    volume ({z : Model 2 | z 0 = 0} ∪ {z : Model 2 | z 0 = 2 * Real.pi}) = 0 :=
  measure_union_null (coordinate_line_volume_zero 0 0)
    (coordinate_line_volume_zero 0 (2 * Real.pi))

/-- Any actual finite time cut, including time zero and time two, is null. -/
theorem time_cut_volume_zero (t : ℝ) : volume {z : Model 2 | z 1 = t} = 0 :=
  coordinate_line_volume_zero 1 t

/-- The actual intrinsic compact-source boundary is precisely the two
original circles in the genuine ambient source coordinate plane. -/
theorem original_source_boundary_circles {K : Representative} (d : ImmersedDisk K) :
    SourceBoundary d = Subtype.val ⁻¹'
      (Metric.sphere (0 : E2) 1 ∪
        Metric.sphere (punctureGeometry d).center (punctureGeometry d).radius) :=
  annulus_boundary (punctureGeometry d).center (punctureGeometry d).radius_pos
    (punctureGeometry d).source_ball

/-- The literal properSourceAreaMeasure gives the original intrinsic
source boundary zero area; no substitute source measure is used. -/
theorem original_source_boundary_area_zero {K : Representative} (d : ImmersedDisk K) :
    properSourceAreaMeasure d (SourceBoundary d) = 0 := by
  rw [properSourceAreaMeasure_apply,original_source_boundary_circles]
  apply measure_mono_null (Set.image_preimage_subset _ _)
  exact measure_union_null (Measure.addHaar_sphere volume (0 : E2) 1)
    (Measure.addHaar_sphere volume (punctureGeometry d).center (punctureGeometry d).radius)

#print axioms angular_seams_volume_zero
#print axioms time_cut_volume_zero
#print axioms original_source_boundary_area_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044SurfaceSeams
