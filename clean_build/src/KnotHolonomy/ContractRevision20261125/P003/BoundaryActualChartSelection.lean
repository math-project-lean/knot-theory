import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualFullChart
import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualFullLift
import KnotHolonomy.ContractRevision20261125.P003.BoundaryFixedTimeDiffeomorph

/-! The actual chart selection uses the t=2 slice of the SAME derived
four-dimensional partial diffeomorphism whose inverse supplies overlaps.
No independent choice of a three-dimensional lift is substituted. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryActualChartSelection
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ReferenceConnection
open BoundaryNativeEndFullChart BoundaryActualFullLift BoundaryActualFullChart
open BoundaryFixedTimeDiffeomorph BoundaryI01Atlas

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}

abbrev E3 := BoundaryI01Atlas.E3

def fullLift (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) :
    FullLift S.completion (originalChart S side c).chart side n (c,sliceTime) :=
  actualFullLift S hS side sliceTime sliceTime_gt_one c

def data (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) : LiftData S side c where
  domain := inclusion sliceTime ⁻¹' (fullLift S hS side c).chart.source
  map := fun x => (fullLift S hS side c).chart (inclusion sliceTime x)
  reverse := (fullLift S hS side c).reverse
  domain_open := (fullLift S hS side c).chart.open_source.preimage
    (inclusion_smooth sliceTime).continuous
  axis_mem := (fullLift S hS side c).axis_mem
  domain_subset := fun x hx => (fullLift S hS side c).source_native (inclusion sliceTime x) hx
  smooth := (fullLift S hS side c).chart.contMDiffOn.comp
    (inclusion_smooth sliceTime).contMDiffOn (fun _ hx => hx)
  mapsTo := fun x hx => (fullLift S hS side c).target_uniform
    ((fullLift S hS side c).chart.map_source hx)
  projects := fun x hx => (fullLift S hS side c).physical_square (inclusion sliceTime x) hx
  deck := fun k x hx => (fullLift S hS side c).deck k (inclusion sliceTime x) hx

def nativeDomain (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) : Set E3 :=
  BoundaryActualFullChart.domain (data S hS side c) hS.metric.1.ne'

def lift (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) : E3 → Model 4 :=
  coordinateLift (data S hS side c)

theorem nativeDomain_open (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) : IsOpen (nativeDomain S hS side c) :=
  domain_open (data S hS side c) hS.metric.1.ne'

theorem nativeDomain_subset (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) :
    nativeDomain S hS side c ⊆ fullChartDomain (ASDGeometry.endKnot (K := K) side) c :=
  domain_subset_original (data S hS side c) hS.metric.1.ne'

theorem nativeDomain_inner (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) {x : E3} (hx : x ∈ nativeDomain S hS side c) :
    ‖(splitModel x).2‖ < innerRadius (ASDGeometry.endKnot (K := K) side) :=
  domain_innerRadius (data S hS side c) hS.metric.1.ne' hx

theorem nativeDomain_deck (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) (g : ZMod n) {x : E3}
    (hx : x ∈ nativeDomain S hS side c) :
    fullDeck n hS.metric.1.ne' g x ∈ nativeDomain S hS side c :=
  domain_deck (data S hS side c) hS.metric.1.ne' g hx

theorem nativeDomain_axis (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) : axisCoordinate c ∈ nativeDomain S hS side c :=
  axisCoordinate_mem (data S hS side c) hS.metric.1.ne'

theorem nativeDomain_fullSource (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) {x : E3} (hx : x ∈ nativeDomain S hS side c) :
    inclusion sliceTime ((fullChart c).symm x) ∈ (fullLift S hS side c).chart.source :=
  domain_lift_mem (data S hS side c) hS.metric.1.ne' hx

theorem lift_apply (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) (x : E3) :
    lift S hS side c x =
      (fullLift S hS side c).chart (inclusion sliceTime ((fullChart c).symm x)) := rfl

theorem lift_smooth (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) :
    ContDiffOn ℝ ∞ (lift S hS side c) (nativeDomain S hS side c) :=
  coordinateLift_smooth (data S hS side c) hS.metric.1.ne'

theorem lift_target (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) {x : E3} (hx : x ∈ nativeDomain S hS side c) :
    lift S hS side c x ∈ (fullLift S hS side c).chart.target :=
  (fullLift S hS side c).chart.map_source (nativeDomain_fullSource S hS side c hx)

theorem lift_mem_uniform (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) {x : E3} (hx : x ∈ nativeDomain S hS side c) :
    lift S hS side c x ∈
      ASDGeometry.uniformizingSource S.completion n (originalChart S side c).chart :=
  coordinateLift_mem (data S hS side c) hS.metric.1.ne' hx

theorem lift_projects (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) {x : E3} (hx : x ∈ nativeDomain S hS side c) :
    ASDGeometry.uniformizingMap S.completion n (originalChart S side c).chart (lift S hS side c x) =
      ASDGeometry.openEndMap (d := d) side
        (fullProjection (ASDGeometry.endKnot (K := K) side) n c x,sliceTime) :=
  coordinateLift_projects (data S hS side c) hS.metric.1.ne' hx

/-- The full inverse recovers the exact native source before any chart
coefficient or tensor is read. -/
theorem lift_inverse (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) {x : E3} (hx : x ∈ nativeDomain S hS side c) :
    (fullLift S hS side c).chart.symm (lift S hS side c x) =
      inclusion sliceTime ((fullChart c).symm x) :=
  (fullLift S hS side c).chart.toPartialEquiv.left_inv
    (nativeDomain_fullSource S hS side c hx)

theorem lift_inverse_coordinate (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (c : Circle) {x : E3} (hx : x ∈ nativeDomain S hS side c) :
    fullChart c ((fullLift S hS side c).chart.symm (lift S hS side c x)).1 = x := by
  rw [lift_inverse S hS side c hx]
  exact (fullChart c).right_inv (nativeDomain_subset S hS side c hx).1

#print axioms data
#print axioms lift_smooth
#print axioms lift_inverse_coordinate

end KnotHolonomy.ContractRevision20261125.P003.BoundaryActualChartSelection
