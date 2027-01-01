import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OutgoingPositivePacket
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhysicalEndpointComparison
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21WithinEndpoint
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ClosedCurveCalibration

set_option maxHeartbeats 12000000
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21WithinNormalizedReturn
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply NativeEndParameterGeometry
open GG13 GG14 GG15Transport GG17 GG21PositiveAxisPoint GG21OutgoingPositivePacket
open GG21OriginalParallel GG17ParallelCurve GG21PhysicalEndpointComparison
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle) (ε : ℝ) (hε : 0 < ε)

open GG21WithinPacket GG21WithinEndpoint GG17PhysicalEndpoint GG17PhysicalParallel GG21ClosedCurveCalibration

def normalizedInitial (a : AdjointModel) : Fiber S.bundle ((withinPacket S hS hAb anchor ε hε).physicalPath 0) :=
  let D := withinPacket S hS hAb anchor ε hε
  originalNormalizedStart S hS hAb (positiveAxisSurface (d:=d) anchor) (positiveAxisPoint S anchor)
    (positiveAxisPoint_strictTail S anchor) D.start (D.lift_domain 0) a

def normalizedOriginalReturn (a : AdjointModel) : AdjointModel :=
  let D := withinPacket S hS hAb anchor ε hε
  originalNormalizedReadback S hS hAb (positiveAxisSurface (d:=d) anchor) (positiveAxisPoint S anchor)
    (positiveAxisPoint_strictTail S anchor) D.start (D.lift_domain 0)
    (closedOriginalPhysicalReturn S true (originalAnchor S hS hAb anchor ε hε) D.physicalPath
      (fun t=>(withinPacket_domain S hS hAb anchor ε hε t).1) 1 D.physicalPath_closed
      (normalizedInitial S hS hAb anchor ε hε a))

theorem original_endpoint_normalizedInitial (a : AdjointModel) :
    let D := withinPacket S hS hAb anchor ε hε
    originalPhysicalTransport S true (originalAnchor S hS hAb anchor ε hε) D.physicalPath
      (fun t=>(withinPacket_domain S hS hAb anchor ε hε t).1) 0 (normalizedInitial S hS hAb anchor ε hε a) 1 =
      D.physicalTransport (GG17FrameInput.actualFrame S hS hAb (positiveAxisSurface (d:=d) anchor)
        (positiveAxisPoint S anchor) (positiveAxisPoint_strictTail S anchor) D.start.val (D.lift_domain 0) a) 1 := by
  have h := within_originalPhysical_endpoint S hS hAb anchor ε hε (normalizedInitial S hS hAb anchor ε hε a)
  simpa only [normalizedInitial,originalNormalizedStart,LinearIsometryEquiv.apply_symm_apply,
    GG17Data.physicalTransport,actualPhysicalTransport] using h

/-- SAME closed original fibre cast and SAME normalized initial frame connect
actual given-coefficient transport to the constructed GG17 positive return. -/
theorem normalizedOriginalReturn_eq_actual (a : AdjointModel) :
    normalizedOriginalReturn S hS hAb anchor ε hε a = (withinPacket S hS hAb anchor ε hε).positiveReturn a := by
  let D := withinPacket S hS hAb anchor ε hε
  have he := original_endpoint_normalizedInitial S hS hAb anchor ε hε a
  have hc := congrArg (fun v : Fiber S.bundle (D.physicalPath 1) =>
    originalNormalizedReadback S hS hAb (positiveAxisSurface (d:=d) anchor) (positiveAxisPoint S anchor)
      (positiveAxisPoint_strictTail S anchor) D.start (D.lift_domain 0)
      (show Fiber S.bundle (D.physicalPath 0) from D.physicalPath_closed ▸ v)) he
  exact hc.trans (D.positiveReturn_physical_endpoint a).symm

theorem normalizedOriginalReturn_eq_inverse (a : AdjointModel) :
    normalizedOriginalReturn S hS hAb anchor ε hε a =
      ((S.atlas.charts (positiveAxisSurface (d:=d) anchor)).isotropy 1).symm a := by
  rw [normalizedOriginalReturn_eq_actual]
  exact (withinPacket S hS hAb anchor ε hε).positiveReturn_eq_inverse a
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21WithinNormalizedReturn
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21WithinNormalizedReturn.original_endpoint_normalizedInitial
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21WithinNormalizedReturn.normalizedOriginalReturn_eq_actual
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21WithinNormalizedReturn.normalizedOriginalReturn_eq_inverse
