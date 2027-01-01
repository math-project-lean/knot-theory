import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21WithinPacket
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhysicalEndpointComparison
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21WithinEndpoint
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 PositiveWeightSupply NativeEndParameterGeometry
open GG13 GG14 GG15Transport GG17 GG21PositiveAxisPoint GG21WithinPacket
open GG21OriginalParallel GG17ParallelCurve GG21PhysicalEndpointComparison
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle) (ε : ℝ) (hε : 0 < ε)

def originalAnchor : physicalEndOpen S.completion true :=
  ⟨(withinPacket S hS hAb anchor ε hε).physicalPath 0,(withinPacket_domain S hS hAb anchor ε hε 0).1⟩

/-- Actual selected small positive curve application, with all domain and
strict-tail hypotheses now internally produced from the original outer end. -/
theorem within_originalPhysical_endpoint
    (A : Fiber S.bundle ((withinPacket S hS hAb anchor ε hε).physicalPath 0)) :
    let D := withinPacket S hS hAb anchor ε hε
    originalPhysicalTransport S true (originalAnchor S hS hAb anchor ε hε) D.physicalPath
      (fun t=>(withinPacket_domain S hS hAb anchor ε hε t).1) 0 A 1 =
      ((S.atlas.charts (positiveAxisSurface (d:=d) anchor)).fiberIsometry
        ⟨D.lift 1,D.lift_offAxis 1⟩).symm
        (actualCurveTransport S hS hAb (positiveAxisSurface (d:=d) anchor) (positiveAxisPoint S anchor)
          (positiveAxisPoint_strictTail S anchor) D.lift 0 (D.lift_domain 0)
          ((S.atlas.charts (positiveAxisSurface (d:=d) anchor)).fiberIsometry D.start A) 1) := by
  let D := withinPacket S hS hAb anchor ε hε
  exact originalPhysicalTransport_endpoint S hS hAb (positiveAxisSurface (d:=d) anchor)
    (positiveAxisPoint S anchor) (positiveAxisPoint_strictTail S anchor) true
    (originalAnchor S hS hAb anchor ε hε) D.lift D.lift_offAxis
    (fun t=>(withinPacket_domain S hS hAb anchor ε hε t).1)
    (actualPositiveNativeLift_contDiff nu _) 0 1 A (D.lift_domain 0)
    (fun t ht=>D.lift_domain t) (fun t ht=>(withinPacket_domain S hS hAb anchor ε hε t).2) (by norm_num)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21WithinEndpoint
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21WithinPacket.withinPacket_domain
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21WithinEndpoint.within_originalPhysical_endpoint
