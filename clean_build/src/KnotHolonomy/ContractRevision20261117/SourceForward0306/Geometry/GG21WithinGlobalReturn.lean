import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21OutgoingPositivePacket
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhysicalEndpointComparison
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21WithinEndpoint
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ClosedCurveCalibration
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21WithinNormalizedReturn
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21WithinGlobalReturn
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

open GG21WithinNormalizedReturn GG21EndBoundaryCurve GG21GlobalEndTransport

/-- The actual projected original positive curve, not a loop chosen by its
integer class. Its endpoint is the actual closed physical endpoint. -/
def originalPositiveLoop :
    Path (endBoundary S.completion true (originalAnchor S hS hAb anchor ε hε)
      ((withinPacket S hS hAb anchor ε hε).physicalPath 0))
      (endBoundary S.completion true (originalAnchor S hS hAb anchor ε hε)
        ((withinPacket S hS hAb anchor ε hε).physicalPath 0)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let D := withinPacket S hS hAb anchor ε hε
  have hg := originalBoundaryCurve_smooth S true (originalAnchor S hS hAb anchor ε hε) D.physicalPath
    (fun t=>(withinPacket_domain S hS hAb anchor ε hε t).1) D.physicalPath_smooth
  refine { toFun := fun t=>originalBoundaryCurve S true (originalAnchor S hS hAb anchor ε hε) D.physicalPath t
           continuous_toFun := hg.continuous.comp continuous_subtype_val
           source' := rfl
           target' := ?_ }
  change endBoundary S.completion true (originalAnchor S hS hAb anchor ε hε) (D.physicalPath 1) = _
  rw [D.physicalPath_closed]

/-- Whole original loop homomorphism evaluated on the actual positive curve
and normalized by the SAME produced initial frame. -/
def normalizedGlobalPositiveReturn (a : AdjointModel) : AdjointModel :=
  let D := withinPacket S hS hAb anchor ε hε
  originalNormalizedReadback S hS hAb (positiveAxisSurface (d:=d) anchor) (positiveAxisPoint S anchor)
    (positiveAxisPoint_strictTail S anchor) D.start (D.lift_domain 0)
    (originalEndLoopTransportHom S hAb true (originalAnchor S hS hAb anchor ε hε) (D.physicalPath 0)
      (withinPacket_domain S hS hAb anchor ε hε 0).1
      (FundamentalGroup.fromPath ⟦originalPositiveLoop S hS hAb anchor ε hε⟧)
      (normalizedInitial S hS hAb anchor ε hε a))

theorem normalizedGlobalPositiveReturn_eq_original (a : AdjointModel) :
    normalizedGlobalPositiveReturn S hS hAb anchor ε hε a = normalizedOriginalReturn S hS hAb anchor ε hε a := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let D := withinPacket S hS hAb anchor ε hε
  have h := originalEndLoopTransport_actual_return S hAb true (originalAnchor S hS hAb anchor ε hε)
    D.physicalPath (fun t=>(withinPacket_domain S hS hAb anchor ε hε t).1) 1 (by norm_num)
    D.physicalPath_closed (originalPositiveLoop S hS hAb anchor ε hε)
    (fun t=>by simp only [one_mul]; rfl)
    (normalizedInitial S hS hAb anchor ε hε a) D.physicalPath_smooth
  exact congrArg (originalNormalizedReadback S hS hAb (positiveAxisSurface (d:=d) anchor)
    (positiveAxisPoint S anchor) (positiveAxisPoint_strictTail S anchor) D.start (D.lift_domain 0)) h

theorem normalizedGlobalPositiveReturn_eq_inverse (a : AdjointModel) :
    normalizedGlobalPositiveReturn S hS hAb anchor ε hε a =
      ((S.atlas.charts (positiveAxisSurface (d:=d) anchor)).isotropy 1).symm a := by
  rw [normalizedGlobalPositiveReturn_eq_original,normalizedOriginalReturn_eq_inverse]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21WithinGlobalReturn
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21WithinGlobalReturn.originalPositiveLoop
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21WithinGlobalReturn.normalizedGlobalPositiveReturn_eq_original
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21WithinGlobalReturn.normalizedGlobalPositiveReturn_eq_inverse
