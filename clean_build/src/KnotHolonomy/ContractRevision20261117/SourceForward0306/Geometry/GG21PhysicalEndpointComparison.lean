import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21NativeTransportRegularity
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhysicalODEReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualNativeODE
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21SkewODEUnique
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21NativeTransportComparison
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21TransportInitial
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhysicalEndpointComparison
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open GG13 GG17PhysicalConnection GG21PhysicalODEReadback GG21NativeTransportRegularity
open GG21NativeTransportCoefficient GG21OriginalParallel
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (hAb : AbelianBoundary S)

open GG21ActualNativeODE GG21SkewODEUnique GG17ParallelCurve GG16 GG15Transport GG14

/-- Actual original physical endpoint equals the inverse native fibre readout
of the independently constructed GG17 parallel-frame transport. -/
theorem originalPhysicalTransport_endpoint
    (p : Completion.Surface d) (z : Model 4) (hz : z ∈ actualStrictTail S p)
    (side : Bool) (anchor : physicalEndOpen S.completion side) (gamma : ℝ→Model 4)
    (hoff : ∀s,gamma s ∈ OffAxisSource (G:=S.completion) nu (S.atlas.charts p).chart)
    (hend : ∀s,(physicalCurve S p gamma hoff s).val ∈ actualEndOpen S.completion side)
    (hg : ContDiff ℝ ∞ gamma) (t0 t1 : ℝ)
    (A : Fiber S.bundle (physicalCurve S p gamma hoff t0))
    (h0 : gamma t0 ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (hbox : ∀t∈Icc t0 t1,gamma t ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (htail : ∀t∈Icc t0 t1,1 < actualAttachedTime d (physicalCurve S p gamma hoff t).val)  (h01 : t0 ≤ t1) :
    originalPhysicalTransport S side anchor (physicalCurve S p gamma hoff) hend t0 A t1 =
      ((S.atlas.charts p).fiberIsometry ⟨gamma t1,hoff t1⟩).symm
        (actualCurveTransport S hS hAb p z hz gamma t0 h0
          ((S.atlas.charts p).fiberIsometry ⟨gamma t0,hoff t0⟩ A) t1) := by
  apply ((S.atlas.charts p).fiberIsometry ⟨gamma t1,hoff t1⟩).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  have he := GG21NativeTransportComparison.originalTransport_eq_actualCurveTransport
    S hS hAb p z hz side anchor gamma hoff hend hg t0 t1 A h0 hbox htail ⟨h01,le_rfl⟩
  rw [GG21TransportInitial.nativePhysicalTransport_initial] at he
  exact he
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhysicalEndpointComparison
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhysicalEndpointComparison.originalPhysicalTransport_endpoint
