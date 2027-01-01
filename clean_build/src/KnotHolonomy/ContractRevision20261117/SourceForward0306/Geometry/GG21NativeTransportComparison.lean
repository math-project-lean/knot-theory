import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21NativeTransportRegularity
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhysicalODEReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualNativeODE
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21SkewODEUnique
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21NativeTransportComparison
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

/-- Whole original-fibre forward transport and the actual GG17 frame transport
agree on the closed interval, with the same actual initial coefficient.
No expected character, chosen logarithm, or parallelism premise is supplied. -/
theorem originalTransport_eq_actualCurveTransport
    (p : Completion.Surface d) (z : Model 4) (hz : z ∈ actualStrictTail S p)
    (side : Bool) (anchor : physicalEndOpen S.completion side) (gamma : ℝ→Model 4)
    (hoff : ∀s,gamma s ∈ OffAxisSource (G:=S.completion) nu (S.atlas.charts p).chart)
    (hend : ∀s,(physicalCurve S p gamma hoff s).val ∈ actualEndOpen S.completion side)
    (hg : ContDiff ℝ ∞ gamma) (t0 t1 : ℝ)
    (A : Fiber S.bundle (physicalCurve S p gamma hoff t0))
    (h0 : gamma t0 ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (hbox : ∀t∈Icc t0 t1,gamma t ∈ fixedNativeBox z (actualFlatMetricRadius S hS hAb p z hz))
    (htail : ∀t∈Icc t0 t1,1 < actualAttachedTime d (physicalCurve S p gamma hoff t).val) :
    EqOn (nativePhysicalTransport S p side anchor gamma hoff hend t0 A)
      (actualCurveTransport S hS hAb p z hz gamma t0 h0
        (nativePhysicalTransport S p side anchor gamma hoff hend t0 A t0)) (Icc t0 t1) := by
  apply eqOn_Icc_of_skew_ODE
    (fun t=>actualReferenceCoverCoefficients S hS p (gamma t) (deriv gamma t))
  · intro t ht
    exact nativePhysicalTransport_hasDerivAt S hS hAb p side anchor gamma hoff hend hg t0 A t (htail t ht)
  · intro t ht
    exact actualCurveTransport_hasDerivAt S hS hAb p z hz gamma t0 h0 _ t _
      (hg.contDiffAt.differentiableAt (by simp)).hasDerivAt (hbox t ht)
  · intro t ht a b
    exact actualReferenceCoverCoefficients_skew S hS p (gamma t) (hoff t).1 (deriv gamma t) a b
  · exact (actualCurveTransport_initial S hS hAb p z hz gamma t0 h0 _).symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21NativeTransportComparison
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21NativeTransportComparison.originalTransport_eq_actualCurveTransport
