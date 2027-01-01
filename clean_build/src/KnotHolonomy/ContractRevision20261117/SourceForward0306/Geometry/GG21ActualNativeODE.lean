import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21NativeTransportRegularity
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21PhysicalODEReadback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualNativeODE
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open GG13 GG17PhysicalConnection GG21PhysicalODEReadback GG21NativeTransportRegularity
open GG21NativeTransportCoefficient GG21OriginalParallel
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (hAb : AbelianBoundary S)

include hS hAb in
/-- Proved original metric-dual parallelism of the constructed transport,
not a newly supplied parallel-curve premise. -/
theorem nativePhysicalTransport_originalParallel (p : Completion.Surface d) (side : Bool)
    (anchor : physicalEndOpen S.completion side) (gamma : ℝ→Model 4)
    (hoff : ∀s,gamma s ∈ OffAxisSource (G:=S.completion) nu (S.atlas.charts p).chart)
    (hend : ∀s,(physicalCurve S p gamma hoff s).val ∈ actualEndOpen S.completion side)
    (hg : ContDiff ℝ ∞ gamma) (t0 : ℝ)
    (A : Fiber S.bundle (physicalCurve S p gamma hoff t0)) (t : ℝ)
    (ht : 1 < actualAttachedTime d (physicalCurve S p gamma hoff t).val) :
    OriginalMetricParallelAt S p gamma hoff (nativePhysicalTransport S p side anchor gamma hoff hend t0 A) t := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro T hT
  have h := originalPhysicalTransport_metric_parallel S hS hAb side anchor
    (physicalCurve S p gamma hoff) hend t0 A T hT t ht (actualPhysicalCurve_smooth S p gamma hoff hg)
  have hv : (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1 = (1 : ℝ) := rfl
  simpa only [hv, physicalFibreCurve,nativePhysicalTransport,LinearIsometryEquiv.symm_apply_apply] using h

include hAb in
/-- Actual constructed end transport now satisfies the very SAME native B
ODE used by GG17, after both original physical dictionaries were proved. -/
theorem nativePhysicalTransport_hasDerivAt (p : Completion.Surface d) (side : Bool)
    (anchor : physicalEndOpen S.completion side) (gamma : ℝ→Model 4)
    (hoff : ∀s,gamma s ∈ OffAxisSource (G:=S.completion) nu (S.atlas.charts p).chart)
    (hend : ∀s,(physicalCurve S p gamma hoff s).val ∈ actualEndOpen S.completion side)
    (hg : ContDiff ℝ ∞ gamma) (t0 : ℝ)
    (A : Fiber S.bundle (physicalCurve S p gamma hoff t0)) (t : ℝ)
    (ht : 1 < actualAttachedTime d (physicalCurve S p gamma hoff t).val) :
    HasDerivAt (nativePhysicalTransport S p side anchor gamma hoff hend t0 A)
      (-(actualReferenceCoverCoefficients S hS p (gamma t) (deriv gamma t)
        (nativePhysicalTransport S p side anchor gamma hoff hend t0 A t))) t := by
  have hd := (nativePhysicalTransport_differentiableAt S p side anchor gamma hoff hend hg t0 A t).hasDerivAt
  have hgamma : HasDerivAt gamma (deriv gamma t) t := (hg.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have he := nativeODE_of_originalMetricParallel S hS p gamma hoff
    (nativePhysicalTransport S p side anchor gamma hoff hend t0 A) t _ _ hgamma hd
    (nativePhysicalTransport_originalParallel S hS hAb p side anchor gamma hoff hend hg t0 A t ht)
  rw [he] at hd
  exact hd
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualNativeODE
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualNativeODE.nativePhysicalTransport_originalParallel
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualNativeODE.nativePhysicalTransport_hasDerivAt
