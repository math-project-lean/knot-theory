import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24LocalPhysicalParallel
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint EndpointIndexContracts
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open GG20 GG22 GG17PhysicalConnection GG21PhysicalODEReadback GG21NativeTransportRegularity
open GG21NativeTransportCoefficient GG21EndCoverFrameChange GG21AdjointConjugation
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (hPositive : PositiveNormalConvention S)
  (anchor : Circle) (D20 : GG20Data x d S anchor)
  (p : Completion.Surface d.disk) (gamma : ℝ→Model 4)
  (hoff : ∀s,gamma s ∈ OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart)
  (hend : ∀s,(physicalCurve S p gamma hoff s).val ∈ actualEndOpen S.completion true)
  (L : ℝ→ActualBoundaryCover x d n)
  (hproj : ∀s,actualBoundaryCoverProjection x d n (L s)=
    actualPhysicalEndProjection S.completion true ⟨physicalCurve S p gamma hoff s,hend s⟩)

open GG13 GG13CoverLift GG13CoverNative
include hPositive D20

theorem actualNativeFrameCurve_local_hasDerivAt
    (v : GG26CanonicalFibre.V S hS hAb anchor) (t : ℝ)
    (hL : ContinuousAt L t) (hg : ContDiffAt ℝ ∞ gamma t)
    (ht : 1 < actualAttachedTime d.disk (physicalCurve S p gamma hoff t).val) :
    HasDerivAt (actualNativeFrameCurve x d S hS hAb anchor p gamma hoff hend L hproj v)
      (-(actualReferenceCoverCoefficients S hS p (gamma t) (deriv gamma t)
        (actualNativeFrameCurve x d S hS hAb anchor p gamma hoff hend L hproj v t))) t := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have hq : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 4) ∞ (physicalCurve S p gamma hoff) t := by
    let q0 := physicalCurve S p gamma hoff t
    have he : physicalCurve S p gamma hoff = coverBaseExtension S p q0 ∘ gamma := by
      funext s
      exact (coverBaseExtension_apply S p q0 ⟨gamma s,hoff s⟩).symm
    rw [he]
    exact (coverBaseExtension_smoothAt S p q0 ⟨gamma t,hoff t⟩).comp t hg.contMDiffAt
  have he : ContinuousAt (actualNativeCurveLift x d S p gamma hoff hend L hproj) t :=
    tendsto_subtype_rng.mpr (hL.prodMk (tendsto_subtype_rng.mpr hq.continuousAt))
  have hp : OriginalMetricParallelAt S p gamma hoff
      (actualNativeFrameCurve x d S hS hAb anchor p gamma hoff hend L hproj v) t := by
    intro T hT
    have h := actualCanonicalPhysicalFrame_local_metric_parallel x d S hS hAb hPositive anchor D20
      (actualNativeCurveLift x d S p gamma hoff hend L hproj) v T hT t he ht hq
    have hv : (NormedSpace.fromTangentSpace (𝕜:=ℝ) t).symm 1=(1:ℝ) := rfl
    simpa only [hv,physicalFibreCurve,actualNativeFrameCurve,actualNativeCurveLift,
      LinearIsometryEquiv.symm_apply_apply] using h
  have hsm := actualNativeFrameParameter_local_smoothAt x d S hS hAb hPositive anchor D20
    p gamma hoff hend L hproj v t hL hg
  have hd : HasDerivAt (actualNativeFrameCurve x d S hS hAb anchor p gamma hoff hend L hproj v)
      (deriv (actualNativeFrameCurve x d S hS hAb anchor p gamma hoff hend L hproj v) t) t :=
    (hsm.differentiableAt (by simp)).hasDerivAt
  have hgamma : HasDerivAt gamma (deriv gamma t) t := (hg.differentiableAt (by simp)).hasDerivAt
  have hv := nativeODE_of_originalMetricParallel S hS p gamma hoff
    (actualNativeFrameCurve x d S hS hAb anchor p gamma hoff hend L hproj v) t _ _ hgamma hd hp
  rw [hv] at hd
  exact hd
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualNativeFrameCurve_local_hasDerivAt
