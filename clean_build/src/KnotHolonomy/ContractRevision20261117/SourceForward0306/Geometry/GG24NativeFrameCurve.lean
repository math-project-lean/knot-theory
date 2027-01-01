import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24PhysicalFrameParallel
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

def actualNativeCurveLift (s : ℝ) : ActualPulledEndCover x d S :=
  ⟨(L s,⟨physicalCurve S p gamma hoff s,hend s⟩),hproj s⟩

def actualNativeFrameCurve (v : GG26CanonicalFibre.V S hS hAb anchor) (s : ℝ) : AdjointModel :=
  (S.atlas.charts p).fiberIsometry ⟨gamma s,hoff s⟩
    (actualCanonicalPhysicalFrame x d S hS hAb anchor
      (actualNativeCurveLift x d S p gamma hoff hend L hproj s) v)

theorem actualNativeCurveLift_continuous (hL : Continuous L) (hg : ContDiff ℝ ∞ gamma) :
    Continuous (actualNativeCurveLift x d S p gamma hoff hend L hproj) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have hq := (actualPhysicalCurve_smooth S p gamma hoff hg).continuous
  exact (hL.prodMk (hq.subtype_mk hend)).subtype_mk hproj

theorem actualNativeFrameCurve_coefficient (v : GG26CanonicalFibre.V S hS hAb anchor) (s : ℝ) :
    actualNativeFrameCurve x d S hS hAb anchor p gamma hoff hend L hproj v s=
      unitaryConjugate (endToCoverFrame S p true ⟨gamma s,hoff s⟩ (hend s))
        (actualChosenCoverModelFrame x d S hAb (L s)
          (actualCanonicalInitialCoefficient x d S hS hAb anchor v)) := by
  unfold actualNativeFrameCurve
  rw [end_cover_coefficient S p true ⟨gamma s,hoff s⟩ (hend s)]
  exact congrArg (unitaryConjugate (endToCoverFrame S p true ⟨gamma s,hoff s⟩ (hend s)))
    (actualCanonicalPhysicalFrame_coefficient x d S hS hAb anchor
      (actualNativeCurveLift x d S p gamma hoff hend L hproj s) v)

include hPositive D20 in
theorem actualNativeFrameCurve_originalParallel (hL : Continuous L) (hg : ContDiff ℝ ∞ gamma)
    (v : GG26CanonicalFibre.V S hS hAb anchor) (t : ℝ)
    (ht : 1 < actualAttachedTime d.disk (physicalCurve S p gamma hoff t).val) :
    OriginalMetricParallelAt S p gamma hoff
      (actualNativeFrameCurve x d S hS hAb anchor p gamma hoff hend L hproj v) t := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro T hT
  have h := actualCanonicalPhysicalFrame_metric_parallel x d S hS hAb hPositive anchor D20
    (actualNativeCurveLift x d S p gamma hoff hend L hproj)
    (actualNativeCurveLift_continuous x d S p gamma hoff hend L hproj hL hg) v T hT t ht
    (actualPhysicalCurve_smooth S p gamma hoff hg)
  have hv : (NormedSpace.fromTangentSpace (𝕜:=ℝ) t).symm 1=(1:ℝ) := rfl
  simpa only [hv,physicalFibreCurve,actualNativeFrameCurve,actualNativeCurveLift,
    LinearIsometryEquiv.symm_apply_apply] using h
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG24.actualNativeFrameCurve_originalParallel
