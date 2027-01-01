import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13MatrixAction
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndReferenceAction
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261020
open NativeEndFrameRegularity NativeEndReferenceCalculus NativeEndParameterGeometry
open NativeCurvatureUniqueness PositiveWeightSupply
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndReference
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13MatrixAction
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- Exact original fundamental law in its original end frame; every smooth
section is allowed, not only constant-germ tests. -/
theorem original_end_reference_action
    (hS : S.GeometryConditions) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (s : OriginalSection S.bundle) (hs : SmoothOriginalSection S.bundle s)
    (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ actualEndOpen S.completion side)
    (ht : 1<actualAttachedTime d q.val) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := originalSmoothBundle S.bundle
    ∀ X : TangentSpace (𝓡 4) q,
      ASDReference.endCoefficient S.bundle side q (S.reference.val.val s q X)=
        mvfderiv (𝓡 4) (fun x => ASDReference.endCoefficient S.bundle side x (s x)) q X +
        matrixActionReal (actualEndBoundaryLie S side anchor q X).val
          (ASDReference.endCoefficient S.bundle side q (s q)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := originalSmoothBundle S.bundle
  intro X
  have h := originalEndReference_physical S.bundle S.boundary S.reference hS.ends
    side anchor s hs q hq ht X
  simpa only [matrixActionReal_apply, actualEndBoundaryLie,
    KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13.actualBoundaryLieCoefficient] using h

/-- The same original law holds as a neighborhood identity on the strict
physical end. It can therefore be differentiated a second time legitimately. -/
theorem original_end_reference_action_germ
    (hS : S.GeometryConditions) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (s : OriginalSection S.bundle) (hs : SmoothOriginalSection S.bundle s)
    (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ actualEndOpen S.completion side)
    (ht : 1<actualAttachedTime d q.val)
    (X : ASDConfiguration.VectorField (G := S.completion)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := originalSmoothBundle S.bundle
    (fun x => ASDReference.endCoefficient S.bundle side x (S.reference.val.val s x (X x))) =ᶠ[𝓝 q]
      (fun x => mvfderiv (𝓡 4)
        (fun y => ASDReference.endCoefficient S.bundle side y (s y)) x (X x) +
        matrixActionReal (actualEndBoundaryLie S side anchor x (X x)).val
          (ASDReference.endCoefficient S.bundle side x (s x))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := originalSmoothBundle S.bundle
  have hq' : q ∈ physicalEndOpen S.completion side := hq
  have hopen := (physicalEndOpen S.completion side).isOpen.mem_nhds hq'
  have hc : ContinuousAt (fun x : ASDGeometry.Complement S.completion =>
      actualAttachedTime d x.val) q :=
    (actualAttachedTime_continuous d).continuousAt.comp continuous_subtype_val.continuousAt
  filter_upwards [hopen,hc.eventually (Ioi_mem_nhds ht)] with x hx hxt
  exact original_end_reference_action S hS side anchor s hs x hx hxt (X x)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndReferenceAction
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndReferenceAction.original_end_reference_action
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13EndReferenceAction.original_end_reference_action_germ
