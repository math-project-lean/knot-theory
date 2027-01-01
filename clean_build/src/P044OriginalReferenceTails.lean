import ReferenceFields
import P044RetainedGeometry

/-!
Literal original represented reference curvature, for every original
solution.  The original choice `Knot036.ReferenceFields.referenceCurvature`
is reused.  Its existence comes from the original core-graph closure; no
new curvature or tail-vanishing assumption is introduced.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044Reference
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020
open NativeOriginalSolutionCurvature NativeReferenceFlatEnds PositiveWeightSupply
open Geometry.GG13 Geometry.GG13StrictEndLocation Geometry.GG32Original
open P037SameWitness

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)

include hS hAb in
/-- The literal late-a reference, on either actual strict product tail. -/
theorem represented_reference_strict_tail_zero
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F)
    (q : Complement S.completion) (ht : 1 < actualAttachedTime d q.val) :
    F q = 0 := by
  obtain ⟨side, hq⟩ := actualAttachedTime_gt_one_mem_end S.completion q.val ht
  exact originalReferenceCurvature_flatEnd S.bundle S.boundary S.reference hS.ends
    F hF side (original_boundary_flat S hAb side) q hq ht

include hS hAb in
/-- The existing canonical choice for each original solution satisfies
the same strict-tail theorem. -/
theorem original_reference_strict_tail_zero
    (a : Knot036.ReferenceFields.OriginalSolution S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint S.order)
    (q : Complement S.completion) (ht : 1 < actualAttachedTime d q.val) :
    Knot036.ReferenceFields.referenceCurvature S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order a q = 0 := by
  exact represented_reference_strict_tail_zero S hS hAb
    _ (Knot036.ReferenceFields.referenceCurvature_represents S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order a) q ht

/-- Both actual cover tangent slots read the same original late-a
reference, using existence already supplied by that original solution. -/
theorem original_reference_retained_readback
    (a : Knot036.ReferenceFields.OriginalSolution S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint S.order)
    (p : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) n (S.atlas.charts p).chart)
    (v w : Model 4) :
    retainedBilinear S hS p z.val v w =
      (S.atlas.charts p).fiberIsometry z
        (Knot036.ReferenceFields.referenceCurvature S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint S.order a
          (coverPoint n (S.atlas.charts p).chart z)
          ![coverTangent n (S.atlas.charts p).chart z v,
            coverTangent n (S.atlas.charts p).chart z w]) :=
  retained_same_physical_curvature S hS _
    (Knot036.ReferenceFields.referenceCurvature_represents S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order a) p z v w

variable (x : TargetSpectralPoint) (disk : SourceWorkingDisk x) (N : ℕ) (hn : 0 < N)
  (T : ASDSetup.Raw.{u} disk.disk N x.omega) (hT : T.GeometryConditions)
  (hTAb : EndpointIndexContracts.AbelianBoundary T) (anchor : Circle)
  (paired : Paired x disk N T hn anchor)

include hT hTAb in
/-- The omitted part of the SAME Q/B retained region contributes zero
original represented ambient curvature for each literal late solution. -/
theorem original_reference_omitted_zero
    (a : Knot036.ReferenceFields.OriginalSolution T.bundle T.adjoint T.atlas
      T.metricData.metric T.measure T.reference T.nativeAdjoint T.order)
    (q : Complement T.completion)
    (hq : q.val ∉ P044Retained.retainedAmbient x disk N hn T anchor paired) :
    Knot036.ReferenceFields.referenceCurvature T.bundle T.adjoint T.atlas T.metricData.metric T.measure
      T.reference T.nativeAdjoint T.order a q = 0 :=
  original_reference_strict_tail_zero T hT hTAb a q
    (P044Retained.omitted_original_strict_tail x disk N hn T anchor paired q.val hq)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044Reference
