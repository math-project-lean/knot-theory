import Retained981JointGateV2
import Retained809RegularXreg
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry982
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open SourceActualTwoCapShrunkCover
open GG01 GG25Canonical GG02

open GG06.Rescue809 GG02.Reentry981
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  originalNativeFilledAttachmentTopology x d S.completion
/-- Actual retained same-X lifts determine an original atlas arrow, including at the axis. -/
theorem retained982_actual_sameX_overlap (p q : Completion.Surface d.disk)
    (z : retained949Domain x d n S p) (w : retained949Domain x d n S q)
    (same : retained949Map x d n S p z = retained949Map x d n S q w) :
    ∃ F : OrbifoldTransition S.bundle (S.atlas.charts p) (S.atlas.charts q),
      z.val ∈ F.change.source ∧ F.change z.val = w.val ∧
      (∀v∈F.change.source,
        (normalAmbientOrientationCoefficient S.completion (S.atlas.charts q).chart
          (normalUniformizingCoordinates n (F.change v)) * (fderiv ℝ F.change v).det) /
        normalAmbientOrientationCoefficient S.completion (S.atlas.charts p).chart
          (normalUniformizingCoordinates n v) = 1) ∧
      ∀ (v : retained949Domain x d n S p) (_hv : v.val ∈ F.change.source),
        ∃ ht : F.change v.val ∈ retained949Domain x d n S q,
          retained949Map x d n S q ⟨F.change v.val,ht⟩ = retained949Map x d n S p v := by
  have eq := (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).injective same
  have coarse := congrArg Subtype.val eq
  obtain ⟨F,hz,value,cal⟩ := retained950_original_overlap_calibrated S.atlas p q z.val w.val
    z.property.1 w.property.1 coarse
  refine ⟨F,hz,value,cal,?_⟩
  intro v hv
  have point := F.base_agreement v.val hv
  have ht : F.change v.val ∈ retained949Domain x d n S q :=
    by
      refine ⟨F.target_subset (F.change.map_source hv),?_⟩
      change uniformizingMap S.completion n (S.atlas.charts q).chart (F.change v.val) ∈ (capAttachmentOriginalPiece x d S.completion : Set _)
      rw [point]
      exact v.property.2
  refine ⟨ht,?_⟩
  exact congrArg (rightInclusion (actualTwoCapOverlap x d S.completion)) (Subtype.ext point)
#print axioms retained982_actual_sameX_overlap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry982
