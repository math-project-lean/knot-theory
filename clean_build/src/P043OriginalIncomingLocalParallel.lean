import P043OriginalIncomingReferenceParameter
import P043OriginalIncomingTimeParallel
import P043OriginalParallelFrame

/-! The exact incoming P012 columns solve the original normal-chart
connection equation at arbitrary end time. The fixed-reference boundary
gauge and the actual full-axis inverse lift supply every hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingLocalParallel
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingBallNative001
open SourceActualIncomingRadialProjection001 SourceActualTwoCapEndFrame
open SourceActualTwoCapEndFrameSmooth SourceActualTwoCapFrameConnection
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry NativeProductEndAdjointFrame
open PositiveWeightSupply
open Geometry.GG13 Geometry.GG13CoverNative Geometry.GG25Canonical Geometry.GG26CanonicalFibre
open KnotHolonomy.P043OriginalEndReferenceTransport
open P043OriginalIncomingReferenceParameter P026Ordinary
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (p : Completion.Surface d.disk)
  (L : ReferenceLift S (𝓡 3) (incomingNativeSphereMap n) false p)
  (U : TopologicalSpace.Opens (Model 4)) (hU : (U:Set (Model 4))⊆L.chart.target)
  (hreg : (U:Set (Model 4))⊆OffAxisSource n (S.atlas.charts p).chart)
  (tau : capAttachmentTimeOpen x d) (z0 : U)
local notation "R" => referenceOn x d n S L U hU hreg tau z0
local notation "P" => actualPointOn x d n S L U hU hreg z0
local notation "V0" => V S hS hAb anchor

theorem point_eq (z : Model 4) (hz : z∈U) :
    P z=coverPoint n (S.atlas.charts p).chart ⟨z,hreg hz⟩ :=
  Subtype.ext (actualPointOn_read x d n S L U hU hreg z0 z hz)

theorem tangent_eq (z : Model 4) (hz : z∈U) (v : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    mfderiv (𝓡 4) (𝓡 4) P z v=coverTangent n (S.atlas.charts p).chart ⟨z,hreg hz⟩ v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let aEnd : physicalEndOpen S.completion false :=
    ⟨P z,actualPointOn_mem x d n S L U hU hreg z0 z⟩
  have he : P =ᶠ[𝓝 z] Geometry.GG13CoverNative.coverBaseExtension S p aEnd.val := by
    filter_upwards [U.isOpen.mem_nhds hz] with y hy
    exact (point_eq x d n S p L U hU hreg z0 y hy).trans
      (Geometry.GG13CoverNative.coverBaseExtension_apply S p aEnd.val ⟨y,hreg hy⟩).symm
  exact (congrArg (fun M : Model 4→L[ℝ]Model 4=>M v)
    (he.mfderiv_eq (I:=𝓡 4) (I':=𝓡 4))).trans
      (Geometry.GG13CoverNative.coverBaseExtension_mfderiv_apply S p aEnd.val ⟨z,hreg hz⟩ v)

theorem gauge_parallel (aEnd : physicalEndOpen S.completion false)
    (z : Model 4) (hz : z∈U) (v : Model 4) (A : AdjointModel) :
    fderiv ℝ (fun y=>Geometry.P012IncomingFrame.frameOperator x d S hS anchor hR hAb (R y) A) z v+
      originalEndTangentCoefficient S p false aEnd ⟨z,hreg hz⟩ v
        (Geometry.P012IncomingFrame.frameOperator x d S hS anchor hR hAb (R z) A)=0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hr := referenceOn_smooth x d n S L U hU hreg tau z0 z hz
  have hP := actualPointOn_smooth x d n S L U hU hreg z0 z hz
  have hBP := endBoundary_contMDiffAt S.completion false aEnd (P z)
    (actualPointOn_mem x d n S L U hU hreg z0 z)
  have hBW := endBoundary_contMDiffAt S.completion false aEnd
    (Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting x d n S.completion (R z))
    (Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting_mem x d n S.completion (R z))
  have hg := P043OriginalIncomingTimeParallel.gauge_parallel x d S hS hAb anchor hR aEnd P R z hr
    (hP.mdifferentiableAt (by simp)) (hBP.mdifferentiableAt (by simp))
    (hBW.mdifferentiableAt (by simp))
    (boundary_germ x d n S L U hU hreg aEnd tau z0 z) v A
  have hp := point_eq x d n S p L U hU hreg z0 z hz
  have hv := tangent_eq x d n S p L U hU hreg z0 z hz v
  have hc := congrArg₂
    (fun (q : Complement S.completion) (w : Model 4) =>
      actualEndBoundaryCoefficient (G:=S.completion) S.boundary false aEnd q w
        (Geometry.P012IncomingFrame.frameOperator x d S hS anchor hR hAb (R z) A)) hp hv
  have he := congrArg
    (fun b : AdjointModel =>
      fderiv ℝ (fun y=>Geometry.P012IncomingFrame.frameOperator x d S hS anchor hR hAb (R y) A) z v+b) hc
  exact he.symm.trans hg

def column (v : V0) (z : Model 4) : AdjointModel :=
  actualEndToOriginalModelField S.bundle (S.atlas.charts p) false z
    (Geometry.P012IncomingFrame.frameOperator x d S hS anchor hR hAb (R z)
      ((initialFrame S hS hAb anchor).symm v))

theorem column_smooth (v : V0) : ContDiffOn ℝ ∞
    (column x d n S hS hAb anchor hR p L U hU hreg tau z0 v) U := by
  intro z hz
  have hH := actualEndToOriginalModelField_contDiffAt S.bundle (S.atlas.charts p) false
    ⟨z,hreg hz⟩ (original_mem x d n S L U hU hreg z0 z hz)
  have hK := (((Geometry.P012IncomingFrame.frameOperator_smooth x d S hS anchor hR hAb).clm_apply
    (contMDiff_const (c:=(initialFrame S hS hAb anchor).symm v))).contMDiffAt.comp z
      (referenceOn_smooth x d n S L U hU hreg tau z0 z hz)).contDiffAt
  exact (hH.clm_apply hK).contDiffWithinAt

theorem column_parallel (deep : ∀z∈U,1<actualAttachedTime d.disk
    (uniformizingMap S.completion n (S.atlas.charts p).chart z))
    (v : V0) (z : Model 4) (hz : z∈U) (w : Model 4) :
    fderiv ℝ (column x d n S hS hAb anchor hR p L U hU hreg tau z0 v) z w+
      actualReferenceCoverCoefficients S hS p z w
        (column x d n S hS hAb anchor hR p L U hU hreg tau z0 v z)=0 := by
  let aEnd : physicalEndOpen S.completion false :=
    ⟨coverPoint n (S.atlas.charts p).chart ⟨z,hreg hz⟩,
      original_mem x d n S L U hU hreg z0 z hz⟩
  let K := fun y=>Geometry.P012IncomingFrame.frameOperator x d S hS anchor hR hAb (R y)
    ((initialFrame S hS hAb anchor).symm v)
  have hK : ContDiffAt ℝ ∞ K z :=
    (((Geometry.P012IncomingFrame.frameOperator_smooth x d S hS anchor hR hAb).clm_apply
      (contMDiff_const (c:=(initialFrame S hS hAb anchor).symm v))).contMDiffAt.comp z
        (referenceOn_smooth x d n S L U hU hreg tau z0 z hz)).contDiffAt
  exact P043OriginalNativeGaugeParallel.end_to_normal S hS p false aEnd K z
    (hreg hz) (original_mem x d n S L U hU hreg z0 z hz) (deep z hz) hK w
    (gauge_parallel x d n S hS hAb anchor hR p L U hU hreg tau z0 aEnd z hz w
      ((initialFrame S hS hAb anchor).symm v))

def regularFrame (z : U) : V0≃ₗᵢ[ℝ]AdjointModel :=
  P026MixedIncomingOperators.regularIsometry x d S hS hAb anchor hR p ⟨z.val,hreg z.property⟩
    (original_mem x d n S L U hU hreg z0 z.val z.property)
    (incomingAttachmentComplementPoint x d (R z.val))

theorem column_read (v : V0) (z : U) :
    column x d n S hS hAb anchor hR p L U hU hreg tau z0 v z.val=
      regularFrame x d n S hS hAb anchor hR p L U hU hreg tau z0 z v :=
  (P026MixedIncomingOperators.regularIsometry_apply x d S hS hAb anchor hR p
    ⟨z.val,hreg z.property⟩ (original_mem x d n S L U hU hreg z0 z.val z.property)
    (incomingAttachmentComplementPoint x d (R z.val)) v).symm

#print axioms gauge_parallel
#print axioms column_parallel
#print axioms column_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingLocalParallel
