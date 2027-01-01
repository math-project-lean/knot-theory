import Original786ActualOpenImages
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open ASDGeometry ASDAdjoint
open GG13 GG17 GG13CoverNative
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
open SourceActualSeifertCap
open GG01 GG25Canonical ASDNormalConventions
open SourceCapBranchedTopology SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceActualCapContractibleCharts
set_option maxHeartbeats 500000
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

theorem original792_capOrdinaryBall_openEmbedding : IsOpenEmbedding (capOrdinaryBall x d) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap (capOrdinaryBall_cont x d) _ (original786_capOrdinaryBall_isOpenMap x d)
  intro v w h
  have hv := congrArg (fun z : ClosedBall4=>z.val) h
  exact (capAttachmentCapPoint_isOpenEmbedding x d).injective (Subtype.ext hv)

theorem outgoing792_fullSeam_capComponent_openEmbedding :
    IsOpenEmbedding (fun z : ActualOutgoingFilledSeam x d n=>z.val.2) := by
  let f := fun z : ActualOutgoingFilledSeam x d n=>z.val.2
  have cf : Continuous f := continuous_snd.comp continuous_subtype_val
  let e : ActualOutgoingFilledSeam x d n ≃ range f := Equiv.ofInjective f (outgoing779_original_cap_component_injective x d n)
  have ec (v : range f) : (e.symm v).val.2=v.val := congrArg Subtype.val (e.apply_symm_apply v)
  have cp : Continuous (fun v : range f=>(e.symm v).val.1) := by
    apply (original792_capOrdinaryBall_openEmbedding x d).isEmbedding.isInducing.continuous_iff.mpr
    have eq : (capOrdinaryBall x d ∘ (fun v : range f=>(e.symm v).val.1))=
        (capBranchedProjection x d n ∘ Subtype.val) := by
      funext v
      exact (Subtype.ext (e.symm v).property).symm.trans (congrArg (capBranchedProjection x d n) (ec v))
    rw [eq]
    exact (capBranchedProjection_continuous x d n).comp continuous_subtype_val
  have cc : Continuous (fun v : range f=>(e.symm v).val.2) := continuous_subtype_val.congr (fun v=>(ec v).symm)
  have ci : Continuous e.symm := (cp.prodMk cc).subtype_mk _
  let H : ActualOutgoingFilledSeam x d n ≃ₜ range f :=
    { e with continuous_toFun := cf.subtype_mk _
             continuous_invFun := ci }
  have eq : range f = capBranchedProjection x d n ⁻¹' range (capOrdinaryBall x d) := by
    ext z
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨v.val.1,(Subtype.ext v.property).symm⟩
    · rintro ⟨v,hv⟩
      exact ⟨⟨(v,z),congrArg Subtype.val hv.symm⟩,rfl⟩
  have op : IsOpen (range f) := by
    rw [eq]
    exact (original792_capOrdinaryBall_openEmbedding x d).isOpen_range.preimage (capBranchedProjection_continuous x d n)
  exact op.isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding
#print axioms outgoing792_fullSeam_capComponent_openEmbedding
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
