import OriginalOutgoingFullRelativeOrbit
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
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
open SourceActualTwoCapActualPhysicalMeasure006

open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingNativeDeckIsotropy001
open SourceActualIncomingNativeCapDescent001 SourceActualTwoCapPieceDiffeomorph001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance : BorelSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (BorelSpace ↥(actualTwoCapComplementOpen x d S.completion))
open SourceActualTwoCapDivisor001

open SourceActualSeifertCap SourceCapPuncturedProjection
def OutgoingGlobalCapMetricAt (hn:0<n) (g:∀ _z:CapFilledCarrier x d n,E4→L[ℝ] E4→L[ℝ] ℝ):
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion) → (capAttachmentBall x d) → Prop:=
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  fun gX y=>∃B:Set (capAttachmentBall x d),IsOpen B ∧ y∈B ∧ ∀u v:outgoingComplementOpen x d,u.val∈B → v.val∈B →
    ambientIntrinsic (𝓡 4) gX.tensor univ (outgoingComplementInclusion x d S.completion u) (outgoingComplementInclusion x d S.completion v)=
      ambientIntrinsic (𝓡∂ 4) (capDownstairsMetric x d n hn g) (capPuncturedBallOpen x d)
        (actualOutgoingClosedBallPoint x d u) (actualOutgoingClosedBallPoint x d v)

theorem originalOutgoingTrueGlobalCapMetricAt (hn:0<n) (k:Circle)
    (g:∀ _z:CapFilledCarrier x d n,E4→L[ℝ] E4→L[ℝ] ℝ) (sigma:Measure (CapFilledCarrier x d n))
    (nu:Measure ClosedBall4) (W:TopologicalSpace.Opens (CapFilledCarrier x d n)) (V:TopologicalSpace.Opens ClosedBall4)
    (phys:ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V) (y:capAttachmentBall x d):
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  ∀ gX:SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion),OutgoingFilledPairwiseCapMetric x d n S hn g gX y →
    OutgoingGlobalCapMetricAt x d n S hn g gX y:=by
  letI:=S.completion.ambientCharts
  letI:=S.completion.ambientManifold
  letI:=capFilledChartedSpace x d n hn
  letI:=capFilledIsManifold x d n hn
  intro gX hyp
  let proj:=capBranchedProjection x d n
  let J:=outgoingAttachmentClosedPoint x d
  obtain ⟨a0,h0⟩:=SourceCapProjectionMatchingNeighborhood.capBranchedProjection_surjective x d n (J y)
  let U:Set (capAttachmentBall x d):=univ
  have ou:IsOpen U:=isOpen_univ
  let E:=proj ⁻¹' (J '' U)
  have op:IsOpen E:=((outgoingAttachmentClosedPoint_isOpenEmbedding x d).isOpenMap _ ou).preimage (capBranchedProjection_continuous x d n)
  have mem:a0∈E:=⟨y,mem_univ _,h0.symm⟩
  letI : CompactSpace (CapFilledCarrier x d n):=capFilled_compactSpace x d n hn
  letI : T2Space (CapFilledCarrier x d n):=capFilled_t2Space x d n
  obtain ⟨K,ok,ak,_,loc⟩:=physicalFiniteOrbit_localEqualsUnrestricted (𝓡∂ 4) g phys.2.1 phys.2.2.1.continuous
     n hn (capFilledPositiveDeck x d n) a0 E op mem
  obtain ⟨C,oc,yc,_,eq⟩:=hyp U ou (mem_univ y)
  refine ⟨C ∩ J ⁻¹' (proj '' K),oc.inter (((originalOutgoingProjection_openMap x d n hn) _ ok).preimage
    (outgoingAttachmentClosedPoint_isOpenEmbedding x d).continuous),⟨yc,a0,ak,h0⟩,?_⟩
  intro u v hu hv
  obtain ⟨a,ak',e⟩:=hu.2
  obtain ⟨b,bk',f⟩:=hv.2
  have ea:capBranchedProjection x d n a=actualOutgoingClosedBallPoint x d u:=e
  have eb:capBranchedProjection x d n b=actualOutgoingClosedBallPoint x d v:=f
  have aoff:a∉range (capBranchInclusion x d n):=by apply mt (capBranchedProjection_divisor_iff x d n a).mpr;rw [ea];exact u.property
  have boff:b∉range (capBranchInclusion x d n):=by apply mt (capBranchedProjection_divisor_iff x d n b).mpr;rw [eb];exact v.property
  have rel:=originalOutgoingOrdinary_eq_filledRelativeOrbit x d n S hn k g sigma nu W V phys U ou u v a b ea eb
  have absEq:=Outgoing717.original_outgoing_global_filled_finite_distance x d n hn g phys.2.1
    (exactR013OutgoingDeck_readback x d n S hn k g sigma nu W V phys) univ isOpen_univ a b aoff boff phys.2.2.1
  simp only [univ_inter,preimage_univ,ea,eb] at absEq
  exact (eq u v hu.1 hv.1).trans (rel.trans ((loc a ak' b bk').trans absEq.symm))
#print axioms originalOutgoingTrueGlobalCapMetricAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
