import KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
import GG02Exact013OverlapCompetitors
import OriginalOrdinaryClosedBallCostIff
import OriginalAttachedMetricLocalCutoff
import OutgoingPuncturedFiniteDistance
import ExactR013OutgoingCoverLength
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


open SourceActualCapProjectionMetric001 SourceActualCapEvenlyCovered
theorem exact013LocalUnrestrictedAttachmentAgreesOutgoingCover (hS : S.GeometryConditions) (hn : 0<n) (k : Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∃ (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
      (sigma : Measure (CapFilledCarrier x d n)) (nu : Measure ClosedBall4)
      (W : TopologicalSpace.Opens (CapFilledCarrier x d n)) (V : TopologicalSpace.Opens ClosedBall4)
      (gamma : ℝ) (gX : SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion))
      (mu : Measure (ActualTwoCapAttachment x d S.completion)),
      ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V ∧
      0<gamma ∧ gamma<capAttachmentWidth x d ∧ gamma ≤ incomingMetricUniformWidth x d ∧
      ActualSameCapMetricRestrictions x d n S hn g gamma gX ∧
      mu = actualDirectPhysicalMeasure x d S gamma nu (incomingActualPhysicalMeasure x d S hn) ∧
      IsFiniteMeasure mu ∧
      (∀ (T:Set (outgoingComplementOpen x d)) (_ot:IsOpen T),
        let iC:=outgoingComplementInclusion x d S.completion
        let iR:=retainedOriginalComplementInclusion x d S.completion gamma
        let incl:=actualOutgoingClosedBallPoint x d
        let proj:=capBranchedProjection x d n
        let Q:=iC '' T
        Q⊆range iR → ∀ p0∈Q, ∃ L:Set (ActualTwoCapComplement x d S.completion),
        IsOpen L ∧ p0∈L ∧ L⊆Q ∧ ∃ eps:ℝ,0<eps ∧
        ∀ (u v:outgoingComplementOpen x d) (a b:CapFilledCarrier x d n),
          proj a=incl u → proj b=incl v → iC u∈L →
          let m:=finiteDeckDistance n (capFilledPositiveDeck x d n) (ambientIntrinsic (𝓡∂ 4) g (proj ⁻¹' (incl '' T))) a b
          let h:=ambientIntrinsic (𝓡 4) gX.tensor univ (iC u) (iC v)
          overlapLengthInf ((overlapPieceCosts iR (actualRetainedMetricTensor x d n S gamma) Q) (iC u) (iC v))=m ∧
          ambientIntrinsic (𝓡 4) gX.tensor Q (iC u) (iC v)=m ∧
          min h (ENNReal.ofReal eps)=min m (ENNReal.ofReal eps) ∧ (m<ENNReal.ofReal eps → h=m)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  obtain ⟨g,sigma,nu,W,V,gamma,gX,mu,phys,hg,hwidth,hb,res,meas,fin,oh,_⟩ :=
    exact013OverlapCompetitors x d n S hS hn k
  refine ⟨g,sigma,nu,W,V,gamma,gX,mu,phys,hg,hwidth,hb,res,meas,fin,?_⟩
  intro T ot iC iR incl proj Q sub p0 hp
  have emb:=outgoingComplementInclusion_isOpenEmbedding x d S.completion
  have oq:IsOpen Q:=emb.isOpenMap _ ot
  obtain ⟨L,ol,pl,sL,eps,he,cut⟩ := actualAttachedMetric_localCutoff x d n S gX Q oq p0 hp
  refine ⟨L,ol,pl,sL,eps,he,?_⟩
  intro u v a b ha hb' ina m h
  obtain ⟨rA,_⟩:=sub hp
  have both:Q⊆range iC ∩ range iR := fun y hy=>⟨by obtain ⟨z,_,e⟩:=hy;exact ⟨z,e⟩,sub hy⟩
  obtain ⟨cx,rx,_⟩:=oh u rA Q both
  have C:=originalOverlap_intrinsic iC emb.injective (actualOutgoingMetricTensor x d n hn g) Q u v
  have rep:iC ⁻¹' Q=T:=preimage_image_eq _ emb.injective
  rw [rep] at C
  have inclReg:incl '' T⊆capPuncturedBallOpen x d := by
    rintro _ ⟨q,_,rfl⟩
    exact q.property
  have F:=Outgoing717.original_outgoing_punctured_finite_distance x d n hn g
    (exactR013OutgoingDeck_readback x d n S hn k g sigma nu W V phys)
    (incl '' T) inclReg a b phys.2.2.1
  change ambientIntrinsic (𝓡∂ 4) (capDownstairsMetric x d n hn g) (incl '' T) (proj a) (proj b)=m at F
  rw [ha,hb'] at F
  have cf:overlapLengthInf ((overlapPieceCosts iC (actualOutgoingMetricTensor x d n hn g) Q) (iC u) (iC v))=m :=
    C.trans ((originalOrdinaryBall_intrinsic x d n hn g T u v).trans F)
  have xf:overlapLengthInf ((overlapPieceCosts id gX.tensor Q) (iC u) (iC v))=m := by rw [←cx];exact cf
  have X:=originalOverlap_intrinsic id Function.injective_id gX.tensor Q (iC u) (iC v)
  have localCost:ambientIntrinsic (𝓡 4) gX.tensor Q (iC u) (iC v)=m := X.symm.trans xf
  obtain ⟨trunc,short⟩:=cut (iC u) ina (iC v)
  rw [localCost] at trunc short
  refine ⟨?_,localCost,trunc,short⟩
  rw [rx];exact xf
#print axioms exact013LocalUnrestrictedAttachmentAgreesOutgoingCover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
