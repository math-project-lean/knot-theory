import KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
import GG02Exact013OverlapCompetitors
import OriginalAttachedMetricLocalCutoff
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

theorem exact013LocalUnrestrictedAttachmentAgreesFilledIncoming (hS : S.GeometryConditions) (hn : 0<n) (k : Circle) :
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
      (∀ (V0:Set incomingCapBall) (_ov:IsOpen V0),
        let iC:=incomingComplementInclusion x d S.completion
        let iR:=retainedOriginalComplementInclusion x d S.completion gamma
        let dn:=actualIncomingNativeCapProjection n
        let Q:=iC '' (Subtype.val ⁻¹' V0)
        Q⊆range iR → ∀ p0∈Q, ∃ L:Set (ActualTwoCapComplement x d S.completion),
        IsOpen L ∧ p0∈L ∧ L⊆Q ∧ ∃ eps:ℝ,0<eps ∧
        ∀ (a b:incomingComplementOpen), incomingNativeBallMap n a.val∈V0 → incomingNativeBallMap n b.val∈V0 →
          iC (dn a)∈L →
          let m:=finiteDeckDistance n (incomingMetricDeck n 1) (ambientIntrinsic (𝓡 4) (incomingGlobalTensor x d S hn) (incomingNativeBallMap n ⁻¹' V0)) a.val b.val
          let h:=ambientIntrinsic (𝓡 4) gX.tensor univ (iC (dn a)) (iC (dn b))
          overlapLengthInf ((overlapPieceCosts iR (actualRetainedMetricTensor x d n S gamma) Q) (iC (dn a)) (iC (dn b)))=m ∧
          min h (ENNReal.ofReal eps)=min m (ENNReal.ofReal eps) ∧ (m<ENNReal.ofReal eps → h=m)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  obtain ⟨g,sigma,nu,W,V,gamma,gX,mu,phys,hg,hwidth,hb,res,meas,fin,ih⟩ :=
    exact013IncomingRetainedDistanceEqualsFilledOrbit x d n S hS hn k
  refine ⟨g,sigma,nu,W,V,gamma,gX,mu,phys,hg,hwidth,hb,res,meas,fin,?_⟩
  intro V0 ov iC iR dn Q sub p0 hp
  have oQ:IsOpen Q :=
    (incomingComplementInclusion_isOpenEmbedding x d S.completion).isOpenMap _ (ov.preimage continuous_subtype_val)
  obtain ⟨L,ol,pl,sL,eps,he,cut⟩ := actualAttachedMetric_localCutoff x d n S gX Q oQ p0 hp
  refine ⟨L,ol,pl,sL,eps,he,?_⟩
  intro a b ha hb ina m h
  obtain ⟨ret,localCost⟩:=ih V0 ov a b ha hb sub
  obtain ⟨trunc,short⟩:=cut (iC (dn a)) ina (iC (dn b))
  change ambientIntrinsic (𝓡 4) gX.tensor Q (iC (dn a)) (iC (dn b))=m at localCost
  rw [localCost] at trunc short
  exact ⟨ret,trunc,short⟩
#print axioms exact013LocalUnrestrictedAttachmentAgreesFilledIncoming
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
