import KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
import GG02Exact013OverlapCompetitors
import OriginalOverlapCostsIntrinsic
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

theorem exact013IncomingRetainedDistanceEqualsFilledOrbit (hS : S.GeometryConditions) (hn : 0<n) (k : Circle) :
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
      (∀ (V0:Set incomingCapBall) (_ov:IsOpen V0) (a b:incomingComplementOpen)
        (_ha:incomingNativeBallMap n a.val∈V0) (_hb:incomingNativeBallMap n b.val∈V0),
        let iC:=incomingComplementInclusion x d S.completion
        let iR:=retainedOriginalComplementInclusion x d S.completion gamma
        let dn:=actualIncomingNativeCapProjection n
        let Q:=iC '' (Subtype.val ⁻¹' V0)
        Q⊆range iR →
        let m:=finiteDeckDistance n (incomingMetricDeck n 1) (ambientIntrinsic (𝓡 4) (incomingGlobalTensor x d S hn) (incomingNativeBallMap n ⁻¹' V0)) a.val b.val
        let p:=iC (dn a)
        let q:=iC (dn b)
        overlapLengthInf ((overlapPieceCosts iR (actualRetainedMetricTensor x d n S gamma) Q) p q)=m ∧
        ambientIntrinsic (𝓡 4) gX.tensor Q p q=m) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  obtain ⟨g,sigma,nu,W,V,gamma,gX,mu,phys,hg,hwidth,hb,res,meas,fin,_,ih⟩ :=
    exact013OverlapCompetitors x d n S hS hn k
  refine ⟨g,sigma,nu,W,V,gamma,gX,mu,phys,hg,hwidth,hb,res,meas,fin,?_⟩
  intro V0 ov a b ha hb iC iR dn Q sub m p q
  have pQ:p∈Q := ⟨dn a,ha,rfl⟩
  obtain ⟨rA,_⟩:=sub pQ
  have both:Q⊆range iC ∩ range iR := fun y hy=>⟨by obtain ⟨t,_,eq⟩:=hy;exact ⟨t,eq⟩,sub hy⟩
  obtain ⟨cx,rx,_⟩:=ih (dn a) rA Q both
  have eqMap:=incomingPieceDiffeomorph_apply x d S.completion (dn a)
  let eC:=incomingPieceDiffeomorph x d S.completion (dn a)
  have inj:Injective iC := by
    intro s t h
    apply eC.toPartialEquiv.injOn
      (incomingPieceDiffeomorph_mem_source x d S.completion _ s)
      (incomingPieceDiffeomorph_mem_source x d S.completion _ t)
    rw [eqMap s,eqMap t]
    exact h
  have rep:iC ⁻¹' Q=(Subtype.val ⁻¹' V0 : Set incomingComplementOpen) :=
    preimage_image_eq _ inj
  have C:=originalOverlap_intrinsic iC inj (incomingDownstairsTensor x d S hn) Q (dn a) (dn b)
  rw [rep] at C
  have F:=actualIncoming_downstairsDistance_eq_filledOrbit x d S hS hn V0 ov a b ha hb
  have cf : overlapLengthInf ((overlapPieceCosts iC (incomingDownstairsTensor x d S hn) Q) p q)=m := C.trans F
  have xf : overlapLengthInf ((overlapPieceCosts id gX.tensor Q) p q)=m := by rw [←cx];exact cf
  refine ⟨?_,?_⟩
  · rw [rx];exact xf
  · have X:=originalOverlap_intrinsic id Function.injective_id gX.tensor Q p q
    exact X.symm.trans xf
#print axioms exact013IncomingRetainedDistanceEqualsFilledOrbit
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
