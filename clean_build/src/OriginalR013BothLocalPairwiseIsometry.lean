import OriginalJointPhysicalSmallWindow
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

theorem exact013BothSidesLocalPairwiseOrbitIsometry (hS : S.GeometryConditions) (hn : 0<n) (k : Circle) :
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
      (∀ beta : ℝ,
        let V0:=historicalIncomingParameterWindow x d beta gamma
        let iC:=incomingComplementInclusion x d S.completion
        let iR:=retainedOriginalComplementInclusion x d S.completion gamma
        let dn:=actualIncomingNativeCapProjection n
        let Q:=iC '' (Subtype.val ⁻¹' V0)
        ∀ p0∈Q, ∃ L:Set (ActualTwoCapComplement x d S.completion),
        IsOpen L ∧ p0∈L ∧ L⊆Q ∧
        ∀ (a b:incomingComplementOpen), incomingNativeBallMap n a.val∈V0 → incomingNativeBallMap n b.val∈V0 →
          iC (dn a)∈L → iC (dn b)∈L →
          let m:=finiteDeckDistance n (incomingMetricDeck n 1) (ambientIntrinsic (𝓡 4) (incomingGlobalTensor x d S hn) (incomingNativeBallMap n ⁻¹' V0)) a.val b.val
          let h:=ambientIntrinsic (𝓡 4) gX.tensor univ (iC (dn a)) (iC (dn b))
          overlapLengthInf ((overlapPieceCosts iR (actualRetainedMetricTensor x d n S gamma) Q) (iC (dn a)) (iC (dn b)))=m ∧
          h=m) ∧
      (∀ beta : ℝ,
        let T:Set (outgoingComplementOpen x d):=Subtype.val ⁻¹' historicalOutgoingParameterWindow x d beta gamma
        let iC:=outgoingComplementInclusion x d S.completion
        let iR:=retainedOriginalComplementInclusion x d S.completion gamma
        let incl:=actualOutgoingClosedBallPoint x d
        let proj:=capBranchedProjection x d n
        let Q:=iC '' T
        ∀ p0∈Q, ∃ L:Set (ActualTwoCapComplement x d S.completion),
        IsOpen L ∧ p0∈L ∧ L⊆Q ∧
        ∀ (u v:outgoingComplementOpen x d) (a b:CapFilledCarrier x d n),
          proj a=incl u → proj b=incl v → iC u∈L → iC v∈L →
          let m:=finiteDeckDistance n (capFilledPositiveDeck x d n) (ambientIntrinsic (𝓡∂ 4) g (proj ⁻¹' (incl '' T))) a b
          let h:=ambientIntrinsic (𝓡 4) gX.tensor univ (iC u) (iC v)
          overlapLengthInf ((overlapPieceCosts iR (actualRetainedMetricTensor x d n S gamma) Q) (iC u) (iC v))=m ∧
          ambientIntrinsic (𝓡 4) gX.tensor Q (iC u) (iC v)=m ∧
          h=m) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  obtain ⟨g,sigma,nu,W,V,gamma,gX,mu,phys,hg,hwidth,hb,res,meas,fin,ih,oh⟩ :=
    exact013JointHistoricalCollarWindowCosts x d n S hS hn k
  refine ⟨g,sigma,nu,W,V,gamma,gX,mu,phys,hg,hwidth,hb,res,meas,fin,?_,?_⟩
  · intro beta V0 iC iR dn Q p0 hp
    obtain ⟨L,ol,pl,sL,eps,he,cut⟩:=ih beta p0 hp
    obtain ⟨B,ob,pb,sB,sm⟩:=actualGx_nearPairDiameter x d n S gX L ol p0 pl eps he
    refine ⟨B,ob,pb,sB.trans sL,?_⟩
    intro a b ha hb' ia ib m h
    obtain ⟨ret,trunc,_⟩:=cut a b ha hb' (sB ia)
    exact ⟨ret,originalCutoff_eq_whenGlobalSmall (sm _ ia _ ib) trunc⟩
  · intro beta T iC iR incl proj Q p0 hp
    obtain ⟨L,ol,pl,sL,eps,he,cut⟩:=oh beta p0 hp
    obtain ⟨B,ob,pb,sB,sm⟩:=actualGx_nearPairDiameter x d n S gX L ol p0 pl eps he
    refine ⟨B,ob,pb,sB.trans sL,?_⟩
    intro u v a b ha hb' ia ib m h
    obtain ⟨ret,loc,trunc,_⟩:=cut u v a b ha hb' (sB ia)
    exact ⟨ret,loc,originalCutoff_eq_whenGlobalSmall (sm _ ia _ ib) trunc⟩
#print axioms exact013BothSidesLocalPairwiseOrbitIsometry
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
