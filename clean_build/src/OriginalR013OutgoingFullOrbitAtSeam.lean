import OriginalOutgoingOrdinaryCover
import OriginalR013BothLocalPairwiseIsometry
import FiniteGeometricOrbitLocality
import OriginalIncomingMetricExtension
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

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology
theorem exact013OutgoingUnrestrictedSeamEqualsFullCapOrbit (hS : S.GeometryConditions) (hn : 0<n) (k : Circle) :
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
      ∀ (beta:ℝ) (a0:originalOutgoingOrdinaryUpstairsOpen x d n),
        let V0:=historicalOutgoingParameterWindow x d beta gamma
        let dn:=originalOutgoingOrdinaryProjection x d n
        let iC:=outgoingComplementInclusion x d S.completion
        (dn a0).val∈V0 →
        ∃ B:Set (originalOutgoingOrdinaryUpstairsOpen x d n), IsOpen B ∧ a0∈B ∧
          ∀ a∈B,∀ b∈B,ambientIntrinsic (𝓡 4) gX.tensor univ (iC (dn a)) (iC (dn b))=
            finiteDeckDistance n (capFilledPositiveDeck x d n) (ambientIntrinsic (𝓡∂ 4) g univ) a.val b.val := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  obtain ⟨g,sigma,nu,W,V,gamma,gX,mu,phys,hg,hwidth,hb,res,meas,fin,_,oh⟩ :=
    exact013BothSidesLocalPairwiseOrbitIsometry x d n S hS hn k
  refine ⟨g,sigma,nu,W,V,gamma,gX,mu,phys,hg,hwidth,hb,res,meas,fin,?_⟩
  intro beta a0 V0 dn iC h0
  let T:Set (outgoingComplementOpen x d):=Subtype.val ⁻¹' V0
  let incl:=actualOutgoingClosedBallPoint x d
  let proj:=capBranchedProjection x d n
  let R:=proj ⁻¹' (incl '' T)
  have ei:IsOpenEmbedding incl := (outgoingAttachmentClosedPoint_isOpenEmbedding x d).comp
    (outgoingComplementOpen x d).isOpen.isOpenEmbedding_subtypeVal
  have oR:IsOpen R:=(ei.isOpenMap _ ((historicalOutgoingParameterWindow_open x d beta gamma).preimage continuous_subtype_val)).preimage
    (capBranchedProjection_continuous x d n)
  letI : CompactSpace (CapFilledCarrier x d n):=capFilled_compactSpace x d n hn
  letI : T2Space (CapFilledCarrier x d n):=capFilled_t2Space x d n
  obtain ⟨K,ok,pk,subK,orbit⟩:=physicalFiniteOrbit_localEqualsUnrestricted (𝓡∂ 4) g phys.2.1 phys.2.2.1.continuous
    n hn (capFilledPositiveDeck x d n) a0.val R oR ⟨dn a0,h0,rfl⟩
  obtain ⟨L,ol,pl,_,win⟩:=oh beta (iC (dn a0)) ⟨dn a0,h0,rfl⟩
  have cont:Continuous (iC ∘ dn):=(outgoingComplementInclusion_isOpenEmbedding x d S.completion).continuous.comp
    (originalOutgoingOrdinaryProjection_smooth x d n hn).continuous
  let B:Set (originalOutgoingOrdinaryUpstairsOpen x d n):=Subtype.val ⁻¹' K ∩ (iC ∘ dn) ⁻¹' L
  refine ⟨B,(ok.preimage continuous_subtype_val).inter (ol.preimage cont),⟨pk,pl⟩,?_⟩
  intro a ha b hb'
  obtain ⟨_,_,agree⟩:=win (dn a) (dn b) a.val b.val rfl rfl ha.2 hb'.2
  exact agree.trans (orbit a.val ha.1 b.val hb'.1)
#print axioms exact013OutgoingUnrestrictedSeamEqualsFullCapOrbit
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
