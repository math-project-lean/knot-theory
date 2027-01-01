import OriginalUnrestrictedSeamFilledUpper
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
theorem suppliedOutgoingSeam_smallDiameterAtFilledPoint (hn:0<n) (k:Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∀ (g : ∀ _z:CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
      (sigma:Measure (CapFilledCarrier x d n)) (nu:Measure ClosedBall4)
      (W:TopologicalSpace.Opens (CapFilledCarrier x d n)) (V:TopologicalSpace.Opens ClosedBall4)
      (gamma:ℝ) (gX:SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion)),
      ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V →
      ActualSameCapMetricRestrictions x d n S hn g gamma gX →
      ∀ (beta:ℝ) (p:CapFilledCarrier x d n),
        capBranchedProjection x d n p∈historicalOutgoingClosedWindow x d beta gamma →
        ∀ eps:ℝ,0<eps → ∃ B:Set (CapFilledCarrier x d n),IsOpen B ∧ p∈B ∧
          ∀ a b:originalOutgoingOrdinaryUpstairsOpen x d n,a.val∈B → b.val∈B →
            let dn:=originalOutgoingOrdinaryProjection x d n
            let iC:=outgoingComplementInclusion x d S.completion
            ambientIntrinsic (𝓡 4) gX.tensor univ (iC (dn a)) (iC (dn b))<ENNReal.ofReal eps := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI : CompactSpace (CapFilledCarrier x d n):=capFilled_compactSpace x d n hn
  letI : T2Space (CapFilledCarrier x d n):=capFilled_t2Space x d n
  intro g sigma nu W V gamma gX phys res beta p hp eps he
  let pi:=capBranchedProjection x d n
  let O:=historicalOutgoingClosedWindow x d beta gamma
  let T:=pi ⁻¹' O
  let D:=capFilledPositiveDeck x d n
  let F:=ambientIntrinsic (𝓡∂ 4) g univ
  have ot:IsOpen T:=(historicalOutgoingClosedWindow_open x d beta gamma).preimage (capBranchedProjection_continuous x d n)
  obtain ⟨K,ok,pk,sk,loc⟩:=physicalFiniteOrbit_localEqualsUnrestricted (𝓡∂ 4) g phys.2.1 phys.2.2.1.continuous n hn D p T ot hp
  obtain ⟨L,ol,pl,sm⟩:=boundaryPhysicalSmallDiameter (𝓡∂ 4) g phys.2.2.1.continuous p eps he
  refine ⟨K∩L,ok.inter ol,⟨pk,pl⟩,?_⟩
  intro a b ha hb dn iC
  obtain ⟨u,hu,hq⟩:=sk ha.1
  have eq : u=(dn a).val := (outgoingAttachmentClosedPoint_isOpenEmbedding x d).injective hq
  have reg:(dn a).val∈historicalOutgoingParameterWindow x d beta gamma := eq ▸ hu
  have bound:=original_unrestricted_le_filled_window_orbit x d n S hn k g sigma nu W V gamma gX phys res beta a b reg
  have orbit:=loc a.val ha.1 b.val hb.1
  have le0:finiteDeckDistance n D F a.val b.val≤F a.val b.val:=by
    simpa only [finiteDeckDistance,Function.iterate_zero_apply] using
      (iInf_le (fun j:Fin n=>F a.val (D^[j.val] b.val)) ⟨0,hn⟩)
  exact ((bound.trans_eq orbit).trans le0).trans_lt (sm a.val ha.2 b.val hb.2)
#print axioms suppliedOutgoingSeam_smallDiameterAtFilledPoint
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
