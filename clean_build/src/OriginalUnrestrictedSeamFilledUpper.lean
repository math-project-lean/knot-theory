import HistoricalOutgoingWindowPuncture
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
theorem original_unrestricted_le_filled_window_orbit (hn:0<n) (k:Circle) :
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
      ∀ (beta:ℝ) (a b:originalOutgoingOrdinaryUpstairsOpen x d n),
        let dn:=originalOutgoingOrdinaryProjection x d n
        let iC:=outgoingComplementInclusion x d S.completion
        let pi:=capBranchedProjection x d n
        let O:=historicalOutgoingClosedWindow x d beta gamma
        (dn a).val∈historicalOutgoingParameterWindow x d beta gamma →
        ambientIntrinsic (𝓡 4) gX.tensor univ (iC (dn a)) (iC (dn b)) ≤
          finiteDeckDistance n (capFilledPositiveDeck x d n) (ambientIntrinsic (𝓡∂ 4) g (pi ⁻¹' O)) a.val b.val := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro g sigma nu W V gamma gX phys res beta a b dn iC pi O ha
  let T:Set (outgoingComplementOpen x d):=Subtype.val ⁻¹' historicalOutgoingParameterWindow x d beta gamma
  let Q:=iC '' T
  have ot:IsOpen T:=(historicalOutgoingParameterWindow_open x d beta gamma).preimage continuous_subtype_val
  obtain ⟨L,_,pl,_,_,_,cut⟩:=suppliedR013OutgoingUnrestrictedCost x d n S hn k g sigma nu W V gamma gX phys res T ot
    (historicalOutgoingParameterWindow_overlap x d S.completion beta gamma).2 (iC (dn a)) ⟨dn a,ha,rfl⟩
  obtain ⟨_,eq,_⟩:=cut (dn a) (dn b) a.val b.val rfl rfl pl
  have mono:ambientIntrinsic (𝓡 4) gX.tensor univ (iC (dn a)) (iC (dn b))≤
      ambientIntrinsic (𝓡 4) gX.tensor Q (iC (dn a)) (iC (dn b)) := by
    apply le_iInf
    intro z
    exact iInf_le (fun j:{l:ℝ // ambientPathLength (𝓡 4) gX.tensor univ (iC (dn a)) (iC (dn b)) l}=>ENNReal.ofReal j.val)
      ⟨z.val,ambientPathLength_mono (𝓡 4) (subset_univ Q) z.property⟩
  have deck:=exactR013OutgoingDeck_readback x d n S hn k g sigma nu W V phys
  have na : a.val∉range (capBranchInclusion x d n) := by
    have h:=a.property.1
    rwa [originalOutgoingPuncture_range_readback] at h
  have nb : b.val∉range (capBranchInclusion x d n) := by
    have h:=b.property.1
    rwa [originalOutgoingPuncture_range_readback] at h
  have full:=Outgoing717.original_outgoing_global_filled_finite_distance x d n hn g phys.2.1 deck O
    (historicalOutgoingClosedWindow_open x d beta gamma) a.val b.val na nb phys.2.2.1
  have punct:=Outgoing717.original_outgoing_punctured_finite_distance x d n hn g deck
    (O∩capPuncturedBallOpen x d) inter_subset_right a.val b.val phys.2.2.1
  have rew:=historicalOutgoingClosedWindow_puncture x d beta gamma
  change actualOutgoingClosedBallPoint x d '' T=O∩capPuncturedBallOpen x d at rew
  change ambientIntrinsic (𝓡 4) gX.tensor Q (iC (dn a)) (iC (dn b)) =
    finiteDeckDistance n (capFilledPositiveDeck x d n) (ambientIntrinsic (𝓡∂ 4) g (pi ⁻¹' (actualOutgoingClosedBallPoint x d '' T))) a.val b.val at eq
  rw [rew] at eq
  exact (mono.trans_eq eq).trans_eq (punct.symm.trans full)
#print axioms original_unrestricted_le_filled_window_orbit
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
