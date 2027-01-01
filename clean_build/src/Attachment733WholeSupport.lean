import Original733AmbientSupport
import Attachment733OutgoingSupport
import Incoming733PhysicalSupport
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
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
open SourceCapBranchedTopology
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledCompact SourceCapFilledHausdorff
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod SourceCapMetricBoundaryCoverage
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

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (capAttachmentBall x d) := borel _
local instance : BorelSpace (capAttachmentBall x d) := ⟨rfl⟩
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCornerChartMeasure SourceChartMetricDensity
open SourceActualCapEvenlyCovered
open SourceActualTwoCapDivisor001 SourceActualSeifertCap

open SourceActualOriginalNormalFiniteMeasure001

open KnotHolonomy.ContractRevision20261020.NativeMetricVolume
local instance : MeasurableSpace (Completion.Ambient d.disk) := borel _
local instance : BorelSpace (Completion.Ambient d.disk) := ⟨rfl⟩
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

open SourceActualIncomingBallDensity001 SourceActualIncomingBallNative001

theorem attachment733_retained_open_positive (hS : S.GeometryConditions)
    (gamma : ℝ) (U : Set (ActualTwoCapAttachment x d S.completion)) (hU : IsOpen U)
    (a : retainedOriginalOpen x d S.completion gamma)
    (ha : retainedOriginalInclusion x d S.completion gamma a ∈ U) :
    0 < actualRetainedOriginalMeasureOnX x d S gamma U := by
  rw [actualRetainedOriginalMeasureOnX_apply]
  apply original733_ambient_open_positive x d n S hS
  · exact (retainedOriginalAmbientPoint_isOpenEmbedding x d S.completion gamma).isOpenMap _
      (hU.preimage (retainedOriginalInclusion_isOpenEmbedding x d S.completion gamma).continuous)
  · exact ⟨a.val.val,a,ha,rfl⟩

theorem attachment733_mu_retained_open_positive (hS : S.GeometryConditions)
    (gamma : ℝ) (mu : Measure (ActualTwoCapAttachment x d S.completion))
    (hmu : mu.restrict (range (retainedOriginalInclusion x d S.completion gamma))=
      actualRetainedOriginalMeasureOnX x d S gamma)
    (U : Set (ActualTwoCapAttachment x d S.completion)) (hU : IsOpen U)
    (a : retainedOriginalOpen x d S.completion gamma)
    (ha : retainedOriginalInclusion x d S.completion gamma a ∈ U) : 0 < mu U := by
  have hp := attachment733_retained_open_positive x d n S hS gamma U hU a ha
  rw [←hmu,Measure.restrict_apply hU.measurableSet] at hp
  exact hp.trans_le (measure_mono inter_subset_left)

theorem attachment733_whole_open_positive (hS : S.GeometryConditions) (hn : 0<n)
    (gamma : ℝ) (hgamma : 0<gamma) (nu : Measure ClosedBall4)
    (hpos : ∀ U : Set ClosedBall4, IsOpen U → U.Nonempty → 0<nu U)
    (mu : Measure (ActualTwoCapAttachment x d S.completion))
    (hout : mu.restrict (actualMeasureOutgoing x d S.completion)=actualOutgoingMeasureOnX x d S.completion nu)
    (hin : mu.restrict (actualMeasureIncoming x d S.completion)=
      actualIncomingMeasureOnX x d S.completion (incomingActualPhysicalMeasure x d S hn))
    (hret : mu.restrict (range (retainedOriginalInclusion x d S.completion gamma))=
      actualRetainedOriginalMeasureOnX x d S gamma)
    (U : Set (ActualTwoCapAttachment x d S.completion)) (hU : IsOpen U) (hne : U.Nonempty) :
    0<mu U := by
  obtain ⟨z,hz⟩ := hne
  have hc : z ∈ actualMeasureOutgoing x d S.completion ∪ actualMeasureIncoming x d S.completion ∪
      range (retainedOriginalInclusion x d S.completion gamma) := by
    rw [actualMeasureOutgoing,actualMeasureIncoming,
      actualTwoCap_shrunk_three_piece_cover x d S.completion gamma hgamma]
    trivial
  rcases hc with ((⟨a,rfl⟩ | ⟨a,rfl⟩) | ⟨a,rfl⟩)
  · exact attachment733_mu_outgoing_open_positive x d n S nu hpos mu hout U hU a hz
  · exact attachment733_mu_incoming_open_positive x d n S hS hn mu hin U hU a hz
  · exact attachment733_mu_retained_open_positive x d n S hS gamma mu hret U hU a hz
#print axioms attachment733_retained_open_positive
#print axioms attachment733_mu_retained_open_positive
#print axioms attachment733_whole_open_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
