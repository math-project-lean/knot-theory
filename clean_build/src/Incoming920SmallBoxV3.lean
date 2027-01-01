import Incoming920AxisProbe
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry Geometry.GG02 Geometry.GG01 Geometry.GG13 Geometry.GG25Canonical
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


open GG01 GG25Canonical GG13 GG13CoverNative ASDNormalConventions

open GC03 GC06
open Geometry.GP01 KnotHolonomy.Geometry Completion
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.FullContracts20261013 ASDGeometry
open Geometry.GG17 Geometry.GG13CoverNative Geometry.GG20 Geometry.GG24
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam ActualOutgoingFilledSeam
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricRegularity
open SourceActualCapInteriorModel SourceActualCapInteriorMembership
set_option allowUnsafeReducibility true in
attribute [local reducible] punctBox axisPlane axisBox fullDisk
open KnotHolonomy.FullContracts20261013.ASDAdjoint


open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral

theorem incoming920_smaller_source_box
 (p:Completion.Surface d.disk) (a:axisPlane)
 (ha:a.val∈(S.atlas.charts p).chart.chart.source)
 (δ:ℝ) (hd:0<δ) :
 ∃ρ:ℝ,0<ρ ∧ ρ≤δ ∧
 ∀q:axisBox a ρ,originalBoxPos q∈uniformizingSource S.completion n (S.atlas.charts p).chart := by
 obtain ⟨ε,he,src,_off⟩:=regular908_original_source_ball x d n S p a ha
 have center:Geometry.GG06.originalSplitE4 (a,(0:E2))=a.val:=by
   change axisBoxJoin (a,(0:E2))=a.val
   simp [axisBoxJoin]
 have near:Geometry.GG06.originalSplitE4 ⁻¹' Metric.ball a.val ε∈𝓝 (a,(0:E2)):=by
   apply Geometry.GG06.originalSplitE4.continuous.continuousAt.preimage_mem_nhds
   rw [center]
   exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self he)
 obtain ⟨η,hη,sub⟩:=Metric.mem_nhds_iff.mp near
 refine ⟨min η δ,lt_min hη hd,min_le_right _ _,?_⟩
 intro q
 have hpair : dist (q.1.val,q.2.val) (a,(0:Model 2))<η := by
  rw [Prod.dist_eq,max_lt_iff]
  exact ⟨lt_of_lt_of_le q.1.property (min_le_left _ _), by simpa only [dist_zero_right] using lt_of_lt_of_le q.2.property (min_le_left η δ)⟩
 have hi : dist (Geometry.GG06.originalSplitE4 (q.1.val,q.2.val)) a.val < ε := sub hpair
 change dist (axisBoxJoin (q.1.val,q.2.val)) a.val < ε at hi
 change axisBoxJoin (q.1.val,q.2.val) ∈ uniformizingSource S.completion n (S.atlas.charts p).chart
 exact src _ hi

end KnotHolonomy.ContractRevision20261117.SourceForward0306
