import Regular908GateV2
noncomputable section
set_option autoImplicit false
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
open Geometry.GG02 GC03 GC06

open KnotHolonomy.FullContracts20261013.ASDAdjoint Geometry.GG13

theorem regular908_original_source_ball
 (p:Completion.Surface d.disk) (a:axisPlane)
 (ha:a.val∈(S.atlas.charts p).chart.chart.source) :
 ∃ ε:ℝ,0<ε ∧
 (∀z:Model 4,dist z a.val<ε → z∈uniformizingSource S.completion n (S.atlas.charts p).chart) ∧
 (∀(δ:ℝ) (q:axisBox a δ),dist (originalBoxPos q) a.val<ε →
   q.2.val≠0 → originalBoxPos q∈OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart) := by
 have hc : a.val∈uniformizingSource S.completion n (S.atlas.charts p).chart := by
   change normalUniformizingCoordinates n a.val∈(S.atlas.charts p).chart.chart.source
   have zero : coverMap n (0:Model 2)=0 := by
     apply norm_eq_zero.mp
     rw [coverMap_norm,norm_zero]
   have fixed : normalUniformizingCoordinates n a.val=a.val := by
     simpa only [axisBoxJoin,zero,map_zero,add_zero] using (join_cov (n:=n) (a,0))
   rw [fixed]
   exact ha
 have near := (uniformizingSource_isOpen S.completion n (S.atlas.charts p).chart).mem_nhds hc
 obtain ⟨ε,he,inside⟩:=Metric.mem_nhds_iff.mp near
 refine ⟨ε,he,fun z hz=>inside hz,?_⟩
 intro δ q hq nz
 rw [GG13.actualOffAxisSource_eq]
 refine ⟨inside hq,?_⟩
 change normalProjection (axisBoxJoin (q.1.val,q.2.val))≠0
 rwa [join_normproj]

theorem regular908_same_parameter_window
 (p:Completion.Surface d.disk) (a:axisPlane)
 (ha:a.val∈(S.atlas.charts p).chart.chart.source)
 (δ:ℝ) (hd:0<δ) :
 ∃ Q:Set (axisBox a δ), IsOpen Q ∧
 (⟨a,Metric.mem_ball_self hd⟩,⟨0,by simpa using hd⟩)∈Q ∧
 ∀q∈Q,q.2.val≠0 →
   originalBoxPos q∈OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart := by
 obtain ⟨ε,he,_src,off⟩:=regular908_original_source_ball x d n S p a ha
 let Q: Set (axisBox a δ):=originalBoxPos ⁻¹' Metric.ball a.val ε
 refine ⟨Q,Metric.isOpen_ball.preimage (original786_fullBox_openEmbedding a δ).continuous,?_,?_⟩
 · change dist (originalBoxPos (⟨a,Metric.mem_ball_self hd⟩,⟨0,by simpa using hd⟩)) a.val<ε
   simpa [originalBoxPos,axisBoxJoin] using he
 · intro q hq nz
   exact off δ q hq nz
end KnotHolonomy.ContractRevision20261117.SourceForward0306
