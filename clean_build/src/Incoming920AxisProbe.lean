import Same921SourceDeckFourV2
import Regular908SourceV4
import Source910Density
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

theorem incoming920_axis_source_restriction
 (p:Completion.Surface d.disk) (a:axisPlane)
 (ha:a.val∈(S.atlas.charts p).chart.chart.source)
 (A:Set (Coord 4)) (oa:IsOpen A)
 (ca:original891SourceFrame.symm a.val∈A) :
 ∃ε:ℝ,0<ε ∧ ∃B:Set (Coord 4),IsOpen B ∧
 original891SourceFrame.symm a.val∈B ∧ B⊆A ∧
 (∀y∈B,dist (original891SourceFrame y) a.val<ε) ∧
 (∀y∈B,original891SourceFrame y∈uniformizingSource S.completion n (S.atlas.charts p).chart) ∧
 ContinuousOn (fun y=>normalAmbientOrientationCoefficient S.completion (S.atlas.charts p).chart
   (normalUniformizingCoordinates n (original891SourceFrame y))) B ∧
 (∀y∈B,normalAmbientOrientationCoefficient S.completion (S.atlas.charts p).chart
   (normalUniformizingCoordinates n (original891SourceFrame y))≠0) := by
 obtain ⟨ε,he,src,_off⟩:=regular908_original_source_ball x d n S p a ha
 let B:=A∩original891SourceFrame ⁻¹' Metric.ball a.val ε
 have ob:IsOpen B:=oa.inter (Metric.isOpen_ball.preimage original891SourceFrame.continuous)
 have cb:original891SourceFrame.symm a.val∈B:=by
   refine ⟨ca,?_⟩
   change dist (original891SourceFrame (original891SourceFrame.symm a.val)) a.val<ε
   simpa using he
 have inside:∀y∈B,original891SourceFrame y∈uniformizingSource S.completion n (S.atlas.charts p).chart:=
   fun y hy=>src _ hy.2
 have density:=Geometry.GG06.source910_cover_evaluated_density S.completion n (S.atlas.charts p).chart
 exact ⟨ε,he,B,ob,cb,fun _ hy=>hy.1,fun _ hy=>hy.2,inside,
   density.1.comp original891SourceFrame.continuous.continuousOn inside,
   fun y hy=>density.2 _ (inside y hy)⟩
#check Geometry.GG06.originalSplitE4
#check axisPlane
#check axisBoxJoin
#check Prod.dist_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306
