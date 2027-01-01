import Outgoing922ProjectedDetV2
import Outgoing922FactorV2
import Calibrated904V2
set_option allowUnsafeReducibility true in
attribute [local reducible] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.ActualOutgoingFilledSeam KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.punctBox KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.axisPlane
set_option warn.classDefReducibility false in
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingNativeSeamTopology
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001



open SourceCapCoverChartReadback SourceActualCapCyclicCover
open SourceActualBallSmoothAtlas SourceActualBallSmoothInclusion SourceCapFilledChartEmbedding
open SourceCapHalfspaceModel SourceInteriorEuclideanCharts
open SourceCapBranchedTopology
local notation "Ih" => modelWithCornersEuclideanHalfSpace 4


open GC01 Native911


open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open GC03
theorem outgoing922_regular_at_actual_germs (hn:0<n) (p:Completion.Surface d.disk) (r:capInteriorOpen x d n hn)
 (P:OpenPartialHomeomorph (Coord 4) (Coord 4)) (y:Coord 4)
 (hp:DifferentiableAt ℝ P y) :
 let e:=original891TargetFrame
 let j:=outgoing877CoordinateChart x d n hn r e
 let wS:=fun v=>normalAmbientOrientationCoefficient S.completion (S.atlas.charts p).chart (normalUniformizingCoordinates n (e v))
 let wT:=fun v=> -sc02ChartSign x d n hn r (e v)
 let f: E4→E4:=(fun q=>(capBranchedProjection x d n q).val) ∘ native895Forward e P j
 P y∈j.source → j (P y)∉range (capBranchInclusion x d n) →
 e y∈uniformizingSource S.completion n (S.atlas.charts p).chart →
 normalProjection (e y)≠0 →
 e y∈OffAxisSource (G:=S.completion) n (S.atlas.charts p).chart →
 ∀k:Model 4→UnitS3 × capAttachmentTimeOpen x d,
 ((originalCollarAmbient x d S.completion true) ∘ k) =ᶠ[𝓝 (e y)] uniformizingMap S.completion n (S.atlas.charts p).chart →
 f =ᶠ[𝓝 (e y)] physicalAttachmentPoint x d true ∘ k →
 0<calibrated904 P wS wT y := by
 intro e j wS wT f hj reg src off hz k same physical
 let W:=fun v:E4=>(capBranchedProjection x d n (j (e.symm v))).val
 have sign:=outgoing914_actual_projection_sign x d n hn r e (P y) hj reg
 obtain ⟨s,a,_,_,_,vv⟩:=outgoing914_every_original_regular x d n hn r e (P y) hj reg
 have dW : DifferentiableAt ℝ W (e (P y)):=vv.2.2.2.2.1
 have dt:=outgoing922_factor P y W hp dW
 have eq : f = fun v=>W (e (P (e.symm v))) := by
   funext v
   simp [f,W,native895Forward]
 rw [←eq] at dt
 obtain ⟨c,hc,h⟩:=outgoing922_original_projected_det x d S p (e y) src off hz k same f physical
 rw [dt] at h
 exact outgoing922_positive_quotient hc (Nat.cast_pos.mpr hn)
   ((source910_cover_evaluated_density S.completion n (S.atlas.charts p).chart).2 _ src) sign h
#print axioms outgoing922_regular_at_actual_germs
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
