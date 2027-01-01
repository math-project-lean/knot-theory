import Incoming1053OriginalChartV5
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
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

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G


open SourceActualIncomingMetricRestriction001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapDescent001 SourceActualIncomingNativeCapGauge001
open scoped ENNReal
namespace GG09Incoming1053
open SourceCornerChartMeasure SourceChartMetricDensity SourceActualIncomingBallDensity001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingBallNative001 Incoming809
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩
theorem actual_corner_density (hn:0<n) (center:incomingCapBall) (y:E4)
 (hy:y∈cornerChartTarget (𝓡 4) incomingBallCenter) :
 cornerChartDensity (𝓡 4) (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  (incomingGlobalTensor x d S hn) incomingBallCenter y =
 gg09_1048GramDensity (GG08Reentry1028.incoming1028Tensor x d n S hn center) y :=by
 change ENNReal.ofReal (SourcePositiveMetricGram.metricDensity
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  (metricChartTensor (𝓡 4) (incomingGlobalTensor x d S hn) incomingBallCenter y)) = _
 rw [original_chart_tensor x d n S hn center y hy]
 rfl

theorem actual_corner_target : cornerChartTarget (𝓡 4) incomingBallCenter=(incomingCapBall:Set E4) :=by
 ext y
 constructor
 · intro hy
   have h:=incomingBall_cornerPoint_val incomingBallCenter y hy
   rw [←h]
   exact (cornerChartPoint (𝓡 4) incomingBallCenter y).property
 · intro hy
   let q:incomingCapBall:=⟨y,hy⟩
   have hs:q∈(chartAt E4 incomingBallCenter).source:=by
    rw [incomingBall_chart_source];trivial
   exact ⟨chartAt E4 incomingBallCenter q,(chartAt E4 incomingBallCenter).map_source hs,
    incomingBall_chart_apply incomingBallCenter q⟩
#print axioms actual_corner_density
#print axioms actual_corner_target
theorem actual_metric_volume (hn:0<n) (center:incomingCapBall) :
 incomingActualMetricVolume x d S hn =
 Measure.map (incoming863InverseChart center)
  (((volume:Measure E4).restrict (incomingCapBall:Set E4)).withDensity
   (gg09_1048GramDensity (GG08Reentry1028.incoming1028Tensor x d n S hn center))) :=by
 let μ:Measure E4:=volume.restrict (cornerChartTarget (𝓡 4) incomingBallCenter)
 let ρ:=gg09_1048GramDensity (GG08Reentry1028.incoming1028Tensor x d n S hn center)
 have htarget:=cornerChartTarget_measurable (𝓡 4) incomingBallCenter
 have den:μ.withDensity (cornerChartDensity (𝓡 4) (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
   (incomingGlobalTensor x d S hn) incomingBallCenter)=μ.withDensity ρ :=by
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem htarget] with y hy
  exact actual_corner_density x d n S hn center y hy
 change Measure.map (cornerChartPoint (𝓡 4) incomingBallCenter) _ = _
 rw [den]
 have mapEq:Measure.map (cornerChartPoint (𝓡 4) incomingBallCenter) (μ.withDensity ρ)=
   Measure.map (incoming863InverseChart center) (μ.withDensity ρ) :=by
  apply Measure.map_congr
  have ae:∀ᵐ y∂μ,cornerChartPoint (𝓡 4) incomingBallCenter y=incoming863InverseChart center y:=by
   filter_upwards [ae_restrict_mem htarget] with y hy
   exact cornerPoint_eq_inverse center y hy
  exact ae.filter_mono (withDensity_absolutelyContinuous μ ρ).ae_le
 exact mapEq.trans (by rw [show μ=(volume:Measure E4).restrict (incomingCapBall:Set E4) from
  congrArg (fun U=> (volume:Measure E4).restrict U) actual_corner_target])
#print axioms actual_metric_volume
end GG09Incoming1053
end KnotHolonomy.ContractRevision20261117.SourceForward0306
