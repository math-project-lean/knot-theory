import Incoming1053JointV2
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
theorem original_normalized_measure (hn:0<n) :
 incomingActualPhysicalMeasure x d S hn = (n:ℝ≥0∞)⁻¹ •
  Measure.map (incomingNativeBallMap n) (incomingActualMetricVolume x d S hn) := rfl

theorem cornerPoint_eq_inverse (center:incomingCapBall) (y:E4)
 (hy:y∈cornerChartTarget (𝓡 4) incomingBallCenter) :
 cornerChartPoint (𝓡 4) incomingBallCenter y=incoming863InverseChart center y :=by
 have hv:=incomingBall_cornerPoint_val incomingBallCenter y hy
 have mem:y∈(incomingCapBall:Set E4):=by
  rw [←hv]
  exact (cornerChartPoint (𝓡 4) incomingBallCenter y).property
 apply Subtype.ext
 exact hv.trans ((incoming949_chart_exact center).2.2 y (by
  rw [(incoming949_chart_exact center).1];exact mem)).symm
theorem original_chart_tensor (hn:0<n) (center:incomingCapBall) (y:E4)
 (hy:y∈cornerChartTarget (𝓡 4) incomingBallCenter) :
 metricChartTensor (𝓡 4) (incomingGlobalTensor x d S hn) incomingBallCenter y =
 GG08Reentry1028.incoming1028Tensor x d n S hn center y :=by
 have op:IsOpen (cornerChartTarget (𝓡 4) incomingBallCenter):=by
  simpa [cornerChartTarget] using
   (chartAt E4 incomingBallCenter).open_target
 have eq:(fun z:E4=>(chartAt E4 incomingBallCenter).symm z)=ᶠ[𝓝 y]
    incoming863InverseChart center :=by
  filter_upwards [op.mem_nhds hy] with z hz
  exact cornerPoint_eq_inverse center z hz
 have de:=eq.mfderiv_eq (I:=𝓡 4) (I':=𝓡 4)
 ext u v
 change incomingGlobalTensor x d S hn ((chartAt E4 incomingBallCenter).symm y)
   (mfderiv (𝓡 4) (𝓡 4) (chartAt E4 incomingBallCenter).symm y u)
   (mfderiv (𝓡 4) (𝓡 4) (chartAt E4 incomingBallCenter).symm y v) =
  incomingGlobalTensor x d S hn (incoming863InverseChart center y)
   (mfderiv (𝓡 4) (𝓡 4) (incoming863InverseChart center) y u)
   (mfderiv (𝓡 4) (𝓡 4) (incoming863InverseChart center) y v)
 have du:=congrArg (fun L=>L u) de
 have dv:=congrArg (fun L=>L v) de
 have point (a b:E4):incomingGlobalTensor x d S hn ((chartAt E4 incomingBallCenter).symm y) a b =
   incomingGlobalTensor x d S hn (incoming863InverseChart center y) a b :=
  congrArg (fun q:incomingCapBall => incomingGlobalTensor x d S hn q a b) eq.self_of_nhds
 exact (point _ _).trans
  (congrArg₂ (fun (a b:E4)=>incomingGlobalTensor x d S hn (incoming863InverseChart center y) a b) du dv)

#print axioms original_normalized_measure
#print axioms cornerPoint_eq_inverse
#print axioms original_chart_tensor
end GG09Incoming1053
end KnotHolonomy.ContractRevision20261117.SourceForward0306
