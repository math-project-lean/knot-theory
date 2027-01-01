import Incoming909ActualJacobian
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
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
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open ASDGeometry ASDAdjoint
open GG13 GG17 GG13CoverNative
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
open SourceActualSeifertCap
open GG01 GG25Canonical ASDNormalConventions
open SourceCapBranchedTopology SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceActualCapContractibleCharts
set_option maxHeartbeats 500000
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology


open SourceActualCapNativeCoverTransition SourceFiniteFourier
open SourceActualIncomingMetricDeck001


open SourceActualIncomingUnknotCollar001





open KnotHolonomy.ContractRevision20261109.SourceUnknotNormalCoordinates
open SourceActualIncomingBallNative001 SourceOpenCollarGluing


open SourceActualIncomingMetricDeck001

open SourceActualIncomingGlobalMetric001

open KnotHolonomy.ContractRevision20261109.SourceUnknotNormalCoordinates
open SourceActualIncomingBallNative001
open SourceOpenInclusionSmooth001 SourceActualIncomingCoverDerivative001
open GC03
def incoming909CoordinateProjection (source target:incomingCapBall) : Coord 4→Coord 4 :=
 fun y=>(incoming872CoordinateChart target original891TargetFrame).symm
   (incomingNativeBallMap n (incoming872CoordinateChart source original891TargetFrame y))

theorem incoming909_chart_value (source:incomingCapBall) (y:Coord 4)
 (hy:y∈(incoming872CoordinateChart source original891TargetFrame).source):
 (incoming872CoordinateChart source original891TargetFrame y).val=original891TargetFrame y := by
 let f:=openInclusionPartialDiffeomorph 𝓘(ℝ,E4) incomingCapBall source
 exact f.right_inv hy.2

theorem incoming909_actual_coordinate_formula (source target:incomingCapBall) (y:Coord 4)
 (hy:y∈(incoming872CoordinateChart source original891TargetFrame).source):
 incoming909CoordinateProjection n source target y =
 original891TargetFrame.symm (incomingNativeCover n (original891TargetFrame y)) := by
 change original891TargetFrame.symm
   (incomingNativeCover n (incoming872CoordinateChart source original891TargetFrame y).val)=_
 rw [incoming909_chart_value source y hy]

theorem incoming909_chart_physical_derivative (source:incomingCapBall) (y:Coord 4)
 (hy:y∈(incoming872CoordinateChart source original891TargetFrame).source):
 fderiv ℝ (fun z=>(incoming872CoordinateChart source original891TargetFrame z).val) y=
 original891TargetFrame.toContinuousLinearMap := by
 have eq:(fun z=>(incoming872CoordinateChart source original891TargetFrame z).val)=ᶠ[𝓝 y]
   original891TargetFrame:=by
   filter_upwards [(incoming872CoordinateChart source original891TargetFrame).open_source.mem_nhds hy] with z hz
   exact incoming909_chart_value source z hz
 rw [eq.fderiv_eq,original891TargetFrame.hasFDerivAt.fderiv]

theorem incoming909_chart_positive (source:incomingCapBall) (y:Coord 4)
 (hy:y∈(incoming872CoordinateChart source original891TargetFrame).source):
 physicalFourVolume (fun i=>(fderiv ℝ
  (fun z=>(incoming872CoordinateChart source original891TargetFrame z).val) y) (Pi.single i (1:ℝ)))=1 := by
 rw [incoming909_chart_physical_derivative source y hy]
 exact incoming909_frame_positive

theorem incoming909_coordinate_det (source target:incomingCapBall) (y:Coord 4)
 (hy:y∈(incoming872CoordinateChart source original891TargetFrame).source)
 (hz:unknotNormalReadout (original891TargetFrame y)≠0):
 (fderiv ℝ (incoming909CoordinateProjection n source target) y).toLinearMap.det=(n:ℝ) := by
 let e:=original891TargetFrame
 have normal:incomingNormalCoordinate (e y)≠0:=by
   intro eq
   have h:=congrArg Complex.orthonormalBasisOneI.repr eq
   change Complex.orthonormalBasisOneI.repr
     (Complex.orthonormalBasisOneI.repr.symm (unknotNormalReadout (e y)))=
     Complex.orthonormalBasisOneI.repr 0 at h
   rw [LinearIsometryEquiv.apply_symm_apply,map_zero] at h
   exact hz h
 have hf:HasFDerivAt (incomingNativeCover n) (fderiv ℝ (incomingNativeCover n) (e y)) (e y):=
   (incomingNativeCover_smoothAt n normal).differentiableAt (by simp) |>.hasFDerivAt
 have hc:=e.symm.hasFDerivAt.comp y (hf.comp y e.hasFDerivAt)
 have eq:incoming909CoordinateProjection n source target =ᶠ[𝓝 y]
   (e.symm ∘ incomingNativeCover n ∘ e):=by
   filter_upwards [(incoming872CoordinateChart source e).open_source.mem_nhds hy] with z hz
   exact incoming909_actual_coordinate_formula n source target z hz
 rw [eq.fderiv_eq,hc.fderiv]
 exact (LinearMap.det_conj (fderiv ℝ (incomingNativeCover n) (e y)).toLinearMap
   e.symm.toLinearEquiv).trans (incoming909_actual_cover_det n (e y) hz)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
