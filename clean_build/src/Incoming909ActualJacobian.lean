import Incoming909OriginalSplit
import Incoming909PhysicalFrame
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
open KnotHolonomy.Family.KnotNormalTwoFrame (normalDirections)

theorem incoming909_actual_cover_det (v:E4) (hv:unknotNormalReadout v≠0):
 (fderiv ℝ (incomingNativeCover n) v).toLinearMap.det=(n:ℝ) := by
 let J:=incoming909Split
 let t:=J.symm v
 let T':=fun q:unknotPlane × E2=>(q.1,coverMap n q.2)
 have hz:t.2≠0:=hv
 have dt:=Native909.originalProductCover_hasFDerivAt n t.1 t.2 hz
 have h0:=dt.comp v J.symm.hasFDerivAt
 have h1:=J.hasFDerivAt.comp v h0
 have eq:incomingNativeCover n=J ∘ T' ∘ J.symm:=by
   funext y;exact incoming909_cover_conjugacy n y
 rw [eq,h1.fderiv]
 exact (LinearMap.det_conj
   (((ContinuousLinearMap.id ℝ unknotPlane).prodMap (fderiv ℝ (coverMap n) t.2)).toLinearMap)
     J.toLinearEquiv).trans (by
       change ((LinearMap.id : unknotPlane→ₗ[ℝ]unknotPlane).prodMap
         (fderiv ℝ (coverMap n) t.2).toLinearMap).det=(n:ℝ)
       rw [LinearMap.det_prodMap,LinearMap.det_id,one_mul,Native909.originalCover_det_off_axis n t.2 hz])

theorem incoming909_actual_cover_oriented (hn:0<n) (v:E4) (hv:unknotNormalReadout v≠0):
 physicalFourVolume (fun i=>(fderiv ℝ (incomingNativeCover n) v) (incoming909PhysicalBasis i))=(n:ℝ) ∧
 0<physicalFourVolume (fun i=>(fderiv ℝ (incomingNativeCover n) v) (incoming909PhysicalBasis i)) := by
 rw [incoming909_frame_jacobian,incoming909_actual_cover_det n v hv]
 exact ⟨rfl,by exact_mod_cast hn⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
