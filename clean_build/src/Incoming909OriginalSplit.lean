import Native909ProductJacobian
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
def incoming909Split : (unknotPlane × E2) ≃L[ℝ] E4 := by
  let j : (unknotPlane × E2) →ₗ[ℝ] E4 :=
    (unknotPlane.subtype.comp (LinearMap.fst ℝ unknotPlane E2)) +
      (normalDirections unknotRepresentative 1).toLinearMap.comp (LinearMap.snd ℝ unknotPlane E2)
  let l : (unknotPlane × E2) ≃ₗ[ℝ] E4 :=
    { j with
      invFun := fun z => (unkTang z,unknotNormalReadout z)
      left_inv := by
        intro t; apply Prod.ext
        · apply Subtype.ext
          change unkJoin t - normalDirections _ _ (unknotNormalReadout (unkJoin t)) = _
          rw [unkJoin_normal]; exact add_sub_cancel_right _ _
        · exact unkJoin_normal t
      right_inv := by
        intro z
        change z-normalDirections _ _ (unknotNormalReadout z)+normalDirections _ _ (unknotNormalReadout z) = z
        exact sub_add_cancel _ _ }
  exact l.toContinuousLinearEquiv
theorem incoming909Split_val (t : unknotPlane × E2) :
    incoming909Split t = unkJoin t := rfl
open SourceNativeComplexCover
theorem incoming909_cover_conjugacy (v:E4) :
 incomingNativeCover n v =
 incoming909Split ((incoming909Split.symm v).1,coverMap n (incoming909Split.symm v).2) := by
 change incomingPlaneProjection v +
   incomingNormalEmbedding (nativeComplexCover n (incomingNormalCoordinate v)) =
   v - normalDirections _ _ (unknotNormalReadout v) +
     normalDirections _ _ (coverMap n (unknotNormalReadout v))
 let E:=Complex.orthonormalBasisOneI.repr
 change v - normalDirections _ _ (E (E.symm (unknotNormalReadout v))) +
   normalDirections _ _ (E (E.symm (coverMap n (E (E.symm (unknotNormalReadout v)))))) = _
 simp only [E.apply_symm_apply]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
