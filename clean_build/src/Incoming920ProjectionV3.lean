import Incoming920GateV2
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

def incoming920PhysicalProjection (P:Coord 4→Coord 4) : E4→E4 :=
 fun z=>incomingNativeCover n (original891TargetFrame (P (original891TargetFrame.symm z)))

theorem incoming920_projection_det (P:Coord 4→Coord 4) (y:Coord 4)
 (hp:DifferentiableAt ℝ P y)
 (off:unknotNormalReadout (original891TargetFrame (P y))≠0) :
 (fderiv ℝ (incoming920PhysicalProjection n P) (original891TargetFrame y)).det =
 (n:ℝ)*(fderiv ℝ P y).det := by
 let e:=original891TargetFrame
 let N:=incomingNativeCover n
 have normal:incomingNormalCoordinate (e (P y))≠0:=by
   intro eq
   have h:=congrArg Complex.orthonormalBasisOneI.repr eq
   change Complex.orthonormalBasisOneI.repr
     (Complex.orthonormalBasisOneI.repr.symm (unknotNormalReadout (e (P y))))=
     Complex.orthonormalBasisOneI.repr 0 at h
   rw [LinearIsometryEquiv.apply_symm_apply,map_zero] at h
   exact off h
 have dn:HasFDerivAt N (fderiv ℝ N (e (P y))) (e (P y)) :=
   (incomingNativeCover_smoothAt n normal).differentiableAt (by simp) |>.hasFDerivAt
 let Q:=e.symm ∘ N ∘ e
 have dq:HasFDerivAt Q ((e.symm.toContinuousLinearMap.comp
   (fderiv ℝ N (e (P y)))).comp e.toContinuousLinearMap) (P y) :=
   e.symm.hasFDerivAt.comp (P y) (dn.comp (P y) e.hasFDerivAt)
 have qdet: (fderiv ℝ Q (P y)).det=(n:ℝ) := by
   rw [dq.fderiv]
   exact (LinearMap.det_conj (fderiv ℝ N (e (P y))).toLinearMap e.symm.toLinearEquiv).trans
     (incoming909_actual_cover_det n (e (P y)) off)
 have dh:HasFDerivAt (Q ∘ P) ((fderiv ℝ Q (P y)).comp (fderiv ℝ P y)) y :=
   dq.differentiableAt.hasFDerivAt.comp y hp.hasFDerivAt
 have dh0:HasFDerivAt ((Q ∘ P) ∘ e.symm)
   (((fderiv ℝ Q (P y)).comp (fderiv ℝ P y)).comp e.symm.toContinuousLinearMap) (e y) := by
   have h1:=dh
   rw [←e.symm_apply_apply y] at h1
   simpa only [e.symm_apply_apply] using h1.comp (e y) e.symm.hasFDerivAt
 have df:=e.hasFDerivAt.comp (e y) dh0
 have eq:incoming920PhysicalProjection n P=e ∘ ((Q ∘ P) ∘ e.symm) := by
   funext z
   simp [incoming920PhysicalProjection,Q,N,e,Function.comp_def]
 rw [eq,df.fderiv]
 have h:=LinearMap.det_conj
   (((fderiv ℝ Q (P y)).comp (fderiv ℝ P y)).toLinearMap) e.toLinearEquiv
 exact h.trans ((LinearMap.det_comp _ _).trans (congrArg (fun r:ℝ=>r*(fderiv ℝ P y).det) qdet))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
