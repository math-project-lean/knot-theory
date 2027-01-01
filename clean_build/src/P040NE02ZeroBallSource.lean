import P040NE02SameJetHomotopy
import P040DG11AbsoluteProductCharts
import P040OriginalXWholeProductClass

universe uRaw36
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option quotPrecheck false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040NE02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingAttachment001 SourceOpenCollarGluing SourceTruncatedCollarGluing
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01CurrentActualAmbientOpenCover CT01CurrentAmbientRetainedOpenSDR
open CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
open CT01ActualIntegralWToClosedH2 CT09ActualPositiveCapEndpoint
open CategoryTheory.Limits
attribute [local instance] quotientTopology

open CT09SamePrismNaturality
open CT09ActualCapResidualBounds CT01LiteralRetainedW
open CT09SignedActualResidualPrism CT09ActualThetaClip CT09RetainedCappingBoundary
open CT09ActualPositiveCapEndpoint CT09ActualSignedSeamReadback CT09ActualBoundaryCancel
open CT09ExactHsCoreReadback CT01OriginalRetainedSignedSuppliers CT01OriginalRetainedCylinderRestriction
open CT01OriginalClockPrismLocalization CT01OriginalIncomingExactSeamFill
open EndpointIndexContracts

open CT09ActualPrismAbsoluteChain CT01OriginalCT08SelectedClockReceiver
open CT01ActualOutgoingAbsCoordinate
open KnotHolonomy.ContractRevision20261026 NativeActualOriginalSourceFundamentalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle
open CT09SelectedNamedAbsoluteClass
open CT06IntersectionPreservation CT06OriginalCapNaturality CT06NativeCapHomology
open CT06LiteralGlobalPaddingHomotopy CT06ActualIsomorphisms
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply


variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "G" => S.completion
local notation "XX" => ActualTwoCapAttachment x d G
local notation "YS" => OriginalSigma x d G


open Geometry.GG02 SourceCapBranchedCarrier
local instance : ChartedSpace E2 YS := originalSigmaChartedSpace x d S.completion
local instance : IsManifold (𝓡 2) ∞ YS := (GP031067.actual_closed_surface_law x d n S).2.1

variable (hn : 0 < n) (D7 : GG07Data x d n S hn)
    (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (D5 : GG05Data x d n S hn g D7.charts.beta)


open P040DG11 PD05 P040SigmaModel P040OriginalXGeometry P040FourOrientation
local notation "A" => TE09ActualNormal.normalAtlas x d n S hn D7
local instance : T2Space YS := GP031054.originalSigmaHausdorff x d S.completion
local instance : ChartedSpace E4 XX := (actualGP02 x d n S).ordinaryCharts
local instance : IsManifold (𝓡 4) ∞ XX := (actualGP02 x d n S).ordinaryManifold
local instance : T2Space XX := (actualGP02 x d n S).hausdorff
variable (t : ℝ) (y : (TE09.actual x d n S hn D7).2.Z)
variable (b : NE02.ActualDiagonalZeroBall x d n S hn D7 g D5 t y)

def zeroBallSourceChart : OpenPartialHomeomorph (YS × YS) E4 :=
  recenteredLocalChart (localSurfaceProductChart (X:=TopCat.of YS) (Y:=TopCat.of YS)
    ((A).chart b.val.j).base ((A).chart b.val.j).base)
    (y.val,y.val)

theorem zeroBallSourceChart_mem :
    (y.val,y.val) ∈ (zeroBallSourceChart x d n S hn D7 g D5 t y b).source :=
  ⟨⟨⟨b.property.1.1,b.property.1.1⟩,trivial⟩,trivial⟩

theorem zeroBallSourceChart_zero : zeroBallSourceChart x d n S hn D7 g D5 t y b (y.val,y.val) = 0 :=
  recenteredLocalChart_point _ _

theorem zeroBallSourceChart_inverse (v : E4) :
    (zeroBallSourceChart x d n S hn D7 g D5 t y b).symm v =
      NE02.actualDiagonalCenteredSource x d n S hn D7 y.val b.val.j (positiveProductCoordinates.symm v) := by
  let a := ((A).chart b.val.j).base
  change (a.symm (positiveProductCoordinates.symm (v + positiveProductCoordinates (a y.val,a y.val))).1,
    a.symm (positiveProductCoordinates.symm (v + positiveProductCoordinates (a y.val,a y.val))).2) = _
  rw [map_add,positiveProductCoordinates.symm_apply_apply]
  rfl

theorem zeroBall_original_jet :
    HasFDerivAt (NE02.actualDiagonalDefiningCoordinate x d n S hn D7 g D5 t y.val b.val.j b.val.C)
      b.val.B 0 := b.property.2.1.2.2.2.2.1

theorem zeroBall_derivative_det_ne : LinearMap.det b.val.B.toLinearMap ≠ 0 :=
  b.property.2.1.2.2.2.2.2.2.2.1

def zeroBallRawDerivativeEquiv : (E2 × E2) ≃L[ℝ] (E2 × E2) :=
  b.val.B.toContinuousLinearEquivOfDetNeZero (zeroBall_derivative_det_ne x d n S hn D7 g D5 t y b)

def zeroBallPositiveDerivative : E4 ≃L[ℝ] E4 :=
  ((positiveProductCoordinates.symm.trans
    (zeroBallRawDerivativeEquiv x d n S hn D7 g D5 t y b)).trans b.val.C.symm).trans
      (fourPointCorrection (originalXPhysicalTopForm x d n S) y.val.val)

#print axioms zeroBallSourceChart_inverse
#print axioms zeroBall_original_jet
#print axioms zeroBallPositiveDerivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040NE02
