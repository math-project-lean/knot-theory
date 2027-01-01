import P040NE02ZeroBallSource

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


theorem ordinary_chart_eq_shared (p : XX) :
    chartAt E4 p = @chartAt E4 _ XX _
      (GP031066SharedAtlas.actualPieceChartedSpace x d S.completion) p :=
  congrArg (fun c : ChartedSpace E4 XX => @chartAt E4 _ XX _ c p) (P019AdoptedExact.atlas_eq x d n S)

def zeroBallPositiveNormal (v : E4) : E4 :=
  fourPointChart (originalXPhysicalTopForm x d n S) y.val.val
    (NE02.actualScaledNormalGraph x d n S hn D7 g D5 t
      ((zeroBallSourceChart x d n S hn D7 g D5 t y b).symm v).2) -
  fourPointChart (originalXPhysicalTopForm x d n S) y.val.val
    (((zeroBallSourceChart x d n S hn D7 g D5 t y b).symm v).1).val

theorem zeroBallPositiveNormal_formula (v : E4) :
    zeroBallPositiveNormal x d n S hn D7 g D5 t y b v =
      (fourPointCorrection (originalXPhysicalTopForm x d n S) y.val.val)
        (b.val.C.symm (NE02.actualDiagonalDefiningCoordinate x d n S hn D7 g D5 t
          y.val b.val.j b.val.C (positiveProductCoordinates.symm v))) := by
  unfold zeroBallPositiveNormal
  rw [zeroBallSourceChart_inverse]
  change (fourPointCorrection (originalXPhysicalTopForm x d n S) y.val.val)
    ((chartAt E4 y.val.val) _) -
    (fourPointCorrection (originalXPhysicalTopForm x d n S) y.val.val)
      ((chartAt E4 y.val.val) _) = _
  rw [←map_sub,ordinary_chart_eq_shared x d n S]
  apply congrArg (fourPointCorrection (originalXPhysicalTopForm x d n S) y.val.val)
  exact (b.val.C.symm_apply_apply _).symm

theorem zeroBallPositiveNormal_hasFDerivAt :
    HasFDerivAt (zeroBallPositiveNormal x d n S hn D7 g D5 t y b)
      (zeroBallPositiveDerivative x d n S hn D7 g D5 t y b).toContinuousLinearMap 0 := by
  let J := positiveProductCoordinates
  let R := fourPointCorrection (originalXPhysicalTopForm x d n S) y.val.val
  let psi := NE02.actualDiagonalDefiningCoordinate x d n S hn D7 g D5 t y.val b.val.j b.val.C
  have hd : HasFDerivAt psi b.val.B (J.symm (0:E4)) := by
    rw [map_zero]
    exact zeroBall_original_jet x d n S hn D7 g D5 t y b
  have h := R.hasFDerivAt.comp (0:E4)
    (b.val.C.symm.hasFDerivAt.comp (0:E4) (hd.comp (0:E4) J.symm.hasFDerivAt))
  have heq : zeroBallPositiveNormal x d n S hn D7 g D5 t y b =
      (fun v => R (b.val.C.symm (psi (J.symm v)))) := by
    funext v
    exact zeroBallPositiveNormal_formula x d n S hn D7 g D5 t y b v
  rw [heq]
  convert h using 1
  · rfl
  · ext v
    rfl

#print axioms zeroBallPositiveNormal_formula
#print axioms zeroBallPositiveNormal_hasFDerivAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040NE02
