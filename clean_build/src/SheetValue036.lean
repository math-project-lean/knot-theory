import CapCylinderIntegral
import CapClosedIntegral
import K036IncomingRetainedRegular
import OutgoingBackEnergy
import AtlasRead
import K036SelectedOutgoingFields
import PositiveSheet036
import DiagonalNumber036
import VerticalOne036
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Knot036.Membrane
open CategoryTheory CategoryTheory.Limits Topology Set Function
open scoped BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open KnotHolonomy.ProofContracts20261013.Classical
open DifferentialGeometry.Topology
open SourceCapBranchedCarrier SourceActualCapNormalCharts
open SourceCapFiniteLocalNormal SourceCapFiniteRepresentativeLocation SourceCapAngularSphereClass
open SourceCapSmallConePair SourceCapSignedGaussPairing001 SourcePinchedMayerNaturality001
open SourceOriginalCircleTorus001 SourceOriginalRationalTorus001
open SourceIntegralChainQInterface001 SourceOriginalClockProduct001
open SourceOriginalCubeFourClass001 SourceOriginalCubeMayerEvaluation001
open SourceOriginalCubeComplexEvaluation001 SourceAmbientLocalToSphereIso001
open SourceOriginalCubeSphereNormalization001 SourceSquarePositiveClockBoundary001
open SourceCapRawChartPair SourceSphereMembraneCycle001

open KnotHolonomy.Dots.SharedGeometry P040MP07 P040DG11 P040DG11.Coefficient DG01 DG01.RationalCap PD05 PD06 P040DG03 P040DG06 DG07 Metric

open GC01 SC25
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Y₀" => (doubleTop x d n hn)
local notation "B₀" => (actualBoundary x d n hn)
local notation "I₀" => (GC01.inclusion B₀ true)


open SourceCapFilledChartedSpace SourceActualCapInteriorModel SourceActualCapInteriorMembership
open SourceCapOriginBall SourceActualCapSlitSheets SourceActualBallSmoothAtlas
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open scoped Manifold
variable (e : CapSlitCoverFiber x d n)
local notation "o₀" => (capCoverInclusion x d n e.val)

theorem sheet_value (raw : ASDSetup.Raw d.disk n ↑x.omega) :
    letI : T2Space (↥Y₀) := actualAuxiliaryDouble_hausdorff x d n hn
    originalAmbientThomEvaluation x d n hn raw
      (supportMap coeff 4 {0} actualDiagonal (originVertical (sheetInc x d n hn e))
        (originVertical_avoid _ (sheet_injective x d n hn e)) unitFour) = 1 := by
  letI : T2Space (↥Y₀) := actualAuxiliaryDouble_hausdorff x d n hn
  let i := sheetInc x d n hn e
  have h₀ : i (intoOrigin 0) = I₀ o₀ := congrArg I₀ (sheet_origin x d n e)
  have ha : MapsTo (i.comp intoOrigin) {(0:E4)}ᶜ {I₀ o₀}ᶜ := by
    intro v hv he
    apply originVertical_avoid i (sheet_injective x d n hn e) hv
    exact h₀.trans (Eq.symm (show i (intoOrigin v) = I₀ o₀ from he))
  have hs := support_comp _ _ ha (baseVert_avoid (I₀ o₀)) unitFour
  rw [sheet_positive x d n hn e ha] at hs
  have eq : originVertical i = (baseVert (I₀ o₀)).comp (i.comp intoOrigin) :=
    ContinuousMap.ext (fun v => Prod.ext h₀ rfl)
  have hc : ∀ (f g : C(E4,Y₀ × Y₀)) (hf : MapsTo f {(0:E4)}ᶜ actualDiagonalᶜ)
      (hg : MapsTo g {(0:E4)}ᶜ actualDiagonalᶜ), f = g →
        supportMap coeff 4 {0} actualDiagonal f hf unitFour =
        supportMap coeff 4 {0} actualDiagonal g hg unitFour := by
    rintro f g hf hg rfl
    rfl
  exact (congrArg (originalAmbientThomEvaluation x d n hn raw)
    ((hc _ _ (originVertical_avoid i (sheet_injective x d n hn e)) ((baseVert_avoid _).comp ha) eq).trans hs)).trans
    (vertical_value x d n hn raw (I₀ o₀))

#print axioms sheet_value
end Knot036.Membrane
end
