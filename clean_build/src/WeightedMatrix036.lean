import FourierForm036
import KadBalance
import ActualLocalPair
import ErasedTerm036
import SimplifyOrbital036
import SignedClock036

universe uRaw36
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

open SourceCapAngularNormalBox SourceCapSmallRadialBody SourceActualCapSlitSheets SourceCapOriginBall
open KnotHolonomy.Dots.SharedGeometry

@[reducible] private def sphereTopologyM : TopologicalSpace TauCeti.Sphere2 :=
  inferInstanceAs (TopologicalSpace ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
@[reducible] private def coreTopologyM (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    TopologicalSpace (CapInteriorCore x d) :=
  inferInstanceAs (TopologicalSpace ↥(SourceIntrinsicCollarClamp.capClampCore x d))

attribute [local instance] sphereTopologyM coreTopologyM

open P040Sphere

open DG08 CurrentCoefficients MP01Port SC36P035 MP05986
open SourceCapClockwiseDeck SourceCapSourceNormalSign
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralHurewiczPhysicalBasis
open scoped TensorProduct
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

variable (p : ℕ)
local notation "N₁" => (p+1 : ℕ)
local notation "H₁" => (Nat.succ_pos p)
local notation "U₁" => (fun j i => currentFilledComplexMembrane x d N₁ H₁ j i)
local notation "T₁" => (actualCapEigenClass x d p (eta x))
local notation "Q₁" => (Qform x d N₁ H₁)
local notation "M₁" => (clockMatrix x d)
local notation "ζ₁" => (zeta x)
local notation "S₁" => (sourceNormalSign x d)
open scoped Classical

def orderedMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => (1-ζ₁) * M₁ i j + (1-(ζ₁)⁻¹) * M₁ j i

theorem weighted_clock (v : Fin 2 → ℂ) :
    T₁ v = synthesize N₁ v (fun j => ζ₁ ^ j.val - 1) U₁ := by
  refine (actualCapEigenClass_physical_expansion x d p (eta x) v).trans ?_
  unfold capEigenvector eta
  simp only [inv_inv]
  rfl

theorem normalized (raw : ASDSetup.Raw.{uRaw36} d.disk N₁ x.omega) (h : ActualPairingRealizationGoal)
    (hr : ζ₁ ^ N₁ = 1) (hne : ζ₁ ≠ 1) (v w : Fin 2 → ℂ) :
    ((1 / (N₁ : ℝ) : ℝ) : ℂ) * SC28.Q_Z x d N₁ H₁ (T₁ v) (T₁ w) =
      firstMatrixPair (orderedMatrix x d) v w := by
  have he := sum_clock N₁ ζ₁ hr hne (zeta_norm x) Q₁ U₁ M₁
    (clock_entries x d N₁ H₁ raw h) v w
  have ht : Q₁ (T₁ v) (T₁ w) = (N₁:ℂ) * firstMatrixPair (orderedMatrix x d) v w := by
    rw [weighted_clock x d p v,weighted_clock x d p w]
    exact he
  have hz : (N₁ : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p
  change _ * Q₁ (T₁ v) (T₁ w) = _
  rw [ht,← mul_assoc,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,one_div,inv_mul_cancel₀ hz,one_mul]

theorem clock_orientation :
    orderedMatrix x d = if S₁ = 1 then sourceMatrix x else (sourceMatrix x).transpose := by
  have hz := congrArg star (eta_eq_star_zeta x)
  rw [star_star] at hz
  rw [← membraneMatrix_eq_sourceMatrix]
  ext i j
  by_cases hk : S₁ = 1 <;>
    simp only [orderedMatrix,clockMatrix,hk,if_true,if_false,Matrix.transpose_apply,membraneMatrix,hz]
  all_goals rfl

theorem normalized_forward (raw : ASDSetup.Raw.{uRaw36} d.disk N₁ x.omega) (h : ActualPairingRealizationGoal)
    (hr : ζ₁ ^ N₁ = 1) (hne : ζ₁ ≠ 1) (hk : S₁ = 1) :
    OriginalSC34Output x d p := by
  apply OriginalSC34Output.mk
  intro v w
  rw [normalized x d p raw h hr hne,clock_orientation,if_pos hk,membraneMatrix_eq_sourceMatrix]

#print axioms orderedMatrix
#print axioms weighted_clock
#print axioms normalized
#print axioms clock_orientation
#print axioms normalized_forward
end Knot036.Membrane
end
