import NegativeEither036
import K036CylinderIncoming
import K036CylinderOutgoing
import ClosedFormula
import TangentLocal036
import WeightedMatrix036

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
local notation "V₁" => (currentH2CObject (CapFilledCarrier x d N₁))
local notation "T₁" => (actualCapEigenClass x d p (eta x))
local notation "Q₁" => (Qform x d N₁ H₁)
local notation "ζ₁" => (zeta x)
open scoped Classical

local notation "D₁" => (show (↥V₁) →ₗ[ℂ] (↥V₁) from MP02.positiveDeckHom x d p)
local notation "α₁" => (show (Fin 2 → ℂ) →ₗ[ℂ] (↥V₁) from MP02.actualEigenLinear x d p (eta x))
local notation "Y₁" => (LinearMap.ker (D₁ - eta x • LinearMap.id))
theorem weighted_negative (raw : ASDSetup.Raw.{uRaw36} d.disk N₁ x.omega) (h : ActualPairingRealizationGoal)
    (s : OriginalSC35Output x) (hr : ζ₁ ^ N₁ = 1) (hne : ζ₁ ≠ 1) (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    (Q₁ (T₁ v) (T₁ v)).re < 0 := by
  have ha := normalized x d p raw h hr hne v v
  rw [clock_orientation] at ha
  have hl := definite_both x d s v hv
  rw [← ha, Complex.re_ofReal_mul] at hl
  change (SC28.Q_Z x d N₁ H₁ (T₁ v) (T₁ v)).re < 0
  apply neg_of_mul_neg_right hl
  exact div_nonneg zero_le_one (Nat.cast_nonneg _)

theorem sector_injective (raw : ASDSetup.Raw.{uRaw36} d.disk N₁ x.omega) (h : ActualPairingRealizationGoal)
    (s : OriginalSC35Output x) (hr : ζ₁ ^ N₁ = 1) (hne : ζ₁ ≠ 1) : Function.Injective T₁ := by
  change Function.Injective α₁
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  by_contra hn
  have hl := weighted_negative x d p raw h s hr hne v hn
  change T₁ v = 0 at hv
  rw [hv] at hl
  rw [map_zero, Complex.zero_re] at hl
  exact lt_irrefl _ hl

def sectorEquiv (raw : ASDSetup.Raw.{uRaw36} d.disk N₁ x.omega) (h : ActualPairingRealizationGoal)
    (s : OriginalSC35Output x) (hr : ζ₁ ^ N₁ = 1) (hne : ζ₁ ≠ 1) : (Fin 2 → ℂ) ≃ₗ[ℂ] (↥Y₁) :=
  LinearEquiv.ofBijective (show (Fin 2 → ℂ) →ₗ[ℂ] (↥Y₁) from MP02.actualEigenKernelMap x d p (eta x) (eta_root x p hr))
    ⟨fun v w hh => sector_injective x d p raw h s hr hne (congrArg Subtype.val hh), by
      intro z
      refine ⟨MP02.actualEigenPreimage x d p (eta x) z.val,Subtype.ext ?_⟩
      apply (SC33.actual.originalOnto x d p (eta x) (eta_root x p hr)
        (eta_ne_one x hne)).2.2
      have hz := z.property
      exact sub_eq_zero.mp (show D₁ z.val - eta x • z.val = 0 from hz)⟩

theorem sector_rank (raw : ASDSetup.Raw.{uRaw36} d.disk N₁ x.omega) (h : ActualPairingRealizationGoal)
    (s : OriginalSC35Output x) (hr : ζ₁ ^ N₁ = 1) (hne : ζ₁ ≠ 1) : Module.finrank ℂ (↥Y₁) = 2 := by
  rw [← (sectorEquiv x d p raw h s hr hne).finrank_eq]
  simp

theorem sector_negative (raw : ASDSetup.Raw.{uRaw36} d.disk N₁ x.omega) (h : ActualPairingRealizationGoal)
    (s : OriginalSC35Output x) (hr : ζ₁ ^ N₁ = 1) (hne : ζ₁ ≠ 1) (z : V₁) (hz : D₁ z = eta x • z) (hne' : z ≠ 0) :
    (SC28.Q_Z x d N₁ H₁ z z).re < 0 := by
  let v : Fin 2 → ℂ := MP02.actualEigenPreimage x d p (eta x) z
  have hv : T₁ v = z := (SC33.actual.originalOnto x d p (eta x) (eta_root x p hr)
    (eta_ne_one x hne)).2.2 _ hz
  have hv0 : v ≠ 0 := by
    intro h0
    apply hne'
    change α₁ v = z at hv
    rw [h0,map_zero] at hv
    exact hv.symm
  change (Q₁ z z).re < 0
  rw [← hv]
  exact weighted_negative x d p raw h s hr hne v hv0

#print axioms weighted_negative
#print axioms sector_injective
#print axioms sectorEquiv
#print axioms sector_rank
#print axioms sector_negative
end Knot036.Membrane
end
