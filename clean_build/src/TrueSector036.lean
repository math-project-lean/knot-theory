import CokerTesting036
import SectorRank036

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
open scoped Classical

open KnotHolonomy.ContractRevision20261031.ActualBoundaryRootCharacter

theorem zeta_lt (x : TargetSpectralPoint) : zeta x ≠ 1 := targetSpectralUnit_ne_one x
theorem zeta_root (x : TargetSpectralPoint) (n : ℕ)
    (hc : ∃ ell : ℕ, (n:ℝ) * x.omega.val = (ell:ℝ)) : zeta x ^ n = 1 := by
  obtain ⟨m,hm⟩ := hc
  unfold zeta spectralUnit
  rw [← Complex.exp_nat_mul]
  have he : (n:ℂ) * (((4 * Real.pi * x.omega.val : ℝ):ℂ) * Complex.I) =
      ((2*m:ℕ):ℂ) * (2 * Real.pi * Complex.I) := by
    have he' := congrArg (fun a : ℝ => (a:ℂ)) hm
    push_cast at he' ⊢
    rw [← he']
    ring
  rw [he,Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow]

local notation "D₁" => (MP02.positiveDeckHom x d p)

def sectorConclusion : Prop :=
    Nonempty ((Fin 2 → ℂ) ≃ₗ[ℂ] ↥(LinearMap.ker (D₁ - eta x • LinearMap.id))) ∧
    (∀ z : V₁, D₁ z = eta x • z → z ≠ 0 → (SC28.Q_Z x d N₁ H₁ z z).re < 0)

theorem original_sector (I : SourceEndpointContracts.Task0306.Input)
    (hc : ∃ ell : ℕ, ((N₁:ℕ) : ℝ) * x.omega.val = (ell:ℝ))
    (raw : ASDSetup.Raw.{uRaw36} d.disk N₁ x.omega) :
    sectorConclusion x d p := by
  have h : ActualPairingRealizationGoal := I.1.2.2.1
  have s : OriginalSC35Output x := OriginalSC35Output.mk (sourceLTSignature_eq_neg_two I x)
  have hr := zeta_root x N₁ hc
  exact ⟨⟨sectorEquiv x d p raw h s hr (zeta_lt x)⟩,sector_negative x d p raw h s hr (zeta_lt x)⟩

#print axioms zeta_lt
#print axioms zeta_root
#print axioms sectorConclusion
#print axioms original_sector
end Knot036.Membrane
end
