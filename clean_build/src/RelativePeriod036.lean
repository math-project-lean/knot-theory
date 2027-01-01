import OutgoingRetainedCross
import ComplexCapping036
import MapEvaluation036
import NativeComparison036
import FullGreen036
import BoxInteger036
import BoxEvaluation036
import BoxCenter036
import PositiveBox036
import ScalarCohomology036
import PairMaps036
import PositiveSheet036

universe uRaw36
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000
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

open DG01 DG01.RationalCap CurrentCoefficients SC01 SC36P035
attribute [local implicit_reducible] SC01.OmegaC
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
local notation "n₀" => (p+1:ℕ)
local notation "h₀" => (Nat.succ_pos p)
local notation "Vcc" => (↥(currentH2CObject (CapFilledCarrier x d n₀)))
local notation "R₀" => (HRel x d n₀ h₀ 2)
local notation "C₀" => (Hc x d n₀ h₀ 2)
local notation "T₀" => (show Vcc →ₗ[ℂ] Vcc from MP02.positiveDeckHom x d p)
local notation "Vr" => (fun k : ℕ => (Erel x d n₀ h₀ k : Type))
local notation "Vc" => (fun k : ℕ => (OmegaC x d n₀ h₀ k : Type))
local instance : ∀ k, AddCommGroup (Vr k) := relativeGroups x d n₀ h₀
local instance : ∀ k, Module ℂ (Vr k) := relativeMods x d n₀ h₀
local instance : ∀ k, AddCommGroup (Vc k) := compactGroups x d n₀ h₀
local instance : ∀ k, Module ℂ (Vc k) := compactModules x d n₀ h₀
local instance (k : ℕ) : AddCommGroup ↥(Cycles (V:=Vr) (dRel x d n₀ h₀) k) :=
  (Cycles (V:=Vr) (dRel x d n₀ h₀) k).addCommGroup
local instance (k : ℕ) : Module ℂ ↥(Cycles (V:=Vr) (dRel x d n₀ h₀) k) :=
  (Cycles (V:=Vr) (dRel x d n₀ h₀) k).module
local instance (k : ℕ) : AddCommGroup (HRel x d n₀ h₀ k) := by
  change AddCommGroup (↥(Cycles (V:=Vr) (dRel x d n₀ h₀) k) ⧸ _)
  infer_instance
local instance (k : ℕ) : Module ℂ (HRel x d n₀ h₀ k) := by
  change Module ℂ (↥(Cycles (V:=Vr) (dRel x d n₀ h₀) k) ⧸ _)
  infer_instance
local instance (k : ℕ) : AddCommGroup ↥(Cycles (V:=Vc) (dCompact x d n₀ h₀) k) :=
  (Cycles (V:=Vc) (dCompact x d n₀ h₀) k).addCommGroup
local instance (k : ℕ) : Module ℂ ↥(Cycles (V:=Vc) (dCompact x d n₀ h₀) k) :=
  (Cycles (V:=Vc) (dCompact x d n₀ h₀) k).module
local instance (k : ℕ) : AddCommGroup (Hc x d n₀ h₀ k) := by
  change AddCommGroup (↥(Cycles (V:=Vc) (dCompact x d n₀ h₀) k) ⧸ _)
  infer_instance
local instance (k : ℕ) : Module ℂ (Hc x d n₀ h₀ k) := by
  change Module ℂ (↥(Cycles (V:=Vc) (dCompact x d n₀ h₀) k) ⧸ _)
  infer_instance

local notation "Rdeck" => (show R₀ →ₗ[ℂ] R₀ from P029Compatibility.relativePositiveFormH x d n₀ h₀ 2)
local notation "E₀" => (show C₀ ≃ₗ[ℂ] R₀ from SC08.actualCompactRelativeEquivalence x d n₀ h₀ 2)
local notation "Q₀" => (show C₀ →ₛₗ[starRingEnd ℂ] (C₀ →ₗ[ℂ] ℂ) from SC04.actualCompactQ x d n₀ h₀)
local notation "K₀" => (SC28.Q_rel_pos x d n₀ h₀)
local notation "A₀" => (SC28.Q_Z x d n₀ h₀)

def relativePeriod (raw : ASDSetup.Raw.{uRaw36} d.disk n₀ x.omega) : R₀ ≃ₗ[ℂ] Vcc :=
  ((actualDR04Data x d n₀ h₀ raw).DR_rel 2).trans (physicalCapping x d n₀ h₀)


theorem relativePeriod_pair (raw : ASDSetup.Raw.{uRaw36} d.disk n₀ x.omega) (a b : R₀) :
    K₀ a b = ((1 / (n₀ : ℝ) : ℝ) : ℂ) * A₀ ((relativePeriod x d p raw) a) ((relativePeriod x d p raw) b) := by
  k036_done (actualSC28Data x d n₀ h₀ raw).scalarPairing a b

theorem relativePeriod_deck (raw : ASDSetup.Raw.{uRaw36} d.disk n₀ x.omega) (a : R₀) :
    T₀ ((relativePeriod x d p raw) (Rdeck a)) = (relativePeriod x d p raw) a := by
  let f : R₀ →ₗ[ℂ] ↥(SC28.RelativeSingularCohomology x d n₀ h₀) := P029Ordinary.relativeH x d n₀ h₀ raw 2
  let z : ↥(SC28.RelativeSingularCohomology x d n₀ h₀) →ₗ[ℂ] Vcc := SC28.D_Z x d n₀ h₀
  have ht := P029SC28.D_Z_positive_deck x d n₀ h₀ (f a)
  have hr := P029Ordinary.relativeH_positive x d n₀ h₀ raw 2 a
  let B : Vcc ≃ₗ[ℂ] Vcc := P029SC28.positiveHomologyDeck x d n₀ h₀
  have ha := congrArg (fun y => B y) ht
  have hx := congrArg (fun y => T₀ (z y)) hr
  refine hx.trans ?_
  have hZ := B.apply_symm_apply (z (f a))
  rw [positiveDeck_original,← P029SC28.positiveHomologyDeck_original]
  k036_done ha.trans hZ

theorem relativePeriod_iff (raw : ASDSetup.Raw.{uRaw36} d.disk n₀ x.omega) (a : R₀) :
    Rdeck a = zeta x • a ↔ T₀ ((relativePeriod x d p raw) a) = eta x • (relativePeriod x d p raw) a := by
  constructor
  · intro h
    k036_done actualHomologicalClass_positiveDeck x d p raw (⟨a,h⟩ : SC28.RelativeFormEta x d n₀ h₀ (zeta x))
  · intro h
    apply ((relativePeriod x d p raw)).injective
    rw [map_smul]
    have hi : Function.Injective T₀ := by
      rw [positiveDeck_original,← P029SC28.positiveHomologyDeck_original]
      exact (show Vcc ≃ₗ[ℂ] Vcc from P029SC28.positiveHomologyDeck x d n₀ h₀).injective
    apply hi
    have hnz : zeta x ≠ 0 := Complex.exp_ne_zero _
    rw [relativePeriod_deck,map_smul,h,smul_smul,show zeta x * eta x = 1 from mul_inv_cancel₀ hnz,one_smul]

theorem actual_compact_pair (a b : C₀) :
    Q₀ a b = -K₀ (E₀ a) (E₀ b) := by
  let r : R₀ →ₗ[ℂ] C₀ := SC08.regularizeH x d n₀ h₀ 2
  have hr : (E₀).symm.toLinearMap = r := by k036_done SC08.actualCompactRelativeEquivalence_inverse x d n₀ h₀ 2
  have hf (v : C₀) : r (E₀ v) = v := by
    rw [← hr]
    exact (E₀).symm_apply_apply v
  have h := SC10.regularizedRelativeQ_matches_compact x d n₀ h₀ (E₀ a) (E₀ b)
  rw [hf a,hf b] at h
  apply neg_eq_iff_eq_neg.mp
  k036_done congrArg Neg.neg h.symm

#print axioms relativePeriod
#print axioms relativePeriod_pair
#print axioms relativePeriod_deck
#print axioms relativePeriod_iff
#print axioms actual_compact_pair
end Knot036.Membrane
end
