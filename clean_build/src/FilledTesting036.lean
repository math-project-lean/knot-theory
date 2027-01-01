import FirstPeriod036
import SilentPhysicalNatural036
import TensorClass036
import CompactSector036
import CycleDeck036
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
local notation "R₀" => (HRel x d n₀ h₀ 2)
local notation "C₀" => (Hc x d n₀ h₀ 2)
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

open Manifold Filter
open scoped ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapFullDiskTransition
open SourceActualCapInteriorModel SourceCapFilledDeckSmooth
open KnotHolonomy.ContractRevision20261114.SourceCapInteriorPositiveDeckHomeomorphism074
open KnotHolonomy.ContractRevision20261114.SourceCapFilledPositiveDeckHomeomorphism074
local notation "Zc" => Cycles (V:=Vc) (dCompact x d n₀ h₀) 2
local notation "Bc" => Boundaries (V:=Vc) (dCompact x d n₀ h₀) (dCompact_sq x d n₀ h₀) 2
local notation "α" => (Fin 2 → ℂ)
local notation "cp" => compactPull x d p 2

local notation "Vf" => (fun k : ℕ => (OmegaF x d n₀ h₀ k : Type))
local notation "Vo" => (fun k : ℕ => (OmegaO x d n₀ h₀ k : Type))
local notation "F₀" => HF x d n₀ h₀ 2
local notation "O₀" => Ho x d n₀ h₀ 2
local notation "dF" => dFilled x d n₀ h₀
local notation "dO" => dOrdinary x d n₀ h₀
local instance : ∀ k, AddCommGroup (Vf k) := filledGroups x d n₀ h₀
local instance : ∀ k, Module ℂ (Vf k) := filledMods x d n₀ h₀
local instance : ∀ k, AddCommGroup (Vo k) := ordinaryGroups x d n₀ h₀
local instance : ∀ k, Module ℂ (Vo k) := ordinaryModules x d n₀ h₀
local instance (k : ℕ) : AddCommGroup ↥(Cycles (V:=Vf) dF k) :=
  (Cycles (V:=Vf) dF k).addCommGroup
local instance (k : ℕ) : Module ℂ ↥(Cycles (V:=Vf) dF k) :=
  (Cycles (V:=Vf) dF k).module
local instance (k : ℕ) : AddCommGroup (HF x d n₀ h₀ k) := by
  change AddCommGroup (↥(Cycles (V:=Vf) dF k) ⧸ _)
  infer_instance
local instance (k : ℕ) : Module ℂ (HF x d n₀ h₀ k) := by
  change Module ℂ (↥(Cycles (V:=Vf) dF k) ⧸ _)
  infer_instance
local instance (k : ℕ) : AddCommGroup ↥(Cycles (V:=Vo) dO k) :=
  (Cycles (V:=Vo) dO k).addCommGroup
local instance (k : ℕ) : Module ℂ ↥(Cycles (V:=Vo) dO k) :=
  (Cycles (V:=Vo) dO k).module
local instance (k : ℕ) : AddCommGroup (Ho x d n₀ h₀ k) := by
  change AddCommGroup (↥(Cycles (V:=Vo) dO k) ⧸ _)
  infer_instance
local instance (k : ℕ) : Module ℂ (Ho x d n₀ h₀ k) := by
  change Module ℂ (↥(Cycles (V:=Vo) dO k) ⧸ _)
  infer_instance
local notation "Pc" => pullCycle x d p
local notation "qc" => (show ↥(Zc) →ₗ[ℂ] C₀ from (Bc).mkQ)
local notation "Fdeck" => (show F₀ →ₗ[ℂ] F₀ from P029Compatibility.absolutePositiveFormH x d n₀ h₀ 2)
local notation "ff" => (show R₀ →ₗ[ℂ] F₀ from forgetRelative x d n₀ h₀ 2)
local notation "res" => (show F₀ →ₗ[ℂ] O₀ from filledRestrictionH x d n₀ h₀ 2)
local notation "mixed" => (show C₀ →ₛₗ[starRingEnd ℂ] (O₀ →ₗ[ℂ] ℂ) from SC04.actualMixedPairing x d n₀ h₀ 2)
def extendClass : C₀ →ₗ[ℂ] F₀ := (ff).comp (E₀).toLinearMap

def capTest : C₀ →ₛₗ[starRingEnd ℂ] (F₀ →ₗ[ℂ] ℂ) where
  toFun a := (mixed a).comp res
  map_add' a b := by rw [map_add,LinearMap.add_comp]
  map_smul' z a := by rw [map_smulₛₗ,LinearMap.smul_comp]

theorem read_compact (a b : C₀) :
    capTest x d p a (extendClass x d p b) = Q₀ a b := by
  rw [SC04.actualCompactQ_definition]
  apply congrArg (mixed a)
  have hw := congrArg (fun f : C₀ →ₗ[ℂ] O₀ => f b) (SC08.zeroExtendH_forget_square x d n₀ h₀ 2)
  change res (ff ((E₀).toLinearMap b)) = _
  rw [SC08.actualCompactRelativeEquivalence_forward]
  k036_done hw

theorem filled_natural (a : R₀) : Fdeck (ff a) = ff (Rdeck a) := by
  obtain ⟨a,rfl⟩ := (Boundaries (V:=Vr) (dRel x d n₀ h₀) (dRel_sq x d n₀ h₀) 2).mkQ_surjective a
  rfl

theorem lift_eigen (a : ↥(Zc)) (ha : cp a.val = zeta x • a.val) :
    Fdeck (extendClass x d p (qc a)) = zeta x • extendClass x d p (qc a) := by
  have h := read_period x d p a
  rw [show Pc a = zeta x • a from Subtype.ext ha,map_smul] at h
  change Fdeck (ff (E₀ (qc a))) = zeta x • ff (E₀ (qc a))
  rw [filled_natural,← map_smul]
  exact congrArg ff h.symm

theorem lift_test
    (e : F₀ →ₗ[ℂ] α)
    (he : ∀ y, Fdeck y = zeta x • y → e y = 0 → y = 0)
    (g : α →ₗ[ℂ] ↥(Zc))
    (h : ∀ v, cp (g v).val = zeta x • (g v).val)
    (hg : ∀ v, v ≠ 0 → 0 < (Q₀ (qc (g v)) (qc (g v))).re)
    (y : F₀) (hy : Fdeck y = zeta x • y)
    (hz : ∀ v, (capTest x d p (qc (g v)) y).re = 0) :
    y = 0 := by
  apply prove_detect (V := ℂ) (capTest x d p) ((qc).comp g)
    ((extendClass x d p).comp ((qc).comp g)) _ Fdeck e (zeta x) he _ y hy hz
  · intro v hv
    change 0 < (capTest x d p (qc (g v)) (extendClass x d p (qc (g v)))).re
    rw [read_compact]
    exact hg v hv
  · intro v
    exact lift_eigen x d p _ (h v)

#print axioms extendClass
#print axioms capTest
#print axioms read_compact
#print axioms filled_natural
#print axioms lift_eigen
#print axioms lift_test
end Knot036.Membrane
end
