import SilentPhysicalNatural036
import NaturalFrame036
import ReadTangent036
import AreaDomain036
import ChartOrtho036
import SilentSourceParallel036
import FlatActualModelRow036
import FilledPeriods036
import CompactSector036
import CycleDeck036
import FilledTesting036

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

local notation "Q₀" => (show C₀ →ₛₗ[starRingEnd ℂ] (C₀ →ₗ[ℂ] ℂ) from SC04.actualCompactQ x d n₀ h₀)

open Manifold Filter
open scoped ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapFullDiskTransition
open SourceActualCapInteriorModel SourceCapFilledDeckSmooth
open KnotHolonomy.ContractRevision20261114.SourceCapInteriorPositiveDeckHomeomorphism074
open KnotHolonomy.ContractRevision20261114.SourceCapFilledPositiveDeckHomeomorphism074
local notation "Pf" => SC22Deck.positiveFilledPullback x d n₀ h₀
local notation "Zc" => Cycles (V:=Vc) (dCompact x d n₀ h₀) 2
local notation "Bc" => Boundaries (V:=Vc) (dCompact x d n₀ h₀) (dCompact_sq x d n₀ h₀) 2
local notation "α" => (Fin 2 → ℂ)
local notation "cp" => compactPull x d p 2

local notation "Vf" => (fun k : ℕ => (OmegaF x d n₀ h₀ k : Type))
local notation "Vo" => (fun k : ℕ => (OmegaO x d n₀ h₀ k : Type))
local notation "F₀" => HF x d n₀ h₀ 2
local notation "dF" => dFilled x d n₀ h₀
local notation "dO" => dOrdinary x d n₀ h₀
local notation "Zf" => Cycles (V:=Vf) dF 2
local notation "Zo" => Cycles (V:=Vo) dO 2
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
local notation "Bf" => Boundaries (V:=Vf) dF (dFilled_sq x d n₀ h₀) 2
local notation "qc" => (show ↥(Zc) →ₗ[ℂ] C₀ from (Bc).mkQ)
local notation "qf" => (show ↥(Zf) →ₗ[ℂ] F₀ from (Bf).mkQ)
local notation "Fdeck" => (show F₀ →ₗ[ℂ] F₀ from P029Compatibility.absolutePositiveFormH x d n₀ h₀ 2)
local notation "rc" => filledInteriorRestriction x d n₀ h₀
local notation "wedge" => SC04.compactWedge₄ x d n₀ h₀ 2
local notation "ccj" => SC04.mixedCompactConjForm x d n₀ h₀ 2
local notation "trace" => (actualSC02 x d n₀ h₀).Tplus
local notation "scale" => SC04.originalMixedScale n₀

def formMixed (c : Vc 2) (a : Vf 2) : ℂ := scale * trace (wedge (ccj c) (rc 2 a))

theorem read_test (a : ↥(Zc)) (b : ↥(Zf)) :
    capTest x d p (qc a) (qf b) = formMixed x d p a.val b.val := by
  let bo : ↥(Zo) := cycleMap dF dO (rc) (filledInteriorRestriction_chain x d n₀ h₀) 2 b
  k036_done SC04.actualMixedPairing_representatives x d n₀ h₀ 2 a bo

theorem filled_eigen (b : ↥(Zf)) (ρ : ℂ) (h : Pf 2 b.val = ρ • b.val) :
    Fdeck (qf b) = ρ • (qf b) := by
  rw [← map_smul]
  let b' : ↥(Zf) := cycleMap dF dF (Pf) (SC22Deck.positiveFilledPullback_d x d n₀ h₀) 2 b
  exact congrArg qf (show b' = ρ • b from Subtype.ext h)

theorem primitive_two (b : ↥(Zf)) (h : qf b = 0) :
    ∃ a : Vf 1, dF 1 a = b.val := by
  have hb : b ∈ (Bf) := (Submodule.Quotient.mk_eq_zero _).mp h
  change ∃ a : Vf 1, dToCycles dF (dFilled_sq x d n₀ h₀) 1 a = b at hb
  obtain ⟨a,ha⟩ := hb
  exact ⟨a,congrArg Subtype.val ha⟩

variable (raw : ASDSetup.Raw.{uRaw36} d.disk (p+1) x.omega)

include raw in
theorem primitive_one (a : Vf 1) (ha : dF 1 a = 0) :
    ∃ u : Vf 0, dF 0 u = a := by
  let b : ↥(Cycles (V:=Vf) dF 1) := ⟨a,ha⟩
  let B := Boundaries (V:=Vf) dF (dFilled_sq x d n₀ h₀) 1
  have hb : b ∈ B := (Submodule.Quotient.mk_eq_zero _).mp (filled_one_zero x d p raw (B.mkQ b))
  change ∃ u : Vf 0, dToCycles dF (dFilled_sq x d n₀ h₀) 0 u = b at hb
  obtain ⟨u,hu⟩ := hb
  exact ⟨u,congrArg Subtype.val hu⟩

include raw in
theorem primitive_fixed (hp : 0 < p) (b : Vf 2) (hb : dF 2 b = 0) (hs : Pf 2 b = b) :
    ∃ a : Vf 1, dF 1 a = b := by
  let c : ↥(Zf) := ⟨b,hb⟩
  apply primitive_two x d p c
  apply readFilled_fixed x d p raw hp
  exact (filled_eigen x d p c 1 (hs.trans (one_smul _ b).symm)).trans (one_smul _ _)

include raw in
theorem primitive_character (hp : 0 < p)
    (g : α →ₗ[ℂ] ↥(Zc))
    (h : ∀ v, cp (g v).val = zeta x • (g v).val)
    (hg : ∀ v, v ≠ 0 → 0 < (Q₀ (qc (g v)) (qc (g v))).re)
    (b : Vf 2) (hb : dF 2 b = 0) (hs : Pf 2 b = zeta x • b)
    (hz : ∀ v, (formMixed x d p (g v).val b).re = 0) :
    ∃ a : Vf 1, dF 1 a = b := by
  let c : ↥(Zf) := ⟨b,hb⟩
  obtain ⟨e,he⟩ := readFilled_detect x d p raw hp (zeta x)
  apply primitive_two x d p c
  apply lift_test x d p e he g h hg (qf c) (filled_eigen x d p c _ hs)
  intro v
  rw [read_test]
  exact hz v

#print axioms formMixed
#print axioms read_test
#print axioms filled_eigen
#print axioms primitive_two
#print axioms primitive_one
#print axioms primitive_fixed
#print axioms primitive_character
end Knot036.Membrane
end
