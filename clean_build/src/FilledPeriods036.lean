import SilentPhysicalDeck036
import Coeval036
import FirstPeriod036
import ClockEntries036
import TensorClass036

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


open Manifold Filter
open scoped ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapFullDiskTransition
open SourceActualCapInteriorModel SourceCapFilledDeckSmooth
open KnotHolonomy.ContractRevision20261114.SourceCapInteriorPositiveDeckHomeomorphism074
open KnotHolonomy.ContractRevision20261114.SourceCapFilledPositiveDeckHomeomorphism074
local notation "α" => (Fin 2 → ℂ)

local notation "Vf" => (fun k : ℕ => (OmegaF x d n₀ h₀ k : Type))
local notation "Vo" => (fun k : ℕ => (OmegaO x d n₀ h₀ k : Type))
local notation "F₀" => HF x d n₀ h₀ 2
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
local notation "Fdeck" => (show F₀ →ₗ[ℂ] F₀ from P029Compatibility.absolutePositiveFormH x d n₀ h₀ 2)
open P022Homological
open scoped TensorProduct
local notation "Qch" => AD06.absoluteOrdinary x d n₀ h₀
local notation "Qab" => (↥((Qch).homology 2))
local notation "E₁" => (show Qab →ₗ[ℚ] Qab from (HomologicalComplex.homologyMap
  (P029Ordinary.absoluteOrdinaryPositiveChain x d n₀ h₀) 2).hom)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk (p+1) x.omega)
local notation "DR₁" => P029DeRham.absolute x d n₀ h₀ raw 1
local notation "DR₂" => P029DeRham.absolute x d n₀ h₀ raw 2

def readFilled : F₀ →ₗ[ℂ] (Vcc →ₗ[ℂ] ℂ) :=
  (extendPeriods x d p).toLinearMap.comp ((coeval Qch 1).comp (DR₂).toLinearMap)

theorem readFilled_injective : Function.Injective (readFilled x d p raw) :=
  (extendPeriods x d p).injective.comp ((coeval_injective Qch 1).comp (DR₂).injective)

theorem readFilled_eigen (ρ : ℂ) (y : F₀) (h : Fdeck y = ρ • y) (v : Vcc) :
    readFilled x d p raw y (T₀ v) = ρ * readFilled x d p raw y v := by
  apply extendPeriods_eigen x d p (coeval Qch 1 (DR₂ y)) ρ _ v
  intro a
  have hd : P029Ordinary.absoluteOrdinaryPositiveH x d n₀ h₀ 2 (DR₂ y) = ρ • (DR₂ y) := by
    have ht : DR₂ (Fdeck y) = P029Ordinary.absoluteOrdinaryPositiveH x d n₀ h₀ 2 (DR₂ y) := by
      k036_done P029Ordinary.absoluteH_positive x d n₀ h₀ raw 2 y
    rw [← ht,h]
    exact (DR₂).map_smul _ _
  have hh : coeval Qch 1 (P029Ordinary.absoluteOrdinaryPositiveH x d n₀ h₀ 2 (DR₂ y)) a =
      coeval Qch 1 (DR₂ y) (E₁ a) :=
    coeval_natural Qch 1 (P029Ordinary.absoluteOrdinaryPositiveChain x d n₀ h₀) _ _
  rw [← hh,hd,map_smul]
  rfl

include raw in
theorem readFilled_fixed (hp : 0 < p) (y : F₀) (h : Fdeck y = y) : y = 0 := by
  apply readFilled_injective x d p raw
  rw [map_zero]
  apply fixed_functional_zero x d p hp
  intro v
  simpa only [one_mul] using readFilled_eigen x d p raw 1 y (h.trans (one_smul _ _).symm) v

include raw in
theorem readFilled_detect (hp : 0 < p) (ρ : ℂ) :
    ∃ e : F₀ →ₗ[ℂ] α, ∀ y, Fdeck y = ρ • y → e y = 0 → y = 0 := by
  obtain ⟨c,hc⟩ := first_functional_periods x d p hp ρ
  let l := readFilled x d p raw
  let e : F₀ →ₗ[ℂ] α := {
    toFun := fun y i => l y (c i)
    map_add' := fun a b => funext fun i => DFunLike.congr_fun (l.map_add a b) (c i)
    map_smul' := fun z a => funext fun i => DFunLike.congr_fun (l.map_smul z a) (c i) }
  refine ⟨e,fun y hy h0 => ?_⟩
  apply readFilled_injective x d p raw
  rw [map_zero]
  exact hc (l y) (readFilled_eigen x d p raw ρ y hy) (fun i => congrFun h0 i)

include raw in
theorem filled_one_zero (a : HF x d n₀ h₀ 1) : a = 0 := by
  apply (DR₁).injective
  apply coeval_injective Qch 0
  apply LinearMap.ext
  intro v
  have hv : v = 0 := (first_hom_vanish x d p).elim v _
  rw [hv,map_zero,map_zero]

#print axioms readFilled
#print axioms readFilled_injective
#print axioms readFilled_eigen
#print axioms readFilled_fixed
#print axioms readFilled_detect
#print axioms filled_one_zero
end Knot036.Membrane
end
