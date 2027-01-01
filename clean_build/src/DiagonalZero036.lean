import AddedCapsRead
import RetainedBackEnergy
import IncomingZone
import TargetMatch
import FlatTargetMatch036
import CochainOff036
import OrdinaryExtension036
import TopEval036
import PointMultiplicity036
import ClampedSeed036
import ActualCycle036
import RelativePeriod036
import ExactPole036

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


local notation "avg₀" => (MP02.physicalFourierAverage x d p 1)
local notation "mm₀" => (MP01Port.actualAdjacentMembrane x d p)

theorem avg_eq : avg₀ = (((p:ℂ)+1)⁻¹) • (∑ j ∈ Finset.range n₀, (T₀ ^ j)) := by
  change (((p:ℂ)+1)⁻¹) • (∑ j ∈ Finset.range n₀, (1:ℂ)⁻¹^j • (T₀ ^ j)) = _
  simp only [inv_one, one_pow,one_smul]

theorem avg_shift (v : Vcc) (j : ℕ) :
    avg₀ ((T₀ ^ j) v) = (T₀ ^ j) (avg₀ v) := by
  rw [avg_eq]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  apply congrArg (_ • ·)
  apply Finset.sum_congr rfl
  intro i _
  change ((T₀ ^ i * T₀ ^ j : Module.End ℂ Vcc) v) = ((T₀ ^ j * T₀ ^ i : Module.End ℂ Vcc) v)
  rw [← pow_add,← pow_add,add_comm i j]

theorem avg_membrane (hp : 0 < p) (j : Fin n₀) (hj : 0 < j.val) (i : Fin 2) :
    avg₀ (mm₀ j i) = 0 := by
  have h0 : avg₀ (mm₀ ⟨1,by omega⟩ i) = 0 := by
    have h := MP02.actual_first_fourier_sum x d p hp i 1 (one_pow _)
    refine h.trans ?_
    rw [Finset.sum_eq_zero,smul_zero]
    intro k _
    rw [inv_one,one_pow,sub_self,zero_smul]
  let r := j.val-1
  have hr : r < p := by dsimp [r]; omega
  have h1 : (T₀ ^ r) (mm₀ ⟨1,by omega⟩ i) = mm₀ j i := by
    have hx := MP02.actual_first_membrane_orbit x d p hp i r hr
    have he : (⟨r+1,by omega⟩ : Fin n₀) = j := Fin.ext (Nat.sub_add_cancel hj)
    rw [he] at hx
    exact hx
  rw [← h1,avg_shift,h0,map_zero]

theorem avg_all (hp : 0 < p) (v : Vcc) : avg₀ v = 0 := by
  let z := MP01Port.actualComplexAdjacentCoordinates x d p v
  rw [← MP01Port.actualCap_adjacent_expansion x d p v]
  rw [map_sum]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [map_sum]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [map_smul]
  by_cases hj : 0 < j.val
  · rw [avg_membrane x d p hp j hj,smul_zero]
  have he : j = ⟨0,h₀⟩ := Fin.ext (show j.val = 0 by omega)
  have hz : z.val ⟨0,h₀⟩ = (fun _ => (0:ℂ)) := z.property
  have hv : (z.val j) i = 0 := by rw [he,hz]
  exact (congrArg (fun t : ℂ => t • avg₀ (mm₀ j i)) hv).trans (zero_smul _ _)

theorem fixed_zero (hp : 0 < p) (v : Vcc) (hv : T₀ v = v) : v = 0 := by
  have hf (j : ℕ) : (T₀ ^ j) v = v := by
    induction j with
    | zero => rw [pow_zero]; rfl
    | succ j ih =>
      rw [pow_succ]
      change (T₀ ^ j) (T₀ v) = v
      rw [hv,ih]
  have hz := avg_all x d p hp v
  have hn : (p:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_pos p).ne'
  rw [avg_eq] at hz
  simpa only [LinearMap.smul_apply,LinearMap.sum_apply,hf,Finset.sum_const,Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_add,Nat.cast_one,smul_smul,inv_mul_cancel₀ hn, one_smul] using hz

theorem relative_fixed_zero (raw : ASDSetup.Raw.{uRaw36} d.disk n₀ x.omega)
    (hp : 0 < p) (a : R₀) (ha : Rdeck a = a) : a = 0 := by
  have e := relativePeriod_deck x d p raw a
  rw [ha] at e
  exact (relativePeriod x d p raw).injective ((fixed_zero x d p hp _ e).trans (map_zero _).symm)

#print axioms avg_eq
#print axioms avg_shift
#print axioms avg_membrane
#print axioms avg_all
#print axioms fixed_zero
#print axioms relative_fixed_zero
end Knot036.Membrane
end
