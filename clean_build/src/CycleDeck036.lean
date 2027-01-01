import SupportedDeck036
import DiagonalZero036
import SilentPhysicalNatural036
import CompactSector036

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
local notation "Zr" => SC08.zeroExtendRelative x d n₀ h₀
local notation "Pr" => SC22Deck.positiveRelativePullback x d n₀ h₀
local notation "U₀" => compactSector x d p
local notation "Zc" => Cycles (V:=Vc) (dCompact x d n₀ h₀) 2
local notation "Bc" => Boundaries (V:=Vc) (dCompact x d n₀ h₀) (dCompact_sq x d n₀ h₀) 2
local notation "α" => (Fin 2 → ℂ)
local notation "cp" => compactPull x d p 2
def pullCycle : ↥(Zc) →ₗ[ℂ] ↥(Zc) :=
  ((cp).comp (Zc).subtype).codRestrict _ fun a => by
    change dCompact x d n₀ h₀ 2 (cp a.val) = 0
    rw [pull_d,show dCompact x d n₀ h₀ 2 a.val = 0 from a.property,map_zero]

local notation "Pc" => pullCycle x d p
local notation "qc" => (show ↥(Zc) →ₗ[ℂ] C₀ from (Bc).mkQ)
local notation "qr" => (E₀).toLinearMap.comp qc

theorem periods (a : ↥(Zc)) : ((Pc)^n₀) a = a := by
  have hc (j : ℕ) : ((Pc ^ j) a).val = (cp ^ j) a.val := by
    induction j with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ j ih =>
      rw [pow_succ',pow_succ']
      exact congrArg (cp) ih
  exact Subtype.ext ((hc n₀).trans (pull_period x d p 2 _))

theorem read_period (a : ↥(Zc)) : qr (Pc a) = Rdeck (qr a) := by
  let zext : C₀ →ₗ[ℂ] R₀ := SC08.zeroExtendH x d n₀ h₀ 2
  have ez : (E₀).toLinearMap = zext := by k036_done SC08.actualCompactRelativeEquivalence_forward x d n₀ h₀ 2
  have h (b : ↥(Zc)) : qr b = zext (qc b) := DFunLike.congr_fun ez (qc b)
  rw [h,h]
  let qr' := (Boundaries (V:=Vr) (dRel x d n₀ h₀) (dRel_sq x d n₀ h₀) 2).mkQ
  let z : ↥(Cycles (V:=Vr) (dRel x d n₀ h₀) 2) :=
    cycleMap (dCompact x d n₀ h₀) (dRel x d n₀ h₀) (Zr)
      (SC08.zeroExtendRelative_chain x d n₀ h₀) 2 a
  let b : ↥(Cycles (V:=Vr) (dRel x d n₀ h₀) 2) :=
    ⟨Pr 2 z.val,by
      change dRel x d n₀ h₀ 2 (Pr 2 z.val) = 0
      rw [SC22Deck.positiveRelativePullback_d,
        show dRel x d n₀ h₀ 2 z.val = 0 from z.property,map_zero]⟩
  change qr' (cycleMap (dCompact x d n₀ h₀) (dRel x d n₀ h₀) (Zr)
      (SC08.zeroExtendRelative_chain x d n₀ h₀) 2 (Pc a)) = qr' b
  exact congrArg qr' (Subtype.ext (extend_pull x d p 2 a.val))

theorem fixed_class_zero (raw : ASDSetup.Raw.{uRaw36} d.disk n₀ x.omega)
    (hp : 0 < p) (a : ↥(Zc)) (ha : cp a.val = a.val) : qc a = 0 := by
  have h := read_period x d p a
  rw [show Pc a = a from Subtype.ext ha] at h
  exact (E₀).injective ((relative_fixed_zero x d p raw hp _ h.symm).trans (map_zero _).symm)

private theorem deck_of_pull {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (q : E →ₗ[ℂ] F)
    (D : F →ₗ[ℂ] F) (w : ℂ) (a b : E) (h : q b = D (q a)) (hb : b = w • a) :
    D (q a) = w • q a :=
  h.symm.trans ((congrArg q hb).trans (map_smul q w a))

theorem compact_lift (hz : zeta x ^ n₀ = 1) (h : compactConclusion x d p) :
    ∃ g : α →ₗ[ℂ] ↥(Zc),
      (∀ v, cp (g v).val = zeta x • (g v).val) ∧
      (∀ v, v ≠ 0 → 0 < (Q₀ (qc (g v)) (qc (g v))).re) ∧
      (∀ a : ↥(Zc), cp a.val = zeta x • a.val → ∃ v, qc (g v) = qc a) := by
  obtain ⟨⟨e⟩,hpos⟩ := h
  let f : α →ₗ[ℂ] R₀ := ((E₀).toLinearMap.comp (U₀).subtype).comp e.toLinearMap
  have hf (v) : Rdeck (f v) = zeta x • f v := (mem_compact x d p (e v).val).mp (e v).property
  have hq : Surjective (qr) := (E₀).surjective.comp (Bc).mkQ_surjective
  obtain ⟨g,hg,he⟩ := lift_sector qr hq (Pc) (Rdeck) n₀ h₀ (zeta x) hz (periods x d p)
    (read_period x d p) f hf
  have eq (v) : qc (g v) = (e v).val := (E₀).injective (hg v)
  refine ⟨g,(fun v => congrArg Subtype.val (he v)),?_,?_⟩
  · intro v hv
    rw [eq]
    refine hpos _ (e v).property ?_
    intro h
    exact hv (e.injective ((show e v = 0 from Subtype.ext h).trans (map_zero e).symm))
  intro a ha
  have hi : qc a ∈ U₀ := by
    apply (mem_compact x d p _).mpr
    have hp := read_period x d p a
    have heig : Pc a = zeta x • a := Subtype.ext ha
    k036_done deck_of_pull (qr) (Rdeck) (zeta x) a (Pc a) hp heig
  obtain ⟨v,hv⟩ := e.surjective ⟨qc a,hi⟩
  exact ⟨v,(eq v).trans (congrArg Subtype.val hv)⟩

#print axioms pullCycle
#print axioms periods
#print axioms read_period
#print axioms fixed_class_zero
#print axioms compact_lift
end Knot036.Membrane
end
