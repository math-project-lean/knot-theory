import IncomingEndGap
import OutgoingEndGap
import RelativePeriod036
import TrueSector036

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
local notation "Z₀" => (LinearMap.ker (T₀ - eta x • LinearMap.id))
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
local notation "Rspace" => (LinearMap.ker (Rdeck - zeta x • LinearMap.id))
local notation "E₀" => (show C₀ ≃ₗ[ℂ] R₀ from SC08.actualCompactRelativeEquivalence x d n₀ h₀ 2)
local notation "Q₀" => (show C₀ →ₛₗ[starRingEnd ℂ] (C₀ →ₗ[ℂ] ℂ) from SC04.actualCompactQ x d n₀ h₀)

def compactSector := (Rspace).comap (E₀).toLinearMap
local notation "U₀" => (compactSector x d p)

theorem mem_compact (a : C₀) :
    a ∈ U₀ ↔ Rdeck (E₀ a) = zeta x • (E₀ a) := by
  change (Rdeck (E₀ a) - zeta x • (E₀ a) = 0) ↔ _
  exact sub_eq_zero

def compactPeriod (raw : ASDSetup.Raw.{uRaw36} d.disk n₀ x.omega) : C₀ ≃ₗ[ℂ] Vcc :=
  (E₀).trans (relativePeriod x d p raw)

theorem compactPeriod_iff (raw : ASDSetup.Raw.{uRaw36} d.disk n₀ x.omega) (a : C₀) :
    a ∈ U₀ ↔ compactPeriod x d p raw a ∈ Z₀ := by
  refine (mem_compact x d p a).trans ?_
  change _ ↔ T₀ (compactPeriod x d p raw a) - eta x • compactPeriod x d p raw a = 0
  rw [sub_eq_zero]
  exact relativePeriod_iff x d p raw (E₀ a)

def compactPeriodSector (raw : ASDSetup.Raw.{uRaw36} d.disk n₀ x.omega) : ↥U₀ ≃ₗ[ℂ] ↥Z₀ := by
  let g := compactPeriod x d p raw
  let f : ↥U₀ →ₗ[ℂ] ↥Z₀ := (g.toLinearMap.comp (U₀).subtype).codRestrict _ fun a =>
    (compactPeriod_iff x d p raw a.val).mp a.property
  refine LinearEquiv.ofBijective f ⟨?_,?_⟩
  · intro a b h
    have he := congrArg (fun z : ↥Z₀ => z.val) h
    exact Subtype.ext (g.injective he)
  · intro y
    obtain ⟨a,ha⟩ := g.surjective y.val
    have h : g a ∈ Z₀ := ha.symm ▸ y.property
    exact ⟨⟨a,(compactPeriod_iff x d p raw a).mpr h⟩,Subtype.ext ha⟩

def compactConclusion : Prop :=
    Nonempty ((Fin 2 → ℂ) ≃ₗ[ℂ] ↥U₀) ∧
    ∀ a : C₀, a ∈ U₀ → a ≠ 0 → 0 < (Q₀ a a).re

theorem compact_from_sector (raw : ASDSetup.Raw.{uRaw36} d.disk n₀ x.omega) (hs : sectorConclusion x d p) :
    compactConclusion x d p := by
  obtain ⟨⟨e⟩,hneg⟩ := hs
  refine ⟨⟨e.trans (compactPeriodSector x d p raw).symm⟩,?_⟩
  intro a ha hne
  let f := compactPeriod x d p raw
  have hv : f a ∈ Z₀ := (compactPeriod_iff x d p raw a).mp ha
  have hv' := sub_eq_zero.mp (show T₀ (f a) - eta x • f a = 0 from hv)
  have hneq : f a ≠ 0 := by
    intro h
    exact hne (f.injective (h.trans (map_zero f).symm))
  have h := hneg _ hv' hneq
  rw [actual_compact_pair, relativePeriod_pair x d p raw,Complex.neg_re,Complex.re_ofReal_mul]
  exact neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) h)

theorem actual_compact_sector (I : SourceEndpointContracts.Task0306.Input)
    (hc : ∃ ell : ℕ, (n₀ : ℝ) * x.omega.val = (ell:ℝ))
    (raw : ASDSetup.Raw.{uRaw36} d.disk n₀ x.omega) :
    compactConclusion x d p :=
  compact_from_sector x d p raw (original_sector x d p I hc raw)

#print axioms compactSector
#print axioms mem_compact
#print axioms compactPeriod
#print axioms compactPeriod_iff
#print axioms compactPeriodSector
#print axioms compactConclusion
#print axioms compact_from_sector
#print axioms actual_compact_sector
end Knot036.Membrane
end
