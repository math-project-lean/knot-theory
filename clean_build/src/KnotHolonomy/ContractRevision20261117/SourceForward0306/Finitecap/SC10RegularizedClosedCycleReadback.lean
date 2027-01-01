import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC10RegularizedRelativePair
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 410000
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 SC02 SC03 SC07 SC08 SC04
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

local notation "Vc" => (fun k : ℕ => (OmegaC x d n hn k : Type))
local instance sc10ReadcG : ∀ k, AddCommGroup (Vc k) := SC01.compactGroups x d n hn
local instance sc10ReadcM : ∀ k, Module ℂ (Vc k) := SC01.compactModules x d n hn
local notation "Vr" => (fun k : ℕ => (Erel x d n hn k : Type))
local instance sc10ReadrG : ∀ k, AddCommGroup (Vr k) := SC01.relativeGroups x d n hn
local instance sc10ReadrM : ∀ k, Module ℂ (Vr k) := SC01.relativeMods x d n hn
local notation "Vo" => (fun k : ℕ => (OmegaO x d n hn k : Type))
local instance sc10ReadoG : ∀ k, AddCommGroup (Vo k) := SC01.ordinaryGroups x d n hn
local instance sc10ReadoM : ∀ k, Module ℂ (Vo k) := SC01.ordinaryModules x d n hn
local notation "Vf" => (fun k : ℕ => (OmegaF x d n hn k : Type))
local instance sc10ReadfG : ∀ k, AddCommGroup (Vf k) := SC01.filledGroups x d n hn
local instance sc10ReadfM : ∀ k, Module ℂ (Vf k) := SC01.filledMods x d n hn


local instance sc10ReadCyRG (k : ℕ) : AddCommGroup ↥(Cycles (V:=Vr) (dRel x d n hn) k) :=
  (Cycles (V:=Vr) (dRel x d n hn) k).addCommGroup
local instance sc10ReadCyRM (k : ℕ) : Module ℂ ↥(Cycles (V:=Vr) (dRel x d n hn) k) :=
  (Cycles (V:=Vr) (dRel x d n hn) k).module
local instance sc10ReadHRG (k : ℕ) : AddCommGroup (HRel x d n hn k) := by
  change AddCommGroup (↥(Cycles (V:=Vr) (dRel x d n hn) k) ⧸ _)
  infer_instance
local instance sc10ReadHRM (k : ℕ) : Module ℂ (HRel x d n hn k) := by
  change Module ℂ (↥(Cycles (V:=Vr) (dRel x d n hn) k) ⧸ _)
  infer_instance



local notation "dr" => (dRel x d n hn)
local notation "df" => (dFilled x d n hn)
local notation "dc" => (dCompact x d n hn)
local notation "do_" => (dOrdinary x d n hn)
local notation "Br" => (Boundaries (V:=Vr) dr (dRel_sq x d n hn))
local notation "Bf" => (Boundaries (V:=Vf) df (dFilled_sq x d n hn))
local notation "Bc" => (Boundaries (V:=Vc) dc (dCompact_sq x d n hn))
local notation "Bo" => (Boundaries (V:=Vo) do_ (ordinary_D_squared x d n hn))
local notation "res" => (filledInteriorRestriction x d n hn)
local notation "r" => (regularizeCompact x d n hn)

/-- Read the regularized class pairing back on actual closed representatives.
The compact top form on the right is exactly SC04's first-conjugated one. -/
theorem regularizedRelativeMixed_on_cycles (p : Fin 5) (a : Cycles (V:=Vr) dr p.val)
    (b : Cycles (V:=Vf) df (4-p.val)) :
    regularizedRelativeMixed x d n hn p ((Br p.val).mkQ a) ((Bf (4-p.val)).mkQ b) =
    originalMixedScale n * (actualSC02 x d n hn).Tplus (compactWedge₄ x d n hn p
      (mixedCompactConjForm x d n hn p.val (r p.val a.val)) (res (4-p.val) b.val)) := by
  let ac := cycleMap (V:=Vr) (W:=Vc) dr dc r (regularizeCompact_chain x d n hn) p.val a
  let ob := cycleMap (V:=Vf) (W:=Vo) df do_ res (filledInteriorRestriction_chain x d n hn) (4-p.val) b
  have hb : ((sc07Data x d n hn).equivalence (4-p.val)) ((Bf (4-p.val)).mkQ b) =
      (Bo (4-p.val)).mkQ ob :=
    LinearMap.congr_fun ((sc07Data x d n hn).forward_exact (4-p.val)) ((Bf (4-p.val)).mkQ b)
  have hz := actualMixedPairing_representatives x d n hn p ac ob
  exact (congrArg (fun v : Ho x d n hn (4-p.val) =>
    actualMixedPairing x d n hn p ((Bc p.val).mkQ ac) v) hb).trans hz

#print axioms regularizedRelativeMixed_on_cycles
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC10
