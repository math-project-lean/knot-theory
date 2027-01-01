import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC04MixedStokesIdentity

set_option maxHeartbeats 8000000
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC04
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261114 ActualCapComplexLinearDifferential030
open SC01 SC02 SC03

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "K" => OmegaC x d n hn
local notation "O" => OmegaO x d n hn
local notation "Dc" => dCompact x d n hn
local notation "Do" => dOrdinary x d n hn
local notation "Vc" => (fun j : ℕ => (K j : Type))
local notation "Vo" => (fun j : ℕ => (O j : Type))

local instance cGroups : ∀ k, AddCommGroup (Vc k) := fun k => by
  letI : AddCommGroup (Vo k) := (O k).addCommGroup
  exact (K k).addCommGroup
local instance cModules : ∀ k, Module ℂ (Vc k) := fun k => (K k).module
local instance oGroups : ∀ k, AddCommGroup (Vo k) := fun k => (O k).addCommGroup
local instance oModules : ∀ k, Module ℂ (Vo k) := fun k => (O k).module

local notation "Zc" => Cycles (V := Vc) Dc
local notation "Zo" => Cycles (V := Vo) Do
local notation "Bc" => Boundaries (V := Vc) Dc (dCompact_sq x d n hn)
local notation "Bo" => Boundaries (V := Vo) Do (ordinary_D_squared x d n hn)
local notation "W" => compactWedgeTrace x d n hn

def cycleWedgeTrace (p : Fin 5) : (↥(Zc p.val)) →ₗ[ℂ] ((↥(Zo (4-p.val))) →ₗ[ℂ] ℂ) :=
  LinearMap.mk₂ ℂ (fun a b => W p a.val b.val)
    (by intro a b c; change W p (a.val+b.val) c.val = _; rw [map_add,LinearMap.add_apply])
    (by intro t a b; change W p (t • a.val) b.val = _; rw [map_smul,LinearMap.smul_apply])
    (by intro a b c; exact map_add (W p a.val) b.val c.val)
    (by intro t a b; exact map_smul (W p a.val) t b.val)

theorem cycleWedgeTrace_left_boundary (p : Fin 5) (a : Zc p.val) (ha : a ∈ Bc p.val)
    (b : Zo (4-p.val)) : cycleWedgeTrace x d n hn p a b = 0 := by
  fin_cases p
  · have hz : a = 0 := ha
    rw [hz,map_zero,LinearMap.zero_apply]
  · change ∃ c : K 0, dToCycles Dc (dCompact_sq x d n hn) 0 c = a at ha
    obtain ⟨c,rfl⟩ := ha
    exact nativeMixed_firstExact x d n hn (0 : Fin 4) c b.val b.property
  · change ∃ c : K 1, dToCycles Dc (dCompact_sq x d n hn) 1 c = a at ha
    obtain ⟨c,rfl⟩ := ha
    exact nativeMixed_firstExact x d n hn (1 : Fin 4) c b.val b.property
  · change ∃ c : K 2, dToCycles Dc (dCompact_sq x d n hn) 2 c = a at ha
    obtain ⟨c,rfl⟩ := ha
    exact nativeMixed_firstExact x d n hn (2 : Fin 4) c b.val b.property
  · change ∃ c : K 3, dToCycles Dc (dCompact_sq x d n hn) 3 c = a at ha
    obtain ⟨c,rfl⟩ := ha
    exact nativeMixed_firstExact x d n hn (3 : Fin 4) c b.val b.property

theorem cycleWedgeTrace_right_boundary (p : Fin 5) (b : Zo (4-p.val)) (hb : b ∈ Bo (4-p.val))
    (a : Zc p.val) : cycleWedgeTrace x d n hn p a b = 0 := by
  fin_cases p
  · change ∃ c : O 3, dToCycles Do (ordinary_D_squared x d n hn) 3 c = b at hb
    obtain ⟨c,rfl⟩ := hb
    exact nativeMixed_secondExact x d n hn (0 : Fin 4) a.val c a.property
  · change ∃ c : O 2, dToCycles Do (ordinary_D_squared x d n hn) 2 c = b at hb
    obtain ⟨c,rfl⟩ := hb
    exact nativeMixed_secondExact x d n hn (1 : Fin 4) a.val c a.property
  · change ∃ c : O 1, dToCycles Do (ordinary_D_squared x d n hn) 1 c = b at hb
    obtain ⟨c,rfl⟩ := hb
    exact nativeMixed_secondExact x d n hn (2 : Fin 4) a.val c a.property
  · change ∃ c : O 0, dToCycles Do (ordinary_D_squared x d n hn) 0 c = b at hb
    obtain ⟨c,rfl⟩ := hb
    exact nativeMixed_secondExact x d n hn (3 : Fin 4) a.val c a.property
  · have hz : b = 0 := hb
    rw [hz,map_zero]

#print axioms cycleWedgeTrace_left_boundary
#print axioms cycleWedgeTrace_right_boundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC04
