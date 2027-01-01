import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC04ActualCompactHermitian
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 SC02 SC03 SC04

/-- Abstract operations are bound below to the exact original scalar
quotients. Supporting cycle readbacks use the literal quotient modules. -/
structure SC04CoreData (C O : ℕ → Type)
    [∀ k, AddCommGroup (C k)] [∀ k, Module ℂ (C k)]
    [∀ k, AddCommGroup (O k)] [∀ k, Module ℂ (O k)] where
  forget : ∀ k, C k →ₗ[ℂ] O k
  mixed : ∀ p : Fin 5, C p.val →ₛₗ[starRingEnd ℂ] (O (4-p.val) →ₗ[ℂ] ℂ)
  compactQ : C 2 →ₛₗ[starRingEnd ℂ] (C 2 →ₗ[ℂ] ℂ)
  compactQ_eq_mixed (a b : C 2) : compactQ a b = mixed (2 : Fin 5) a (forget 2 b)
  compactQ_hermitian (a b : C 2) : compactQ b a = star (compactQ a b)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "K" => OmegaC x d n hn
local notation "O" => OmegaO x d n hn
local notation "Dc" => dCompact x d n hn
local notation "Do" => dOrdinary x d n hn
local notation "Vc" => (fun j : ℕ => (K j : Type))
local notation "Vo" => (fun j : ℕ => (O j : Type))
local instance sc04Data_cGroups : ∀ k, AddCommGroup (Vc k) := fun k => by
  letI : AddCommGroup (Vo k) := (O k).addCommGroup
  exact (K k).addCommGroup
local instance sc04Data_cModules : ∀ k, Module ℂ (Vc k) := fun k => (K k).module
local instance sc04Data_oGroups : ∀ k, AddCommGroup (Vo k) := fun k => (O k).addCommGroup
local instance sc04Data_oModules : ∀ k, Module ℂ (Vo k) := fun k => (O k).module
local notation "Bc" => Boundaries (V := Vc) Dc (dCompact_sq x d n hn)
local notation "Bo" => Boundaries (V := Vo) Do (ordinary_D_squared x d n hn)
local notation "Zc" => Cycles (V := Vc) Dc
local notation "Zo" => Cycles (V := Vo) Do
local notation "HcX" => Hc x d n hn
local notation "HoX" => Ho x d n hn
local notation "T" => SupportedAtlasTraceData.Tplus (actualSC02 x d n hn)
local instance sc04Hereditary_cGroups : ∀ k, AddCommGroup (HcX k) := fun k => inferInstance
local instance sc04Hereditary_cModules : ∀ k, Module ℂ (HcX k) := fun k => inferInstance
local instance sc04Hereditary_oGroups : ∀ k, AddCommGroup (HoX k) := fun k => inferInstance
local instance sc04Hereditary_oModules : ∀ k, Module ℂ (HoX k) := fun k => inferInstance

abbrev SC04Data := SC04CoreData (Hc x d n hn) (Ho x d n hn)

def actualSC04 : SC04Data x d n hn where
  forget := compactForgetH x d n hn
  mixed := actualMixedPairing x d n hn
  compactQ := actualCompactQ x d n hn
  compactQ_eq_mixed := actualCompactQ_definition x d n hn
  compactQ_hermitian := actualCompactQ_hermitian x d n hn

theorem actualSC04_forget_on_cycles (k : ℕ) (a : Zc k) :
    (actualSC04 x d n hn).forget k ((Bc k).mkQ a) = (Bo k).mkQ
      (cycleMap (V := Vc) (W := Vo) Dc Do (fun j => (K j).subtype)
        (compactInclusion_chain x d n hn) k a) :=
  compactForgetH_actual_cycle x d n hn k a

theorem actualSC04_boundary_witness (k : ℕ) (a : K (k+1))
    (h : ∃ c : K k, Dc k c = a) : ∃ c : O k, Do k c = a.val :=
  actualForgetBoundary_witness x d n hn k a h

theorem actualSC04_mixed_on_cycles (p : Fin 5) (a : Zc p.val) (b : Zo (4-p.val)) :
    (actualSC04 x d n hn).mixed p ((Bc p.val).mkQ a) ((Bo (4-p.val)).mkQ b) =
      originalMixedScale n * T (compactWedge₄ x d n hn p (mixedCompactConjForm x d n hn p.val a.val) b.val) :=
  actualMixedPairing_representatives x d n hn p a b

#print axioms actualSC04_boundary_witness
#print axioms actualSC04_mixed_on_cycles
#print axioms actualSC04
end KnotHolonomy.ContractRevision20261117.SourceForward0306
