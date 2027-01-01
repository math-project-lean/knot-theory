import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01ActualCompactQuotient
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC04
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261114 ActualCapComplexLinearDifferential030
open SC01 SC03

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "K" => OmegaC x d n hn
local notation "Dc" => dCompact x d n hn
local notation "Vc" => (fun j : ℕ => (K j : Type))
local notation "Vo" => (fun j : ℕ => (OmegaO x d n hn j : Type))
local instance sc04ConjGroups : ∀ k, AddCommGroup (Vc k) := fun k => by
  letI : AddCommGroup (Vo k) := (OmegaO x d n hn k).addCommGroup
  exact (K k).addCommGroup
local instance sc04ConjModules : ∀ k, Module ℂ (Vc k) := fun k => (K k).module
local notation "B" => Boundaries (V := Vc) Dc (dCompact_sq x d n hn)
local notation "Z" => Cycles (V := Vc) Dc
local notation "J" => retainedConj x d n hn

def mixedCompactConjForm (k : ℕ) (a : K k) : K k := by
  refine ⟨J k a.val,?_⟩
  change IsCompact (retainedSupport x d n hn k (J k a.val))
  rw [retainedConj_support]
  exact a.property

def mixedCompactConjLinear (k : ℕ) : ↥(K k) →ₛₗ[starRingEnd ℂ] ↥(K k) where
  toFun := mixedCompactConjForm x d n hn k
  map_add' a b := by
    apply Subtype.ext
    apply Subtype.ext
    funext p
    ext v
    change star (a.val.val p v + b.val.val p v) =
      star (a.val.val p v) + star (b.val.val p v)
    exact map_add (starRingEnd ℂ) _ _
  map_smul' c a := by
    apply Subtype.ext
    apply Subtype.ext
    funext p
    ext v
    change star (c * a.val.val p v) = star c * star (a.val.val p v)
    exact map_mul (starRingEnd ℂ) _ _

theorem mixedCompactConj_compactD (k : ℕ) (a : K k) :
    Dc k (mixedCompactConjLinear x d n hn k a) = mixedCompactConjLinear x d n hn (k+1) (Dc k a) := by
  apply Subtype.ext
  exact (actualSC03 x d n hn).conjugationD k a.val

def mixedCompactConjCycles (k : ℕ) : ↥(Z k) →ₛₗ[starRingEnd ℂ] ↥(Z k) :=
  ((mixedCompactConjLinear x d n hn k).comp (Z k).subtype).codRestrict (Z k) (fun a => by
    change Dc k (mixedCompactConjLinear x d n hn k a.val) = 0
    have ha : Dc k a.val = 0 := a.property
    rw [mixedCompactConj_compactD,ha,map_zero])

theorem mixedCompactConjCycles_preserves_boundaries (k : ℕ) :
    B k ≤ (B k).comap (mixedCompactConjCycles x d n hn k) := by
  cases k with
  | zero => exact bot_le
  | succ k =>
    intro a ha
    change ∃ b : K k, dToCycles Dc (dCompact_sq x d n hn) k b = a at ha
    rcases ha with ⟨b,rfl⟩
    change ∃ c : K k, dToCycles Dc (dCompact_sq x d n hn) k c =
      mixedCompactConjCycles x d n hn (k+1) (dToCycles Dc (dCompact_sq x d n hn) k b)
    exact ⟨mixedCompactConjLinear x d n hn k b, Subtype.ext (mixedCompactConj_compactD x d n hn k b)⟩

def mixedCompactConjH (k : ℕ) : Hc x d n hn k →ₛₗ[starRingEnd ℂ] Hc x d n hn k :=
  (B k).mapQ (B k) (mixedCompactConjCycles x d n hn k) (mixedCompactConjCycles_preserves_boundaries x d n hn k)

theorem mixedCompactConjH_readback (k : ℕ) (a : Z k) :
    mixedCompactConjH x d n hn k ((B k).mkQ a) =
      (B k).mkQ (mixedCompactConjCycles x d n hn k a) := rfl

#print axioms mixedCompactConjH_readback
#print axioms mixedCompactConjCycles_preserves_boundaries
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC04
