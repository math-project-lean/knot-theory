import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC04BilinearBoundaryDescent
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC04NativeCycleTrace
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC04ConjugationForMixedDescent
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC04NormalizeConjugatePair
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC04
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 SC02 SC03

/-- The original outgoing orientation is negative relative to the native
positive trace. Its real sign is inserted only here, together with 1/n. -/
def originalMixedScale (n : ℕ) : ℂ := (((-1 : ℝ) / (n : ℝ) : ℝ) : ℂ)

theorem originalMixedScale_conj (n : ℕ) : star (originalMixedScale n) = originalMixedScale n := by
  exact Complex.conj_ofReal _

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "K" => OmegaC x d n hn
local notation "O" => OmegaO x d n hn
local notation "Dc" => dCompact x d n hn
local notation "Do" => dOrdinary x d n hn
local notation "Vc" => (fun j : ℕ => (K j : Type))
local notation "Vo" => (fun j : ℕ => (O j : Type))

local instance sc04Mix_cGroups : ∀ k, AddCommGroup (Vc k) := fun k => by
  letI : AddCommGroup (Vo k) := (O k).addCommGroup
  exact (K k).addCommGroup
local instance sc04Mix_cModules : ∀ k, Module ℂ (Vc k) := fun k => (K k).module
local instance sc04Mix_oGroups : ∀ k, AddCommGroup (Vo k) := fun k => (O k).addCommGroup
local instance sc04Mix_oModules : ∀ k, Module ℂ (Vo k) := fun k => (O k).module

local notation "Zc" => Cycles (V := Vc) Dc
local notation "Zo" => Cycles (V := Vo) Do
local notation "Bc" => Boundaries (V := Vc) Dc (dCompact_sq x d n hn)
local notation "Bo" => Boundaries (V := Vo) Do (ordinary_D_squared x d n hn)
local notation "HcX" => Hc x d n hn
local notation "HoX" => Ho x d n hn
local notation "T" => SupportedAtlasTraceData.Tplus (actualSC02 x d n hn)

def unbarredMixedOnQuotients (p : Fin 5) : HcX p.val →ₗ[ℂ] (HoX (4-p.val) →ₗ[ℂ] ℂ) :=
  bilinearBoundaryDescent (Bc p.val) (Bo (4-p.val)) (cycleWedgeTrace x d n hn p)
    (cycleWedgeTrace_left_boundary x d n hn p) (cycleWedgeTrace_right_boundary x d n hn p)

/-- The actual mixed pairing is conjugate-linear in the FIRST variable
and complex-linear in the second, on the actual closed/boundary quotients. -/
def actualMixedPairing (p : Fin 5) : HcX p.val →ₛₗ[starRingEnd ℂ] (HoX (4-p.val) →ₗ[ℂ] ℂ) :=
  normalizeConjugatePair (originalMixedScale n) (mixedCompactConjH x d n hn p.val)
    (unbarredMixedOnQuotients x d n hn p)

theorem actualMixedPairing_representatives (p : Fin 5) (a : Zc p.val) (b : Zo (4-p.val)) :
    actualMixedPairing x d n hn p ((Bc p.val).mkQ a) ((Bo (4-p.val)).mkQ b) =
    originalMixedScale n * T (compactWedge₄ x d n hn p (mixedCompactConjForm x d n hn p.val a.val) b.val) := rfl

theorem actualMixedPairing_first_antilinear (p : Fin 5) (z : ℂ) (a : HcX p.val) (b : HoX (4-p.val)) :
    actualMixedPairing x d n hn p (z • a) b = star z * actualMixedPairing x d n hn p a b := by
  exact congrArg (fun L : HoX (4-p.val) →ₗ[ℂ] ℂ => L b) (map_smulₛₗ (actualMixedPairing x d n hn p) z a)

theorem actualMixedPairing_second_linear (p : Fin 5) (z : ℂ) (a : HcX p.val) (b : HoX (4-p.val)) :
    actualMixedPairing x d n hn p a (z • b) = z * actualMixedPairing x d n hn p a b :=
  map_smul (actualMixedPairing x d n hn p a) z b

#print axioms actualMixedPairing_representatives
#print axioms actualMixedPairing_first_antilinear
#print axioms actualMixedPairing_second_linear
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC04
