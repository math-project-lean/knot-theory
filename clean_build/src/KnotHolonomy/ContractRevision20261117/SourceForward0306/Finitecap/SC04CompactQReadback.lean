import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC04ActualMixedPairing
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC04RightPrecomposition
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC04
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SC01 SC02 SC03

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "K" => OmegaC x d n hn
local notation "O" => OmegaO x d n hn
local notation "Dc" => dCompact x d n hn
local notation "Do" => dOrdinary x d n hn
local notation "Vc" => (fun j : ℕ => (K j : Type))
local notation "Vo" => (fun j : ℕ => (O j : Type))
local instance sc04Herm_cGroups : ∀ k, AddCommGroup (Vc k) := fun k => by
  letI : AddCommGroup (Vo k) := (O k).addCommGroup
  exact (K k).addCommGroup
local instance sc04Herm_cModules : ∀ k, Module ℂ (Vc k) := fun k => (K k).module
local instance sc04Herm_oGroups : ∀ k, AddCommGroup (Vo k) := fun k => (O k).addCommGroup
local instance sc04Herm_oModules : ∀ k, Module ℂ (Vo k) := fun k => (O k).module
local notation "Bc" => Boundaries (V := Vc) Dc (dCompact_sq x d n hn)
local notation "Bo" => Boundaries (V := Vo) Do (ordinary_D_squared x d n hn)
local notation "Zc" => Cycles (V := Vc) Dc
local notation "Zo" => Cycles (V := Vo) Do
local notation "HcX" => Hc x d n hn
local notation "HoX" => Ho x d n hn
local notation "T" => SupportedAtlasTraceData.Tplus (actualSC02 x d n hn)
local notation "Forget" => compactForgetH x d n hn
local notation "M" => actualMixedPairing x d n hn

def actualCompactQ : HcX 2 →ₛₗ[starRingEnd ℂ] (HcX 2 →ₗ[ℂ] ℂ) :=
  sesquiPrecomposeRight (M (2 : Fin 5)) (Forget 2)

theorem actualCompactQ_definition (a b : HcX 2) :
    actualCompactQ x d n hn a b = M (2 : Fin 5) a (Forget 2 b) := rfl

theorem actualCompactQ_representatives (a b : Zc 2) :
    actualCompactQ x d n hn ((Bc 2).mkQ a) ((Bc 2).mkQ b) =
      originalMixedScale n *
        T (actualCompactFirstMiddleWedge x d n hn a.val.val b.val.val a.val.property) := by
  let bb : Zo 2 := cycleMap (V := Vc) (W := Vo) Dc Do (fun j => (K j).subtype)
    (compactInclusion_chain x d n hn) 2 b
  let qa : HcX 2 := (Bc 2).mkQ a
  let qb : HcX 2 := (Bc 2).mkQ b
  have hJ : Forget 2 qb = (Bo 2).mkQ bb := compactForgetH_actual_cycle x d n hn 2 b
  exact (actualCompactQ_definition x d n hn qa qb).trans
    ((congrArg (fun u : HoX 2 => M (2 : Fin 5) qa u) hJ).trans
      ((actualMixedPairing_representatives x d n hn (2 : Fin 5) a bb).trans rfl))

#print axioms actualCompactQ_definition
#print axioms actualCompactQ_representatives
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC04
