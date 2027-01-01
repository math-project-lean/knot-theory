import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC04CompactQReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC04HermitianFromRepresentatives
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
local instance sc04QFinal_cGroups : ∀ k, AddCommGroup (Vc k) := fun k => by
  letI : AddCommGroup (Vo k) := (O k).addCommGroup
  exact (K k).addCommGroup
local instance sc04QFinal_cModules : ∀ k, Module ℂ (Vc k) := fun k => (K k).module
local instance sc04QFinal_oGroups : ∀ k, AddCommGroup (Vo k) := fun k => (O k).addCommGroup
local instance sc04QFinal_oModules : ∀ k, Module ℂ (Vo k) := fun k => (O k).module
local notation "Bc" => Boundaries (V := Vc) Dc (dCompact_sq x d n hn)
local notation "Bo" => Boundaries (V := Vo) Do (ordinary_D_squared x d n hn)
local notation "Zc" => Cycles (V := Vc) Dc
local notation "Zo" => Cycles (V := Vo) Do
local notation "HcX" => Hc x d n hn
local notation "HoX" => Ho x d n hn
local notation "T" => SupportedAtlasTraceData.Tplus (actualSC02 x d n hn)
local notation "Forget" => compactForgetH x d n hn
local notation "M" => actualMixedPairing x d n hn

theorem actualCompactQ_hermitian (a b : HcX 2) :
    actualCompactQ x d n hn b a = star (actualCompactQ x d n hn a b) := by
  let π : (Zc 2 : Type) → HcX 2 := (Bc 2).mkQ
  refine hermitian_from_representatives π (Submodule.Quotient.mk_surjective (Bc 2))
    (fun c e : HcX 2 => actualCompactQ x d n hn c e) ?_ a b
  intro aa bb
  let A : ℂ := T (actualCompactFirstMiddleWedge x d n hn aa.val.val bb.val.val aa.val.property)
  let B : ℂ := T (actualCompactFirstMiddleWedge x d n hn bb.val.val aa.val.val bb.val.property)
  have h : B = star A := actualCompactFirstMiddleTrace_hermitian x d n hn aa.val.val bb.val.val
    aa.val.property bb.val.property
  exact (actualCompactQ_representatives x d n hn bb aa).trans
    ((hermitian_real_scale (originalMixedScale n) A B (originalMixedScale_conj n) h).trans
      (congrArg (star : ℂ → ℂ) (actualCompactQ_representatives x d n hn aa bb).symm))

theorem actualForgetBoundary_witness (k : ℕ) (a : K (k+1))
    (h : ∃ c : K k, Dc k c = a) :
    ∃ c : O k, Do k c = a.val := by
  obtain ⟨c,rfl⟩ := h
  exact ⟨c.val,rfl⟩

#print axioms actualCompactQ_definition
#print axioms actualCompactQ_hermitian
#print axioms actualForgetBoundary_witness
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC04
