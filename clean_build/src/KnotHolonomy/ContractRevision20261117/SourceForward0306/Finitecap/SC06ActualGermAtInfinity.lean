import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC05ActualSupportQuotient
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
open SC01 SC03 SC05
open KnotHolonomy.ContractRevision20261114 ActualCapInteriorProductForms075
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapInteriorModel
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "M" => ActualCapInterior x d n hn
local notation "O" => OmegaO x d n hn
local notation "WC" => OmegaC x d n hn
local instance gOrig (k : ℕ) : AddCommGroup (O k) := (O k).addCommGroup
local instance mOrig (k : ℕ) : Module ℂ (O k) := (O k).module
local notation "PJ" => piR x d n hn
local notation "S" => retainedSupport x d n hn
/-- Equality of two *actual smooth forms* at infinity, not a pullback
to one fixed collar slice. The compact set may depend on the lifts. -/
def sameGerm (k : ℕ) (a b : O k) : Prop :=
  ∃ K : Set M, IsCompact K ∧ ∀ p ∉ K, a.val p = b.val p
theorem actualQuotient_eq_iff_sameGerm (k : ℕ) (a b : O k) :
    PJ k a = PJ k b ↔ sameGerm x d n hn k a b := by
  letI := capInterior_t2Space x d n hn
  constructor
  · intro h
    have hcomp : a-b ∈ WC k := by
      rw [← projection_exact x d n hn k]
      change PJ k (a-b) = 0; rw [map_sub,h,sub_self]
    refine ⟨S k (a-b),hcomp,?_⟩
    intro p hp
    apply sub_eq_zero.mp
    by_contra hnz
    apply hp
    exact subset_closure (show (a-b).val p ≠ 0 from hnz)
  · rintro ⟨K,hK,he⟩
    have hinc : {p : M | (a-b).val p ≠ 0} ⊆ K := by
      intro p hp
      by_contra hf
      exact hp (show a.val p - b.val p = 0 from sub_eq_zero.mpr (he p hf))
    have hc : a-b ∈ WC k :=
      hK.of_isClosed_subset isClosed_closure (closure_minimal hinc hK.isClosed)
    have hp : PJ k (a-b) = 0 := by
      change a-b ∈ LinearMap.ker (PJ k)
      rw [projection_exact]; exact hc
    rw [map_sub] at hp
    exact sub_eq_zero.mp hp
#print axioms actualQuotient_eq_iff_sameGerm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
