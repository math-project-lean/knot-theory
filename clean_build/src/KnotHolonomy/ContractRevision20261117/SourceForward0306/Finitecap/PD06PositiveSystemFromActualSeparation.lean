import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CofinalSignedCompactSystem
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06OriginalCompactCofinalHulls
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD05 PD04
variable {X : Type} [TopologicalSpace X]
def SeparatingNeighborhoods (n : ℕ) (F : Set X) : Prop :=
  ∀ K : Set X,IsCompact K → K ⊆ F → ∀ O : Set X,IsOpen O → K ⊆ O →
    ∃ T : Set X,IsCompact T ∧ T ⊆ F ∩ O ∧ K ⊆ T ∧ K ⊆ interior (Fᶜ ∪ T) ∧ allPointRestrictionInjective n T
theorem FourHull.compact_union [T2Space X] {a : X → OpenPartialHomeomorph X (V 4)} (C : FourHull a) : IsCompact C.carrier :=
  C.chosen.finite_toSet.isCompact_biUnion (fun i _ => C.compact i)
theorem separating_from_hulls [T2Space X] {a : X → OpenPartialHomeomorph X (V 4)} (ac : ∀ p,p ∈ (a p).source)
    {F : Set X} (h : ∀ K : Set X,IsCompact K → K ⊆ F → ∀ O : Set X,IsOpen O → K ⊆ O →
      ∃ C : FourHull a,K ⊆ interior (Fᶜ ∪ C.carrier) ∧ K ⊆ C.carrier ∧ C.carrier ⊆ F ∩ O) : SeparatingNeighborhoods 4 F := by
  intro K kc kf O op ko
  obtain ⟨C,inside,cover,sub⟩ := h K kc kf O op ko
  exact ⟨C.carrier,C.compact_union,sub,cover,inside,(C.signed ac).1⟩
theorem cofinalFromActualPositive {n : ℕ} {F : Set X} (o : ∀ p : X,supportH n ({p}:Set X))
    (z : supportH n F) (pos : positiveReadback n o z) (h : SeparatingNeighborhoods n F) :
    CofinalSignedHulls n F o := by
  intro K kc kf O op ko
  obtain ⟨T,tc,sub,cov,inside,sep⟩ := h K kc kf O op ko
  let tf := sub.trans inter_subset_left
  exact ⟨⟨T,tf,inside,cov,tc,sep,supportRestriction n tf z,restricted_positiveReadback n o tf pos⟩,sub.trans inter_subset_right⟩
#print axioms separating_from_hulls
#print axioms cofinalFromActualPositive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
