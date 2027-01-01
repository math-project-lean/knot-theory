import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06FiniteCommonRefinement
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD05
variable {X : Type} [TopologicalSpace X] (n : ℕ) (F : Set X) (o : ∀ p : X,supportH n ({p}:Set X))
structure SignedHullAt (K : Set X) where
  C : Set X
  small : C ⊆ F
  inside : K ⊆ interior (Fᶜ ∪ C)
  covers : K ⊆ C
  compact : IsCompact C
  separates : allPointRestrictionInjective n C
  mu : supportH n C
  positive : positiveReadback n o mu
def CofinalSignedHulls : Prop :=
  ∀ K : Set X,IsCompact K → K ⊆ F → ∀ O : Set X,IsOpen O → K ⊆ O → ∃ H : SignedHullAt n F o K,H.C ⊆ O
variable {n F o}
namespace SignedHullAt
def restrict {K : Set X} (H : SignedHullAt n F o K) := supportRestriction n H.covers H.mu
theorem compare {K L : Set X} (k : IsCompact K) (kl : K ⊆ L) (H : SignedHullAt n F o K) (J : SignedHullAt n F o L)
    (h : CofinalSignedHulls n F o) : H.restrict = supportRestriction n kl J.restrict := by
  let O := interior (Fᶜ ∪ H.C) ∩ interior (Fᶜ ∪ J.C)
  obtain ⟨T,subO⟩ := h K k (H.covers.trans H.small) O (isOpen_interior.inter isOpen_interior) (fun q hq => ⟨H.inside hq,J.inside (kl hq)⟩)
  have th : T.C ⊆ H.C := fun q hq => (interior_subset (subO hq).1).resolve_left (fun no => no (T.small hq))
  have tj : T.C ⊆ J.C := fun q hq => (interior_subset (subO hq).2).resolve_left (fun no => no (T.small hq))
  exact (common_restriction n o T.covers th tj H.positive J.positive T.separates).trans
    (supportRestriction_comp n J.covers kl J.mu).symm
end SignedHullAt
#print axioms SignedHullAt.compare
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
