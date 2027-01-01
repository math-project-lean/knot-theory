import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05NativeSupportSigns
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
variable {X : Type} [TopologicalSpace X] (n : ℕ)
abbrev supportRestriction {K L : Set X} (h : L ⊆ K) := (supportRestrictH n h).hom

theorem supportRestriction_comp {A B C : Set X} (g : B ⊆ A) (f : C ⊆ B)
    (x : supportH n A) :
    supportRestriction n f (supportRestriction n g x) = supportRestriction n (f.trans g) x :=
  ConcreteCategory.congr_hom (supportRestrictH_comp n g f) x

def allPointRestrictionInjective (K : Set X) : Prop :=
  ∀ a b : supportH n K,
    (∀ p : K, supportRestriction n (singleton_subset_iff.mpr p.property) a =
      supportRestriction n (singleton_subset_iff.mpr p.property) b) → a = b

def positiveReadback (orientation : ∀ p : X, supportH n ({p} : Set X))
    {K : Set X} (a : supportH n K) : Prop :=
  ∀ p : K, supportRestriction n (singleton_subset_iff.mpr p.property) a = orientation p.val

theorem restricted_positiveReadback (orientation : ∀ p : X, supportH n ({p} : Set X))
    {K L : Set X} (h : L ⊆ K) {a : supportH n K} (ha : positiveReadback n orientation a) :
    positiveReadback n orientation (supportRestriction n h a) := by
  intro p
  exact (supportRestriction_comp n h (singleton_subset_iff.mpr p.property) a).trans
    (ha ⟨p.val,h p.property⟩)

theorem positiveReadback_agree_on_intersection (orientation : ∀ p : X, supportH n ({p} : Set X))
    (K L : Set X) (hinj : allPointRestrictionInjective n (K ∩ L))
    {a : supportH n K} {b : supportH n L}
    (ha : positiveReadback n orientation a) (hb : positiveReadback n orientation b) :
    supportRestriction n (Set.inter_subset_left (s:=K) (t:=L)) a =
      supportRestriction n (Set.inter_subset_right (s:=K) (t:=L)) b := by
  apply hinj
  intro p
  exact (restricted_positiveReadback n orientation Set.inter_subset_left ha p).trans
    (restricted_positiveReadback n orientation Set.inter_subset_right hb p).symm

theorem glued_positiveReadback (orientation : ∀ p : X, supportH n ({p} : Set X))
    (K L : Set X) {a : supportH n K} {b : supportH n L} {c : supportH n (K ∪ L)}
    (ha : positiveReadback n orientation a) (hb : positiveReadback n orientation b)
    (hK : supportRestriction n Set.subset_union_left c = a)
    (hL : supportRestriction n Set.subset_union_right c = b) :
    positiveReadback n orientation c := by
  intro p
  rcases p.property with hp|hp
  · exact (supportRestriction_comp n Set.subset_union_left (singleton_subset_iff.mpr hp) c).symm.trans
      ((congrArg (supportRestriction n (singleton_subset_iff.mpr hp)) hK).trans (ha ⟨p.val,hp⟩))
  · exact (supportRestriction_comp n Set.subset_union_right (singleton_subset_iff.mpr hp) c).symm.trans
      ((congrArg (supportRestriction n (singleton_subset_iff.mpr hp)) hL).trans (hb ⟨p.val,hp⟩))

#print axioms positiveReadback_agree_on_intersection
#print axioms glued_positiveReadback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
