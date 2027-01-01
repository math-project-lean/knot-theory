import P040DG11CoefficientLocalization

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11.Coefficient

variable {R : Type} [Ring R] (M : ModuleCat R)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def supportMapPair (A : Set X) (B : Set Y) (f : C(X,Y))
    (h : MapsTo f Aᶜ Bᶜ) : PD05.supportPair A ⟶ PD05.supportPair B :=
  TopPair.ofSubsetMap (TopCat.ofHom f) h

def supportMap (k : ℕ) (A : Set X) (B : Set Y) (f : C(X,Y))
    (h : MapsTo f Aᶜ Bᶜ) : supportH M k A →ₗ[R] supportH M k B :=
  (TopPair.singularHomologyMap (supportMapPair A B f h) M k).hom

/-- A map avoiding the entire target support induces the zero map on the
original relative homology. The proof factors through the actual full pair. -/
theorem supportMap_zero_of_avoids (k : ℕ) (A : Set X) (B : Set Y) (f : C(X,Y))
    (h : MapsTo f Aᶜ Bᶜ) (avoid : ∀ x, f x ∉ B) (a : supportH M k A) :
    supportMap M k A B f h a = 0 := by
  let j : PD05.supportPair A ⟶ PD05.supportPair (∅ : Set X) := PD05.supportRestrictPair (Set.empty_subset A)
  let q : PD05.supportPair (∅ : Set X) ⟶ PD05.supportPair B :=
    supportMapPair ∅ B f (fun x _ => avoid x)
  have factor : j ≫ q = supportMapPair A B f h := by ext <;> rfl
  let H := TopPair.singularHomologyFunctor M k
  have e := H.map_comp j q
  rw [factor] at e
  have sub : Subsingleton (supportH M k (∅ : Set X)) := support_empty_subsingleton M k
  have zero : (H.map j).hom a = 0 := sub.elim _ _
  have ea := ConcreteCategory.congr_hom e a
  change supportMap M k A B f h a = (H.map q).hom ((H.map j).hom a) at ea
  rw [zero,map_zero] at ea
  exact ea

variable [T1Space X]

/-- Inclusion of an actual zero neighbourhood containing exactly the named
point of the finite zero set. No disjointness or orientation is invented. -/
def zeroNeighbourhoodPair (Z U : Set X) (z : U)
    (hit : ∀ y : U, y.val ∈ Z ↔ y = z) :
    PD05.supportPair ({z} : Set U) ⟶ PD05.supportPair Z :=
  supportMapPair {z} Z (singularSubspaceInclusion U) (by
    intro y hy hz
    exact hy ((hit y).mp hz))

def zeroNeighbourhoodPush (k : ℕ) (Z U : Set X) (z : U)
    (hit : ∀ y : U, y.val ∈ Z ↔ y = z) :
    supportH M k ({z} : Set U) →ₗ[R] supportH M k Z :=
  (TopPair.singularHomologyMap (zeroNeighbourhoodPair Z U z hit) M k).hom

/-- Every other point component of the actual neighbourhood inclusion is
zero. The source never meets that point, so the original relative map
factors through a zero homology group. -/
theorem zeroNeighbourhoodPush_other (k : ℕ) (Z U : Set X) (z : U)
    (hit : ∀ y : U, y.val ∈ Z ↔ y = z) (q : Z) (ne : q.val ≠ z.val)
    (a : supportH M k ({z} : Set U)) :
    supportRestriction M k (Set.singleton_subset_iff.mpr q.property)
      (zeroNeighbourhoodPush M k Z U z hit a) = 0 := by
  have avoid : ∀ y : U, y.val ∉ ({q.val} : Set X) := by
    intro y eq
    have hq : y.val = q.val := Set.mem_singleton_iff.mp eq
    have hz : y = z := (hit y).mp (hq.symm ▸ q.property)
    exact ne (hq.symm.trans (congrArg Subtype.val hz))
  let h : MapsTo (singularSubspaceInclusion U) ({z} : Set U)ᶜ ({q.val} : Set X)ᶜ :=
    fun y _ => avoid y
  let r := PD05.supportRestrictPair (Set.singleton_subset_iff.mpr q.property)
  have factor : zeroNeighbourhoodPair Z U z hit ≫ r =
      supportMapPair {z} {q.val} (singularSubspaceInclusion U) h := by
    ext <;> rfl
  let H := TopPair.singularHomologyFunctor M k
  have e := H.map_comp (zeroNeighbourhoodPair Z U z hit) r
  rw [factor] at e
  have ea := ConcreteCategory.congr_hom e a
  change supportMap M k {z} {q.val} (singularSubspaceInclusion U) h a =
    supportRestriction M k (Set.singleton_subset_iff.mpr q.property)
      (zeroNeighbourhoodPush M k Z U z hit a) at ea
  exact ea.symm.trans (supportMap_zero_of_avoids M k {z} {q.val}
    (singularSubspaceInclusion U) h avoid a)

/-- The point restriction of the actual neighbourhood map is precisely the
literal inclusion from the punctured neighbourhood into the punctured source. -/
theorem zeroNeighbourhoodPush_self (k : ℕ) (Z U : Set X) (z : U)
    (hit : ∀ y : U, y.val ∈ Z ↔ y = z)
    (a : supportH M k ({z} : Set U)) :
    supportRestriction M k (Set.singleton_subset_iff.mpr ((hit z).mpr rfl))
      (zeroNeighbourhoodPush M k Z U z hit a) =
      supportMap M k {z} {z.val} (singularSubspaceInclusion U)
        (by intro y hy hyz; exact hy (Subtype.ext (Set.mem_singleton_iff.mp hyz))) a := by
  let r := PD05.supportRestrictPair (Set.singleton_subset_iff.mpr ((hit z).mpr rfl))
  have factor : zeroNeighbourhoodPair Z U z hit ≫ r =
      supportMapPair {z} {z.val} (singularSubspaceInclusion U)
        (by intro y hy hyz; exact hy (Subtype.ext (Set.mem_singleton_iff.mp hyz))) := by
    ext <;> rfl
  let H := TopPair.singularHomologyFunctor M k
  have e := H.map_comp (zeroNeighbourhoodPair Z U z hit) r
  rw [factor] at e
  exact (ConcreteCategory.congr_hom e a).symm

/-- For a finite zero set, an actual neighbourhood inclusion is exactly its
canonical local contribution. This identifies the summands with actual maps
of pairs, and does not introduce an independent localization equation. -/
theorem zeroNeighbourhoodPush_eq_contribution (k : ℕ) (Z U : Set X)
    (fin : Z.Finite) [DecidableEq Z] (z : U)
    (hit : ∀ y : U, y.val ∈ Z ↔ y = z)
    (a : supportH M k ({z} : Set U)) :
    zeroNeighbourhoodPush M k Z U z hit a =
      finitePointContribution M k Z fin ⟨z.val,(hit z).mpr rfl⟩
        (supportMap M k {z} {z.val} (singularSubspaceInclusion U)
          (by intro y hy hyz; exact hy (Subtype.ext (Set.mem_singleton_iff.mp hyz))) a) := by
  classical
  apply (finiteSupportLocalization M k Z fin).injective
  rw [finitePointContribution_localization M]
  funext q
  by_cases e : q = (⟨z.val,(hit z).mpr rfl⟩ : Z)
  · subst q
    rw [Pi.single_eq_same]
    exact zeroNeighbourhoodPush_self M k Z U z hit a
  · rw [Pi.single_eq_of_ne e]
    apply zeroNeighbourhoodPush_other M k Z U z hit q
    intro h
    exact e (Subtype.ext h)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11.Coefficient
