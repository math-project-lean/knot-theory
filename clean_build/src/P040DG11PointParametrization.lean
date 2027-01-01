import P040DG11CoefficientContribution

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11.Coefficient
variable {R : Type} [Ring R] (M : ModuleCat R)
variable {W X : Type} [TopologicalSpace W] [TopologicalSpace X]

/-- An actual chart parametrization meeting the zero set at exactly its
center is a literal map of punctured pairs. -/
def pointParamPair (Z : Set X) (z : W) (i : C(W,X))
    (hit : ∀ w, i w ∈ Z ↔ w = z) :
    PD05.supportPair ({z} : Set W) ⟶ PD05.supportPair Z :=
  supportMapPair {z} Z i (by intro w hw hz; exact hw ((hit w).mp hz))

def pointParamPush (k : ℕ) (Z : Set X) (z : W) (i : C(W,X))
    (hit : ∀ w, i w ∈ Z ↔ w = z) :
    supportH M k ({z} : Set W) →ₗ[R] supportH M k Z :=
  (TopPair.singularHomologyMap (pointParamPair Z z i hit) M k).hom

def pointParamPuncture (Z : Set X) (z : W) (i : C(W,X))
    (hit : ∀ w, i w ∈ Z ↔ w = z) (p : Z) :
    MapsTo i ({z} : Set W)ᶜ ({p.val} : Set X)ᶜ := by
  intro w hw he
  have e : i w = p.val := Set.mem_singleton_iff.mp he
  exact hw ((hit w).mp (e.symm ▸ p.property))

theorem pointParamPush_component (k : ℕ) (Z : Set X) (z : W) (i : C(W,X))
    (hit : ∀ w, i w ∈ Z ↔ w = z) (p : Z)
    (a : supportH M k ({z} : Set W)) :
    supportRestriction M k (Set.singleton_subset_iff.mpr p.property)
      (pointParamPush M k Z z i hit a) =
      supportMap M k {z} {p.val} i (pointParamPuncture Z z i hit p) a := by
  let G := TopPair.singularHomologyFunctor M k
  have e : pointParamPair Z z i hit ≫
      PD05.supportRestrictPair (Set.singleton_subset_iff.mpr p.property) =
      supportMapPair {z} {p.val} i (pointParamPuncture Z z i hit p) := by ext <;> rfl
  exact (ConcreteCategory.congr_hom ((congrArg G.map e).symm.trans (G.map_comp _ _)) a).symm

theorem pointParamPush_other (k : ℕ) (Z : Set X) (z : W) (i : C(W,X))
    (hit : ∀ w, i w ∈ Z ↔ w = z) (p : Z) (ip : i z = p.val)
    (q : Z) (ne : q ≠ p) (a : supportH M k ({z} : Set W)) :
    supportRestriction M k (Set.singleton_subset_iff.mpr q.property)
      (pointParamPush M k Z z i hit a) = 0 := by
  rw [pointParamPush_component]
  apply supportMap_zero_of_avoids M k {z} {q.val} i
  intro w hq
  have e : i w = q.val := Set.mem_singleton_iff.mp hq
  have wz : w = z := (hit w).mp (e.symm ▸ q.property)
  exact ne (Subtype.ext (e.symm.trans ((congrArg i wz).trans ip)))

variable [T1Space X]

/-- Each actual positive chart ball gives exactly the corresponding finite
local summand, including all original pair maps and coefficients. -/
theorem pointParamPush_eq_contribution (k : ℕ) (Z : Set X) (fin : Z.Finite)
    [DecidableEq Z] (z : W) (i : C(W,X)) (hit : ∀ w, i w ∈ Z ↔ w = z)
    (p : Z) (ip : i z = p.val) (a : supportH M k ({z} : Set W)) :
    pointParamPush M k Z z i hit a =
      finitePointContribution M k Z fin p
        (supportMap M k {z} {p.val} i (pointParamPuncture Z z i hit p) a) := by
  classical
  apply (finiteSupportLocalization M k Z fin).injective
  rw [finitePointContribution_localization]
  funext q
  by_cases e : q = p
  · subst q
    rw [Pi.single_eq_same]
    exact pointParamPush_component M k Z z i hit p a
  · rw [Pi.single_eq_of_ne e]
    exact pointParamPush_other M k Z z i hit p ip q e a

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11.Coefficient
