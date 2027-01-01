import P022HomologicalCoefficients

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

namespace P022Homological

universe u

section Classes

variable {R : Type u} [Ring R]

/-- The actual closed elements of a cochain degree. -/
abbrev cochainCycleSpace (K : CochainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :=
  LinearMap.ker (K.d n (n+1)).hom

def cochainCyclesToCategorical (K : CochainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    ModuleCat.of R (cochainCycleSpace K n) ⟶ K.cycles n :=
  K.liftCycles (ModuleCat.ofHom (cochainCycleSpace K n).subtype) (n+1)
    (by simp) (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      exact a.property)

@[simp] theorem cochainCyclesToCategorical_i
    (K : CochainComplex (ModuleCat.{u} R) ℕ) (n : ℕ) :
    cochainCyclesToCategorical K n ≫ K.iCycles n =
      ModuleCat.ofHom (cochainCycleSpace K n).subtype :=
  K.liftCycles_i _ _ _ _

/-- The cohomology class of an actual closed cochain, in the categorical
homology object used by the induced isomorphism. -/
def cochainClass (K : CochainComplex (ModuleCat.{u} R) ℕ) (n : ℕ)
    (a : K.X n) (ha : (K.d n (n+1)).hom a = 0) : K.homology n :=
  (K.homologyπ n).hom ((cochainCyclesToCategorical K n).hom ⟨a, ha⟩)

def cochainCycleMap {K L : CochainComplex (ModuleCat.{u} R) ℕ}
    (φ : K ⟶ L) (n : ℕ) : cochainCycleSpace K n →ₗ[R] cochainCycleSpace L n :=
  ((φ.f n).hom.comp (cochainCycleSpace K n).subtype).codRestrict _ (by
    intro a
    change (L.d n (n+1)).hom ((φ.f n).hom a.val) = 0
    have h := ConcreteCategory.congr_hom (φ.comm n (n+1)) a.val
    change (L.d n (n+1)).hom ((φ.f n).hom a.val) =
      (φ.f (n+1)).hom ((K.d n (n+1)).hom a.val) at h
    rw [h, a.property, map_zero])

theorem cochainCyclesToCategorical_natural
    {K L : CochainComplex (ModuleCat.{u} R) ℕ} (φ : K ⟶ L) (n : ℕ) :
    cochainCyclesToCategorical K n ≫ HomologicalComplex.cyclesMap φ n =
      ModuleCat.ofHom (cochainCycleMap φ n) ≫ cochainCyclesToCategorical L n := by
  rw [← cancel_mono (L.iCycles n)]
  rw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc,
    cochainCyclesToCategorical_i, Category.assoc, cochainCyclesToCategorical_i]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  rfl

theorem cochainClass_natural
    {K L : CochainComplex (ModuleCat.{u} R) ℕ} (φ : K ⟶ L) (n : ℕ)
    (a : K.X n) (ha : (K.d n (n+1)).hom a = 0) :
    (HomologicalComplex.homologyMap φ n).hom (cochainClass K n a ha) =
      cochainClass L n ((φ.f n).hom a)
        (cochainCycleMap φ n ⟨a, ha⟩).property := by
  have h : (cochainCyclesToCategorical K n ≫ K.homologyπ n) ≫
      HomologicalComplex.homologyMap φ n =
        (ModuleCat.ofHom (cochainCycleMap φ n) ≫
          cochainCyclesToCategorical L n) ≫ L.homologyπ n := by
    rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
      ← Category.assoc, cochainCyclesToCategorical_natural]
  exact ConcreteCategory.congr_hom h ⟨a, ha⟩

end Classes

section ConeClasses

variable {k : Type u} [Field k]
variable {C D : ChainComplex (ModuleCat.{u} k) ℕ}
variable (f : C ⟶ D) [QuasiIso f] (E : ModuleCat.{u} k)

/-- The inverse class is represented by precisely the ordinary cochain
read from the first component of the same explicit cone contraction. -/
theorem cohomologyIsoFromSplitCone_inverse_class (n : ℕ)
    (a : C.X n ⟶ E) (ha : C.d (n+1) n ≫ a = 0) :
    (cohomologyIsoFromSplitCone f E n).inv.hom
      (cochainClass (dualComplex C E) n a ha) =
      cochainClass (dualComplex D E) n (inverseCochainFromSplitCone f E n a)
        (inverseCochainFromSplitCone_closed f E n a ha) := by
  exact cochainClass_natural (dualMap (equivalenceFromSplitCone f).inv E) n a ha

variable (A : Type u) [CommRing A] [Module A E] [SMulCommClass k A E]

/-- The same inverse representative, now with the actual coefficient
scalar module structure (including A=ℂ on Hom_ℚ cochains). -/
theorem coefficientCohomologyIsoFromSplitCone_inverse_class (n : ℕ)
    (a : C.X n ⟶ E) (ha : C.d (n+1) n ≫ a = 0) :
    (coefficientCohomologyIsoFromSplitCone A E f n).inv.hom
      (cochainClass (coefficientDualComplex A E C) n a ha) =
      cochainClass (coefficientDualComplex A E D) n
        (inverseCochainFromSplitCone f E n a)
        (inverseCochainFromSplitCone_closed f E n a ha) := by
  exact cochainClass_natural
    (coefficientDualMap A E (equivalenceFromSplitCone f).inv) n a ha

end ConeClasses

end P022Homological
