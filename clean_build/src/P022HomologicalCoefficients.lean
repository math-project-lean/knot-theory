import P022HomologicalConeEquiv

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

namespace P022Homological

universe u
variable {k : Type u} [Field k]
variable (A : Type u) [CommRing A] (E : ModuleCat.{u} k)
variable [Module A E] [SMulCommClass k A E]

/-- Precomposition is linear over the coefficient scalar ring as well as
over the chain scalar field. The carrier remains the original Hom_k. -/
def coefficientPrecompose {X Y : ModuleCat.{u} k} (g : X ⟶ Y) :
    (Y ⟶ E) →ₗ[A] (X ⟶ E) where
  toFun a := g ≫ a
  map_add' a b := by simp only [Preadditive.comp_add]
  map_smul' r a := by
    apply ModuleCat.hom_ext
    ext x
    rfl

/-- Original Hom_k cochains, carrying the pointwise A-module structure.
For k=ℚ and E=complexCoeff, take A=ℂ. -/
def coefficientDualComplex (C : ChainComplex (ModuleCat.{u} k) ℕ) :
    CochainComplex (ModuleCat.{u} A) ℕ where
  X n := ModuleCat.of A (C.X n ⟶ E)
  d i j := ModuleCat.ofHom (coefficientPrecompose A E (C.d j i))
  shape i j hij := by
    have hji : ¬ (ComplexShape.down ℕ).Rel j i := hij
    rw [C.shape j i hji]
    ext a x
    simp [coefficientPrecompose]
  d_comp_d' i j l _ _ := by
    ext a x
    change a.hom ((C.d j i).hom ((C.d l j).hom x)) = 0
    have h := ConcreteCategory.congr_hom (C.d_comp_d l j i) x
    change (C.d j i).hom ((C.d l j).hom x) = 0 at h
    rw [h, map_zero]

def coefficientDualMap {C D : ChainComplex (ModuleCat.{u} k) ℕ} (f : C ⟶ D) :
    coefficientDualComplex A E D ⟶ coefficientDualComplex A E C where
  f n := ModuleCat.ofHom (coefficientPrecompose A E (f.f n))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change a.hom ((f.f i).hom ((C.d j i).hom x)) =
      a.hom ((D.d j i).hom ((f.f j).hom x))
    exact congrArg a.hom (ConcreteCategory.congr_hom (f.comm j i) x).symm

@[simp] theorem coefficientDualMap_apply
    {C D : ChainComplex (ModuleCat.{u} k) ℕ} (f : C ⟶ D) (n : ℕ)
    (a : D.X n ⟶ E) :
    ((coefficientDualMap A E f).f n).hom a = f.f n ≫ a := rfl

@[simp] theorem coefficientDualMap_id (C : ChainComplex (ModuleCat.{u} k) ℕ) :
    coefficientDualMap A E (𝟙 C) = 𝟙 (coefficientDualComplex A E C) := by
  ext n a x
  rfl

@[simp] theorem coefficientDualMap_comp
    {C D F : ChainComplex (ModuleCat.{u} k) ℕ} (f : C ⟶ D) (g : D ⟶ F) :
    coefficientDualMap A E (f ≫ g) =
      coefficientDualMap A E g ≫ coefficientDualMap A E f := by
  ext n a x
  rfl

def coefficientDualHomotopy {C D : ChainComplex (ModuleCat.{u} k) ℕ}
    {f g : C ⟶ D} (H : Homotopy f g) :
    Homotopy (coefficientDualMap A E f) (coefficientDualMap A E g) where
  hom i j := ModuleCat.ofHom (coefficientPrecompose A E (H.hom j i))
  zero i j h := by
    rw [H.zero j i h]
    ext a x
    simp [coefficientPrecompose]
  comm n := by
    cases n with
    | zero =>
        rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_zero_cochainComplex]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        have he := H.comm 0
        rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex] at he
        simp only [zero_add] at he
        have hx := ConcreteCategory.congr_hom he x
        change (f.f 0).hom x = (D.d 1 0).hom ((H.hom 0 1).hom x) + (g.f 0).hom x at hx
        change a.hom ((f.f 0).hom x) =
          a.hom ((D.d 1 0).hom ((H.hom 0 1).hom x)) + 0 + a.hom ((g.f 0).hom x)
        rw [hx, map_add, add_zero]
    | succ n =>
        rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_succ_cochainComplex]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        have he := H.comm (n+1)
        rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at he
        have hx := ConcreteCategory.congr_hom he x
        change (f.f (n+1)).hom x =
          (H.hom n (n+1)).hom ((C.d (n+1) n).hom x) +
          (D.d (n+2) (n+1)).hom ((H.hom (n+1) (n+2)).hom x) +
          (g.f (n+1)).hom x at hx
        change a.hom ((f.f (n+1)).hom x) =
          a.hom ((D.d (n+2) (n+1)).hom ((H.hom (n+1) (n+2)).hom x)) +
          a.hom ((H.hom n (n+1)).hom ((C.d (n+1) n).hom x)) +
          a.hom ((g.f (n+1)).hom x)
        rw [hx, map_add, map_add]
        abel

def coefficientDualHomotopyEquiv {C D : ChainComplex (ModuleCat.{u} k) ℕ}
    (e : HomotopyEquiv C D) :
    HomotopyEquiv (coefficientDualComplex A E D) (coefficientDualComplex A E C) where
  hom := coefficientDualMap A E e.hom
  inv := coefficientDualMap A E e.inv
  homotopyHomInvId := by
    simpa only [coefficientDualMap_comp, coefficientDualMap_id]
      using coefficientDualHomotopy A E e.homotopyInvHomId
  homotopyInvHomId := by
    simpa only [coefficientDualMap_comp, coefficientDualMap_id]
      using coefficientDualHomotopy A E e.homotopyHomInvId

/-- A-linearity is retained on the original Hom_k cochains; both inverse
and homotopies are supplied by the same explicit split mapping cone. -/
def coefficientCohomologyIsoFromSplitCone
    {C D : ChainComplex (ModuleCat.{u} k) ℕ}
    (f : C ⟶ D) [QuasiIso f] (n : ℕ) :
    (coefficientDualComplex A E D).homology n ≅
      (coefficientDualComplex A E C).homology n :=
  (coefficientDualHomotopyEquiv A E (equivalenceFromSplitCone f)).toHomologyIso n

@[simp] theorem coefficientCohomologyIsoFromSplitCone_hom
    {C D : ChainComplex (ModuleCat.{u} k) ℕ}
    (f : C ⟶ D) [QuasiIso f] (n : ℕ) :
    (coefficientCohomologyIsoFromSplitCone A E f n).hom =
      HomologicalComplex.homologyMap (coefficientDualMap A E f) n := rfl

@[simp] theorem coefficientCohomologyIsoFromSplitCone_inv
    {C D : ChainComplex (ModuleCat.{u} k) ℕ}
    (f : C ⟶ D) [QuasiIso f] (n : ℕ) :
    (coefficientCohomologyIsoFromSplitCone A E f n).inv =
      HomologicalComplex.homologyMap
        (coefficientDualMap A E (equivalenceFromSplitCone f).inv) n := rfl

end P022Homological
