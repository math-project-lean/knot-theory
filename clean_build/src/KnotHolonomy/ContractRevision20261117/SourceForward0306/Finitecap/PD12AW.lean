import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD12Coefficients

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD12
open CurrentCoefficients

/- Rechecked against canonical DG01CompatibleRelativeCap; proof source: DG08CurrentComplexAWReadback.lean. -/
open DG01 DG01.RationalCap
open KnotHolonomy.Geometry.SurfaceHomology

private abbrev τ (X : TopCat.{0}) (k : ℕ) := (actualTensorChainNatIso.app X).hom.f k
private abbrev τi (X : TopCat.{0}) (k : ℕ) := (actualTensorChainNatIso.app X).inv.f k

def extendRationalCochain (X : TopCat.{0}) (p : ℕ)
    (A : (awQChains X).X p ⟶ rationalCoefficient.{0}) :
    (actualComplexChains.obj X).X p ⟶ complexCoefficient :=
  τi X p ≫ complexify.map A ≫ complexUnitIso.hom

@[reassoc] theorem extendRationalCochain_compare (X : TopCat.{0}) (p : ℕ)
    (A : (awQChains X).X p ⟶ rationalCoefficient.{0}) :
    τ X p ≫ extendRationalCochain X p A = complexify.map A ≫ complexUnitIso.hom := by
  have h : τ X p ≫ τi X p = 𝟙 _ :=
    congrArg (fun f => HomologicalComplex.Hom.f f p) (actualTensorChainNatIso.app X).hom_inv_id
  unfold extendRationalCochain
  rw [←Category.assoc (τ X p),h,Category.id_comp]

/-- The complex native AW operation on the same first/back restricted
simplices as the qualified rational native chain model. -/
def actualComplexAWChains (X : TopCat.{0}) (p q : ℕ)
    (A : (actualComplexChains.obj X).X p ⟶ complexCoefficient) :
    (actualComplexChains.obj X).X (p+q) ⟶ (actualComplexChains.obj X).X q :=
  let S := TopCat.toSSet.obj X
  Sigma.desc (fun s : simplex X (p+q) =>
    S.ιChainComplex (R:=complexCoefficient) (awFaces X p q s).1 ≫
      A ≫ S.ιChainComplex (R:=complexCoefficient) (awFaces X p q s).2)

@[reassoc] theorem actualComplexAWChains_simplex (X : TopCat.{0}) (p q : ℕ)
    (A : (actualComplexChains.obj X).X p ⟶ complexCoefficient)
    (s : simplex X (p+q)) :
    (TopCat.toSSet.obj X).ιChainComplex (R:=complexCoefficient) s ≫ actualComplexAWChains X p q A =
    (TopCat.toSSet.obj X).ιChainComplex (R:=complexCoefficient) (awFaces X p q s).1 ≫
      A ≫ (TopCat.toSSet.obj X).ιChainComplex (R:=complexCoefficient) (awFaces X p q s).2 := by
  simp [actualComplexAWChains,SSet.ιChainComplex]

/-- Scalar extension commutes with the actual Alexander–Whitney chain
map for the original front/back faces, not just at the level of ranks. -/
theorem actualTensor_AW (X : TopCat.{0}) (p q : ℕ)
    (A : (awQChains X).X p ⟶ rationalCoefficient.{0}) :
    τ X (p+q) ≫ actualComplexAWChains X p q (extendRationalCochain X p A) =
      complexify.map (rationalAWChains X p q A) ≫ τ X q := by
  let S := TopCat.toSSet.obj X
  let e := tensorSimplexDegree S rationalCoefficient.{0} (p+q)
  apply (cancel_epi e.hom).mp
  apply S.chainComplex_hom_ext
  intro s
  simp only [←Category.assoc]
  change ((S.ιChainComplex s ≫ e.hom) ≫ τ X (p+q)) ≫ _ =
    ((S.ιChainComplex s ≫ e.hom) ≫ complexify.map (rationalAWChains X p q A)) ≫ _
  unfold e
  rw [tensorSimplexDegree_inclusion,actualTensorChainNatIso_simplex,Category.assoc,
    actualComplexAWChains_simplex]
  rw [←Functor.map_comp,rationalAWChains_onSimplex,Functor.map_comp,Functor.map_comp]
  simp only [Category.assoc]
  rw [actualTensorChainNatIso_simplex]
  have hp : complexUnitIso.hom ≫
      S.ιChainComplex (R:=complexCoefficient) (awFaces X p q s).1 ≫ extendRationalCochain X p A =
    complexify.map (S.ιChainComplex (R:=rationalCoefficient.{0}) (awFaces X p q s).1) ≫
      complexify.map A ≫ complexUnitIso.hom := by
    rw [←Category.assoc,←actualTensorChainNatIso_simplex,Category.assoc,extendRationalCochain_compare]
  simpa only [Category.assoc] using congrArg
    (fun f : complexify.obj rationalCoefficient.{0} ⟶ complexCoefficient =>
      f ≫ S.ιChainComplex (R:=complexCoefficient) (awFaces X p q s).2) hp

#print axioms actualTensor_AW

/- Rechecked against canonical DG01CompatibleRelativeCap; proof source: DG08ActualComplexRelativeAW.lean. -/
open DG01 DG01.RationalCap

abbrev complexPair (P : TopPair.{0}) := TopPair.toSSetPair.obj P
abbrev complexPairChains (P : TopPair.{0}) := (complexPair P).chainComplex ccCoeff
abbrev complexPairπ (P : TopPair.{0}) (k : ℕ) := ((complexPair P).chainComplexπ ccCoeff).f k
abbrev cPush {X Y : TopCat.{0}} (f : X ⟶ Y) := SSet.chainComplexMap (TopCat.toSSet.map f) ccCoeff

@[reassoc] private theorem cPush_generator {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) (s : simplex X n) :
    (TopCat.toSSet.obj X).ιChainComplex (R:=ccCoeff) s ≫ (cPush f).f n =
      (TopCat.toSSet.obj Y).ιChainComplex (R:=ccCoeff) (pushSimplex f n s) :=
  SSet.ι_chainComplexMap_f _ _ _ ccCoeff s

private theorem actualComplexAWChains_natural {X Y : TopCat.{0}} (f : X ⟶ Y) (p q : ℕ)
    (A : (actualComplexChains.obj Y).X p ⟶ complexCoefficient) :
    (cPush f).f (p+q) ≫ actualComplexAWChains Y p q A =
      actualComplexAWChains X p q ((cPush f).f p ≫ A) ≫ (cPush f).f q := by
  apply (TopCat.toSSet.obj X).chainComplex_hom_ext
  intro s
  erw [cPush_generator_assoc,actualComplexAWChains_simplex,actualComplexAWChains_simplex_assoc,awFaces_push]
  simp only [Category.assoc,cPush_generator,cPush_generator_assoc]

private theorem actualComplexAWChains_zero (X : TopCat.{0}) (p q : ℕ) :
    actualComplexAWChains X p q 0 = 0 := by
  apply (TopCat.toSSet.obj X).chainComplex_hom_ext
  intro s
  rw [actualComplexAWChains_simplex]
  simp

private theorem complexRelativeAW_zero_support (P : TopPair.{0}) (p q : ℕ)
    (A : (complexPairChains P).X p ⟶ ccCoeff) :
    (cPush P.hom).f (p+q) ≫ actualComplexAWChains P.right p q (complexPairπ P p ≫ A) = 0 := by
  erw [actualComplexAWChains_natural,←Category.assoc ((cPush P.hom).f p)]
  have h : (cPush P.hom).f p ≫ complexPairπ P p = 0 :=
    (complexPair P).chainComplex_condition_f ccCoeff p
  rw [h,zero_comp,actualComplexAWChains_zero,zero_comp]

/-- Actual ℂ-valued relative Alexander–Whitney cap on the literal pair
quotient, with the native support-annihilation proof. -/
def complexRelativeAWChains (P : TopPair.{0}) (p q : ℕ)
    (A : (complexPairChains P).X p ⟶ ccCoeff) :
    (complexPairChains P).X (p+q) ⟶ (actualComplexChains.obj P.right).X q :=
  CokernelCofork.IsColimit.desc' ((complexPair P).isColimitCokernelCoforkChainComplexX ccCoeff (p+q))
    (actualComplexAWChains P.right p q (complexPairπ P p ≫ A))
    (complexRelativeAW_zero_support P p q A) |>.val

@[reassoc (attr := simp)]
theorem complexRelativeAWChains_π (P : TopPair.{0}) (p q : ℕ)
    (A : (complexPairChains P).X p ⟶ ccCoeff) :
    complexPairπ P (p+q) ≫ complexRelativeAWChains P p q A =
      actualComplexAWChains P.right p q (complexPairπ P p ≫ A) :=
  CokernelCofork.IsColimit.desc' ((complexPair P).isColimitCokernelCoforkChainComplexX ccCoeff (p+q))
    (actualComplexAWChains P.right p q (complexPairπ P p ≫ A))
    (complexRelativeAW_zero_support P p q A) |>.property

#print axioms complexRelativeAWChains_π

/- Rechecked against canonical DG01CompatibleRelativeCap; proof source: DG08CurrentRelativeAWTensor.lean. -/
open DG01 DG01.RationalCap

private abbrev τR (P : TopPair.{0}) (k : ℕ) := (tensorPairChainIso (complexPair P)).hom.f k

def extendRelativeRationalCochain (P : TopPair.{0}) (p : ℕ)
    (A : ((complexPair P).chainComplex rqCoeff).X p ⟶ rqCoeff) :
    (complexPairChains P).X p ⟶ ccCoeff :=
  (tensorPairChainIso (complexPair P)).inv.f p ≫ complexify.map A ≫ complexUnitIso.hom

theorem extendRelativeRationalCochain_comparison (P : TopPair.{0}) (p : ℕ)
    (A : ((complexPair P).chainComplex rqCoeff).X p ⟶ rqCoeff) :
    τR P p ≫ extendRelativeRationalCochain P p A = complexify.map A ≫ complexUnitIso.hom := by
  have h : τR P p ≫ (tensorPairChainIso (complexPair P)).inv.f p = 𝟙 _ :=
    congrArg (fun F => HomologicalComplex.Hom.f F p) (tensorPairChainIso (complexPair P)).hom_inv_id
  unfold extendRelativeRationalCochain
  rw [←Category.assoc (τR P p),h,Category.id_comp]

theorem tensorPairDegree_π (P : TopPair.{0}) (k : ℕ) :
    complexify.map (pairπ P k) ≫ τR P k = τ P.right k ≫ complexPairπ P k :=
  congrArg (fun F => HomologicalComplex.Hom.f F k) (tensorPairChainIso_π (complexPair P))

/-- The relative-to-ordinary cochain restriction uses the literal
projection of the pair, before cap and scalar extension. -/
theorem extendRelativeRationalCochain_π (P : TopPair.{0}) (p : ℕ)
    (A : ((complexPair P).chainComplex rqCoeff).X p ⟶ rqCoeff) :
    complexPairπ P p ≫ extendRelativeRationalCochain P p A =
      extendRationalCochain P.right p (pairπ P p ≫ A) := by
  apply (cancel_epi (τ P.right p)).mp
  calc
    _ = (τ P.right p ≫ complexPairπ P p) ≫ extendRelativeRationalCochain P p A := by
      rw [Category.assoc]
    _ = complexify.map (pairπ P p) ≫ (τR P p ≫ extendRelativeRationalCochain P p A) := by
      rw [←tensorPairDegree_π,Category.assoc]
    _ = _ := by
      rw [extendRelativeRationalCochain_comparison,extendRationalCochain_compare,Functor.map_comp,Category.assoc]

/-- Same relative pair, same original front/back faces, same cap
convention: extension commutes already on the actual native quotient. -/
theorem actualTensor_relativeAW (P : TopPair.{0}) (p q : ℕ)
    (A : ((complexPair P).chainComplex rqCoeff).X p ⟶ rqCoeff) :
    τR P (p+q) ≫ complexRelativeAWChains P p q (extendRelativeRationalCochain P p A) =
      complexify.map (relativeAWChains P p q A) ≫ τ P.right q := by
  let X := complexPair P
  have hE : Epi (complexify.map (pairπ P (p+q))) := inferInstance
  apply (cancel_epi (complexify.map (pairπ P (p+q)))).mp
  calc
    _ = τ P.right (p+q) ≫ actualComplexAWChains P.right p q
          (complexPairπ P p ≫ extendRelativeRationalCochain P p A) := by
      rw [←Category.assoc,tensorPairDegree_π,Category.assoc,complexRelativeAWChains_π]
    _ = complexify.map (rationalAWChains P.right p q (pairπ P p ≫ A)) ≫ τ P.right q := by
      rw [extendRelativeRationalCochain_π,actualTensor_AW]
    _ = _ := by rw [←relativeAWChains_π,Functor.map_comp,Category.assoc]

#print axioms extendRelativeRationalCochain_π
#print axioms actualTensor_relativeAW

/- Rechecked against canonical DG01CompatibleRelativeCap; proof source: DG08CurrentCupTensor.lean. -/
open DG01 DG01.RationalCap
open KnotHolonomy.Geometry.SurfaceHomology

/-- Exact cochain cup on the actual native simplex chain object, with the
front/back ordering of the retained Alexander–Whitney formula. -/
theorem actualTensor_cup (X : TopCat.{0}) (p q : ℕ)
    (A : (awQChains X).X p ⟶ rationalCoefficient.{0}) (B : (awQChains X).X q ⟶ rationalCoefficient.{0}) :
    (actualTensorChainNatIso.app X).hom.f (p+q) ≫
      (actualComplexAWChains X p q (extendRationalCochain X p A) ≫ extendRationalCochain X q B) =
    complexify.map (rationalAWChains X p q A ≫ B) ≫ complexUnitIso.hom := by
  let f := complexify.map (rationalAWChains X p q A)
  let g := complexify.map B
  let t := (actualTensorChainNatIso.app X).hom.f q
  let u := complexUnitIso.hom
  let b := extendRationalCochain X q B
  rw [←Category.assoc,actualTensor_AW]
  change (f ≫ t) ≫ b = complexify.map (rationalAWChains X p q A ≫ B) ≫ u
  have h₁ : (f ≫ t) ≫ b = f ≫ (t ≫ b) := Category.assoc f t b
  have h₂ : f ≫ (t ≫ b) = f ≫ (g ≫ u) :=
    congrArg (fun k : complexify.obj ((awQChains X).X q) ⟶ complexCoefficient => f ≫ k)
      (extendRationalCochain_compare X q B)
  have h₃ : f ≫ (g ≫ u) = (f ≫ g) ≫ u := (Category.assoc f g u).symm
  have h₄ : (f ≫ g) ≫ u = complexify.map (rationalAWChains X p q A ≫ B) ≫ u :=
    (congrArg (fun k : complexify.obj ((awQChains X).X (p+q)) ⟶ complexify.obj rationalCoefficient.{0} => k ≫ u)
      (Functor.map_comp complexify (rationalAWChains X p q A) B)).symm
  exact h₁.trans (h₂.trans (h₃.trans h₄))

#print axioms actualTensor_cup

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD12
