import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD12AW

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD12
open DG01 DG01.RationalCap CurrentCoefficients

/-- The only difference between the retained DG01 value object and the
scalar-extension value object is its explicit universe lift. -/
def originalValueUnlift : restrictComplex.obj complexCoefficient ⟶ values :=
  ModuleCat.ofHom
    { toFun := ULift.down
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def originalValueLift : values ⟶ restrictComplex.obj complexCoefficient :=
  ModuleCat.ofHom
    { toFun := ULift.up
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def originalRationalValueCast : coeff ⟶ values := coefficientCast ≫ originalValueUnlift

theorem originalRationalValueCast_exact :
    originalRationalValueCast ≫ originalValueLift = coefficientCast := rfl

/-- Literal postcomposition of actual rational singular cochains by the
unchanged rational-to-complex coefficient inclusion. -/
def originalValueCochainMap (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) :
    K.linearYonedaObj ℚ coeff ⟶ K.linearYonedaObj ℚ values where
  f k := ModuleCat.ofHom
    { toFun := fun a => a ≫ originalRationalValueCast
      map_add' := by intro a b; simp only [Preadditive.add_comp]
      map_smul' := fun r a => Linear.smul_comp _ _ _ r a originalRationalValueCast }
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change K.d j i ≫ (a ≫ originalRationalValueCast) =
      (K.d j i ≫ a) ≫ originalRationalValueCast
    exact (Category.assoc _ _ _).symm

theorem originalValueCochainMap_natural {K L : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    (f : K ⟶ L) :
    (TauCeti.ChainComplex.linearYonedaFunctor ℚ coeff).map f.op ≫ originalValueCochainMap K =
      originalValueCochainMap L ≫ (TauCeti.ChainComplex.linearYonedaFunctor ℚ values).map f.op := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (f.f k ≫ a) ≫ originalRationalValueCast = f.f k ≫ (a ≫ originalRationalValueCast)
  exact Category.assoc _ _ _

def originalValueHomologyMap (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) (q : ℕ) :=
  HomologicalComplex.homologyMap (originalValueCochainMap K) q

theorem originalValueHomologyMap_natural {K L : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    (f : K ⟶ L) (q : ℕ) :
    HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor ℚ coeff).map f.op) q ≫
        originalValueHomologyMap K q =
      originalValueHomologyMap L q ≫
        HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor ℚ values).map f.op) q := by
  unfold originalValueHomologyMap
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    originalValueCochainMap_natural]

/-- This coefficient map is exactly the one used by the actual complex
relative chain comparison; there is no independent scalar convention. -/
theorem originalValue_tensor_cochain (P : TopPair.{0}) (q : ℕ)
    (a : (relQ P).X q ⟶ coeff) :
    tensorCochain (tensorPairChainIso (TopPair.toSSetPair.obj P)) q
      (a ≫ originalRationalValueCast ≫ originalValueLift) =
      extendRelativeRationalCochain P q a := by
  rw [originalRationalValueCast_exact]
  unfold tensorCochain extendRelativeRationalCochain
  rw [fromRestriction_precompose]
  rfl

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

abbrev originalCapRelativeValue := originalValueHomologyMap (relQ (actualCapPair x d n hn)) 2
abbrev originalDoubleRelativeValue := originalValueHomologyMap (relQ (actualDoublePair x d n hn)) 2
abbrev originalDoubleAbsoluteValue := originalValueHomologyMap (awQChains (doubleTop x d n hn)) 2

theorem originalRelativeValueSquare :
    (originalRationalCohIso x d n hn 2).hom ≫ originalCapRelativeValue x d n hn =
      originalDoubleRelativeValue x d n hn ≫ (originalRelativeH2Iso x d n hn).hom :=
  originalValueHomologyMap_natural (firstCopyRelativeChain x d n hn) 2

private theorem inverseNaturalSquare {A B C D : ModuleCat.{0} ℚ}
    (e : A ≅ B) (f : C ≅ D) (i : A ⟶ C) (j : B ⟶ D)
    (h : e.hom ≫ j = i ≫ f.hom) : e.inv ≫ i = j ≫ f.inv := by
  apply (cancel_mono f.hom).mp
  calc
    (e.inv ≫ i) ≫ f.hom = e.inv ≫ (i ≫ f.hom) := Category.assoc _ _ _
    _ = e.inv ≫ (e.hom ≫ j) := by rw [h]
    _ = j := e.inv_hom_id_assoc j
    _ = (j ≫ f.inv) ≫ f.hom := by simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem originalInverseRelativeValueSquare :
    (originalRationalCohIso x d n hn 2).inv ≫ originalDoubleRelativeValue x d n hn =
      originalCapRelativeValue x d n hn ≫ (originalRelativeH2Iso x d n hn).inv :=
  inverseNaturalSquare (originalRationalCohIso x d n hn 2) (originalRelativeH2Iso x d n hn)
    (originalDoubleRelativeValue x d n hn) (originalCapRelativeValue x d n hn)
    (originalRelativeValueSquare x d n hn)

theorem originalForgetValueSquare :
    HomologicalComplex.homologyMap (forgetQ (actualDoublePair x d n hn)) 2 ≫
        originalDoubleAbsoluteValue x d n hn =
      originalDoubleRelativeValue x d n hn ≫ forgetDoubleH2 x d n hn :=
  originalValueHomologyMap_natural (forgetChain (actualDoublePair x d n hn)) 2

/-- The exact rational relative extension and the original DG01
complex-valued extension commute with the actual coefficient inclusion. -/
theorem originalExtensionValueSquare :
    extendRationalH2 x d n hn ≫ originalDoubleAbsoluteValue x d n hn =
      originalCapRelativeValue x d n hn ≫ capExtensionH2 x d n hn := by
  change ((originalRationalCohIso x d n hn 2).inv ≫
      HomologicalComplex.homologyMap (forgetQ (actualDoublePair x d n hn)) 2) ≫
        originalDoubleAbsoluteValue x d n hn =
    originalCapRelativeValue x d n hn ≫
      ((originalRelativeH2Iso x d n hn).inv ≫ forgetDoubleH2 x d n hn)
  rw [Category.assoc, originalForgetValueSquare, ← Category.assoc,
    originalInverseRelativeValueSquare, Category.assoc]

#print axioms originalValueCochainMap_natural
#print axioms originalValue_tensor_cochain
#print axioms originalInverseRelativeValueSquare
#print axioms originalExtensionValueSquare

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD12
