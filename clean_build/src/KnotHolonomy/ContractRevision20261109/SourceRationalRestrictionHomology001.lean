import Original946IntegerRationalChain

/-! Exact underlying-group homology comparison for rational modules viewed
as integer modules, with explicit cycle inclusion and quotient compatibility.
This is restriction of scalars, not a tensor-homology isomorphism. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261109.SourceRationalRestrictionHomology001
open SourceIntegerRationalChain001
universe u

abbrev restrictedComplex (K : ChainComplex (ModuleCat.{u} ℚ) ℕ) :
    ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  (rationalRestriction.mapHomologicalComplex (ComplexShape.down ℕ)).obj K

def restrictionHomologyIso (K : ChainComplex (ModuleCat.{u} ℚ) ℕ) (n : ℕ) :
    (restrictedComplex K).homology n ≅ rationalRestriction.obj (K.homology n) :=
  (K.sc n).mapHomologyIso rationalRestriction

def shortRestrictionCyclesIso (S : ShortComplex (ModuleCat.{u} ℚ)) :
    rationalRestriction.obj S.cycles ≅ (S.map rationalRestriction).cycles :=
  rationalRestriction.mapIso S.homologyData.left.cyclesIso ≪≫
    (S.homologyData.left.map rationalRestriction).cyclesIso.symm

@[reassoc] theorem shortRestrictionCycles_i (S : ShortComplex (ModuleCat.{u} ℚ)) :
    (shortRestrictionCyclesIso S).hom ≫ (S.map rationalRestriction).iCycles=
      rationalRestriction.map S.iCycles := by
  let h:=S.homologyData.left
  have hi : (h.map rationalRestriction).cyclesIso.inv ≫
      (S.map rationalRestriction).iCycles=rationalRestriction.map h.i := by
    rw [←(h.map rationalRestriction).cyclesIso_hom_comp_i]
    simp only [←Category.assoc,Iso.inv_hom_id,Category.id_comp,
      ShortComplex.LeftHomologyData.map_i]
  change rationalRestriction.map h.cyclesIso.hom ≫
    (h.map rationalRestriction).cyclesIso.inv ≫ (S.map rationalRestriction).iCycles=_
  rw [hi,←rationalRestriction.map_comp,h.cyclesIso_hom_comp_i]

@[reassoc] theorem shortRestrictionCycles_π (S : ShortComplex (ModuleCat.{u} ℚ)) :
    rationalRestriction.map S.homologyπ ≫ (S.mapHomologyIso rationalRestriction).inv=
      (shortRestrictionCyclesIso S).hom ≫ (S.map rationalRestriction).homologyπ := by
  let h:=S.homologyData.left
  rw [h.mapHomologyIso_eq rationalRestriction]
  change rationalRestriction.map S.homologyπ ≫ rationalRestriction.map h.homologyIso.hom ≫
      (h.map rationalRestriction).homologyIso.inv=
    rationalRestriction.map h.cyclesIso.hom ≫ (h.map rationalRestriction).cyclesIso.inv ≫
      (S.map rationalRestriction).homologyπ
  rw [←Category.assoc,←rationalRestriction.map_comp,
    ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom S h,
    rationalRestriction.map_comp,Category.assoc]
  exact congrArg (fun g=>rationalRestriction.map h.cyclesIso.hom ≫ g)
    (ShortComplex.LeftHomologyData.π_comp_homologyIso_inv
      (S.map rationalRestriction) (h.map rationalRestriction))

def restrictionComplexCyclesIso (K : ChainComplex (ModuleCat.{u} ℚ) ℕ) (n : ℕ) :
    rationalRestriction.obj (K.cycles n) ≅ (restrictedComplex K).cycles n :=
  shortRestrictionCyclesIso (K.sc n)

@[reassoc] theorem restrictionComplexCycles_i (K : ChainComplex (ModuleCat.{u} ℚ) ℕ) (n : ℕ) :
    (restrictionComplexCyclesIso K n).hom ≫ (restrictedComplex K).iCycles n=
      rationalRestriction.map (K.iCycles n) :=
  shortRestrictionCycles_i (K.sc n)

@[reassoc] theorem restrictionComplexCycles_π (K : ChainComplex (ModuleCat.{u} ℚ) ℕ) (n : ℕ) :
    rationalRestriction.map (K.homologyπ n) ≫ (restrictionHomologyIso K n).inv=
      (restrictionComplexCyclesIso K n).hom ≫ (restrictedComplex K).homologyπ n :=
  shortRestrictionCycles_π (K.sc n)

@[reassoc] theorem restrictionComplexCycles_π_hom (K : ChainComplex (ModuleCat.{u} ℚ) ℕ) (n : ℕ) :
    (restrictionComplexCyclesIso K n).hom ≫ (restrictedComplex K).homologyπ n ≫
      (restrictionHomologyIso K n).hom=rationalRestriction.map (K.homologyπ n) := by
  rw [←Category.assoc,←restrictionComplexCycles_π]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]

@[reassoc] theorem restrictionHomologyIso_naturality
    {K L : ChainComplex (ModuleCat.{u} ℚ) ℕ} (f : K ⟶ L) (n : ℕ) :
    HomologicalComplex.homologyMap
        ((rationalRestriction.mapHomologicalComplex (ComplexShape.down ℕ)).map f) n ≫
      (restrictionHomologyIso L n).hom=
    (restrictionHomologyIso K n).hom ≫ rationalRestriction.map (HomologicalComplex.homologyMap f n) :=
  ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) n).map f)
    rationalRestriction

#print axioms restrictionComplexCycles_π_hom
#print axioms restrictionHomologyIso_naturality
end KnotHolonomy.ContractRevision20261109.SourceRationalRestrictionHomology001
