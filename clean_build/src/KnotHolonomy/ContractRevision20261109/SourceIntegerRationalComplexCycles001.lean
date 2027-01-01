import KnotHolonomy.ContractRevision20261109.SourceIntegerRationalRelativeChain001

/-! Elementwise cycle compatibility for the actual restriction-of-scalars
homology comparison. This also applies to the relative quotient complexes. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261109.SourceIntegerRationalComplexCycles001
open SourceIntegerRationalChain001 SourceRationalRestrictionHomology001
universe u

variable {K : ChainComplex (ModuleCat.{u} ℤ) ℕ}
variable {L : ChainComplex (ModuleCat.{u} ℚ) ℕ}

def coefficientComplexCycles (J : K ⟶ restrictedComplex L) (n : ℕ) :
    K.cycles n ⟶ rationalRestriction.obj (L.cycles n) :=
  HomologicalComplex.cyclesMap J n ≫ (restrictionComplexCyclesIso L n).inv

def coefficientComplexHomology (J : K ⟶ restrictedComplex L) (n : ℕ) :
    K.homology n ⟶ rationalRestriction.obj (L.homology n) :=
  HomologicalComplex.homologyMap J n ≫ (restrictionHomologyIso L n).hom

@[reassoc] theorem coefficientComplexCycles_i (J : K ⟶ restrictedComplex L) (n : ℕ) :
    coefficientComplexCycles J n ≫ rationalRestriction.map (L.iCycles n)=
      K.iCycles n ≫ J.f n := by
  unfold coefficientComplexCycles
  rw [←restrictionComplexCycles_i L n]
  simp only [Category.assoc,Iso.inv_hom_id_assoc]
  exact HomologicalComplex.cyclesMap_i J n

@[reassoc] theorem coefficientComplexCycles_π (J : K ⟶ restrictedComplex L) (n : ℕ) :
    coefficientComplexCycles J n ≫ rationalRestriction.map (L.homologyπ n)=
      K.homologyπ n ≫ coefficientComplexHomology J n := by
  unfold coefficientComplexCycles coefficientComplexHomology
  rw [←restrictionComplexCycles_π_hom L n]
  simp only [Category.assoc,Iso.inv_hom_id_assoc]
  rw [←Category.assoc,←HomologicalComplex.homologyπ_naturality,Category.assoc]

theorem coefficientComplexCycles_i_apply (J : K ⟶ restrictedComplex L) (n : ℕ)
    (z : K.cycles n) :
    (L.iCycles n).hom ((coefficientComplexCycles J n).hom z)=
      (J.f n).hom ((K.iCycles n).hom z) :=
  congrArg (fun f=>f.hom z) (coefficientComplexCycles_i J n)

theorem coefficientComplexCycles_π_apply (J : K ⟶ restrictedComplex L) (n : ℕ)
    (z : K.cycles n) :
    (L.homologyπ n).hom ((coefficientComplexCycles J n).hom z)=
      (coefficientComplexHomology J n).hom ((K.homologyπ n).hom z) :=
  congrArg (fun f=>f.hom z) (coefficientComplexCycles_π J n)

#print axioms coefficientComplexCycles_i_apply
#print axioms coefficientComplexCycles_π_apply
end KnotHolonomy.ContractRevision20261109.SourceIntegerRationalComplexCycles001
