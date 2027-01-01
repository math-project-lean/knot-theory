import P009RelativeNaturality

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P009Relative
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059

variable {Y : Type} [TopologicalSpace Y] {A : SSet}
variable (f : A ⟶ Singular (Y:=Y)) [Mono f]
variable (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y)

/-- The image of the SAME native left object after restriction to the species K. -/
abbrev boundarySpecies : (Singular (Y:=Y)).Subcomplex := (K.preimage f).image f

theorem boundaryLE : boundarySpecies f K ≤ K := K.image_preimage_le f

instance boundaryToImage_mono : Mono ((K.preimage f).toImage f) :=
  mono_of_mono_fac ((K.preimage f).toImage_ι f)

instance boundaryToImage_isIso : IsIso ((K.preimage f).toImage f) :=
  isIso_of_mono_of_epi _

def boundaryPairIso :
    (SSetPair.of f).restrict K ≅
      SSetPair.of (SSet.Subcomplex.homOfLE (boundaryLE f K)) :=
  MorphismProperty.Arrow.isoMk (asIso ((K.preimage f).toImage f)) (Iso.refl _) (by
    ext n s
    rfl)

theorem boundary_small :
    smallSpecies (boundarySpecies f K) U = boundarySpecies f (smallSpecies K U) := by
  ext n s
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hu⟩
    exact ⟨t, ⟨ht, hu⟩, rfl⟩
  · rintro ⟨t, ⟨ht, hu⟩, rfl⟩
    exact ⟨⟨t, ht, rfl⟩, hu⟩

def smallBoundaryLeftIso :
    ((SSetPair.of f).restrict (smallSpecies K U)).left ≅
      (smallSpecies (boundarySpecies f K) U).toSSet :=
  (asIso (((smallSpecies K U).preimage f).toImage f)) ≪≫
    SSet.Subcomplex.eqToIso (boundary_small f K U).symm

def smallBoundaryPairIso :
    (SSetPair.of f).restrict (smallSpecies K U) ≅
      SSetPair.of (SSet.Subcomplex.homOfLE (smallLE U (boundaryLE f K))) :=
  MorphismProperty.Arrow.isoMk (smallBoundaryLeftIso f K U) (Iso.refl _) (by
    ext n s
    rfl)

def boundaryRelativeChainIso :
    ((SSetPair.of f).restrict K).chainComplex rationalCoeff ≅
      (SSetPair.of (SSet.Subcomplex.homOfLE (boundaryLE f K))).chainComplex rationalCoeff :=
  ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).mapIso (boundaryPairIso f K)

def smallBoundaryRelativeChainIso :
    ((SSetPair.of f).restrict (smallSpecies K U)).chainComplex rationalCoeff ≅
      (SSetPair.of (SSet.Subcomplex.homOfLE (smallLE U (boundaryLE f K)))).chainComplex rationalCoeff :=
  ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).mapIso
    (smallBoundaryPairIso f K U)

theorem boundaryRelativeChainIso_π :
    ((SSetPair.of f).restrict K).chainComplexπ rationalCoeff ≫
      (boundaryRelativeChainIso f K).hom =
        (SSetPair.of (SSet.Subcomplex.homOfLE (boundaryLE f K))).chainComplexπ rationalCoeff := by
  have h := SSetPair.chainComplexπ_naturality rationalCoeff (boundaryPairIso f K).hom
  change (((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map (𝟙 _)) ≫ _ =
    ((SSetPair.of f).restrict K).chainComplexπ rationalCoeff ≫ (boundaryRelativeChainIso f K).hom at h
  exact h.symm.trans ((congrArg (fun g => g ≫
    (SSetPair.of (SSet.Subcomplex.homOfLE (boundaryLE f K))).chainComplexπ rationalCoeff)
    (((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map_id _)).trans (Category.id_comp _))

theorem smallBoundaryRelativeChainIso_π :
    ((SSetPair.of f).restrict (smallSpecies K U)).chainComplexπ rationalCoeff ≫
      (smallBoundaryRelativeChainIso f K U).hom =
        (SSetPair.of (SSet.Subcomplex.homOfLE (smallLE U (boundaryLE f K)))).chainComplexπ rationalCoeff := by
  have h := SSetPair.chainComplexπ_naturality rationalCoeff (smallBoundaryPairIso f K U).hom
  change (((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map (𝟙 _)) ≫ _ =
    ((SSetPair.of f).restrict (smallSpecies K U)).chainComplexπ rationalCoeff ≫
      (smallBoundaryRelativeChainIso f K U).hom at h
  exact h.symm.trans ((congrArg (fun g => g ≫
    (SSetPair.of (SSet.Subcomplex.homOfLE (smallLE U (boundaryLE f K)))).chainComplexπ rationalCoeff)
    (((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map_id _)).trans (Category.id_comp _))

#print axioms boundaryPairIso
#print axioms smallBoundaryPairIso
#print axioms boundaryRelativeChainIso_π

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P009Relative
