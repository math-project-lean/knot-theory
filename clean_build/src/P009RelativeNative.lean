import P009RelativeFull
import P009RelativePairs

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P009Relative
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059 P009Applications

variable {Y : Type} [TopologicalSpace Y] {A : SSet}
variable (f : A ⟶ Singular (Y:=Y)) [Mono f]
variable (K : (Singular (Y:=Y)).Subcomplex)
variable {m : ℕ} (U : Fin m → Set Y)

abbrev nativeRelativeTotal : ChainComplex (ModuleCat ℚ) ℕ :=
  relativeTotal U (boundaryLE f K)

/-- The codomain is literally the original native pair restricted to K. -/
def nativeRelativeAugmentation :
    nativeRelativeTotal f K U ⟶ ((SSetPair.of f).restrict K).chainComplex rationalCoeff :=
  relativeFullAugmentation U (boundaryLE f K) ≫ (boundaryRelativeChainIso f K).inv

def nativeSmallRelativeAugmentation :
    nativeRelativeTotal f K U ⟶
      ((SSetPair.of f).restrict (smallSpecies K U)).chainComplex rationalCoeff :=
  relativeAugmentation U (boundaryLE f K) ≫ (smallBoundaryRelativeChainIso f K U).inv

theorem nativeRelativeAugmentation_π :
    relativeTotalπ U (boundaryLE f K) ≫ nativeRelativeAugmentation f K U =
      speciesFullAugmentation K U ≫ ((SSetPair.of f).restrict K).chainComplexπ rationalCoeff := by
  unfold nativeRelativeAugmentation
  rw [← Category.assoc, relative_full_augmentation_desc, Category.assoc]
  congr 1
  rw [← boundaryRelativeChainIso_π, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem nativeSmallRelativeAugmentation_π :
    relativeTotalπ U (boundaryLE f K) ≫ nativeSmallRelativeAugmentation f K U =
      actualTotalToSmall K U ≫
        ((SSetPair.of f).restrict (smallSpecies K U)).chainComplexπ rationalCoeff := by
  unfold nativeSmallRelativeAugmentation
  rw [← Category.assoc, relative_augmentation_desc, Category.assoc]
  congr 1
  rw [← smallBoundaryRelativeChainIso_π, Category.assoc, Iso.hom_inv_id, Category.comp_id]

instance nativeSmallRelativeAugmentation_quasiIso :
    QuasiIso (nativeSmallRelativeAugmentation f K U) := by
  letI := relativeAugmentation_quasiIso U (boundaryLE f K)
  unfold nativeSmallRelativeAugmentation
  infer_instance

section Full
variable (hK : AffineClosed K) (hB : AffineClosed (boundarySpecies f K))
variable (PK : SubdivisionPacket K hK) (PB : SubdivisionPacket (boundarySpecies f K) hB)
variable (AK : SmallApproximationPacket K hK PK)
variable (AB : SmallApproximationPacket (boundarySpecies f K) hB PB)
variable (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ)

include AK AB hU hcov in
theorem nativeRelativeAugmentation_quasiIso : QuasiIso (nativeRelativeAugmentation f K U) := by
  letI := relativeFullAugmentation_quasiIso U (boundaryLE f K) hB hK PB PK AB AK hU hcov
  unfold nativeRelativeAugmentation
  infer_instance

def nativeRelativeHomologyIso (q : ℕ) :
    (nativeRelativeTotal f K U).homology q ≅
      (((SSetPair.of f).restrict K).chainComplex rationalCoeff).homology q := by
  letI := nativeRelativeAugmentation_quasiIso f K U hK hB PK PB AK AB hU hcov
  exact isoOfQuasiIsoAt (nativeRelativeAugmentation f K U) q

include AK AB hU hcov in
theorem nativeRelative_cycle_lift (q : ℕ)
    (c : (((SSetPair.of f).restrict K).chainComplex rationalCoeff).X q)
    (hc : ((((SSetPair.of f).restrict K).chainComplex rationalCoeff).d q (q-1)).hom c = 0) :
    ∃ z : (nativeRelativeTotal f K U).X q,
      ((nativeRelativeTotal f K U).d q (q-1)).hom z = 0 ∧
      ∃ b : (((SSetPair.of f).restrict K).chainComplex rationalCoeff).X (q+1),
        c - ((nativeRelativeAugmentation f K U).f q).hom z =
          ((((SSetPair.of f).restrict K).chainComplex rationalCoeff).d (q+1) q).hom b := by
  letI := nativeRelativeAugmentation_quasiIso f K U hK hB PK PB AK AB hU hcov
  exact P009Bridge.cycle_lift_of_quasiIso (nativeRelativeAugmentation f K U) q c hc

include AK AB hU hcov in
theorem nativeRelative_filling_lift (q : ℕ) (z : (nativeRelativeTotal f K U).X q)
    (hz : ((nativeRelativeTotal f K U).d q (q-1)).hom z = 0)
    (b : (((SSetPair.of f).restrict K).chainComplex rationalCoeff).X (q+1))
    (hb : ((((SSetPair.of f).restrict K).chainComplex rationalCoeff).d (q+1) q).hom b =
      ((nativeRelativeAugmentation f K U).f q).hom z) :
    ∃ a : (nativeRelativeTotal f K U).X (q+1),
      ((nativeRelativeTotal f K U).d (q+1) q).hom a = z := by
  letI := nativeRelativeAugmentation_quasiIso f K U hK hB PK PB AK AB hU hcov
  exact P009Bridge.filling_lift_of_quasiIso (nativeRelativeAugmentation f K U) q z hz b hb
end Full

/-- Restricting to the top species keeps the same original pair through its native iso. -/
def nativeTopPairIso : (SSetPair.of f).restrict (⊤ : (Singular (Y:=Y)).Subcomplex) ≅ SSetPair.of f :=
  MorphismProperty.Arrow.isoMk
    ((SSet.Subcomplex.eqToIso (show (⊤ : (Singular (Y:=Y)).Subcomplex).preimage f = ⊤ by
      ext n s; rfl)) ≪≫ SSet.Subcomplex.topIso A)
    (SSet.Subcomplex.topIso (Singular (Y:=Y))) (by ext n s; rfl)

def nativeTopRelativeChainIso :
    (((SSetPair.of f).restrict (⊤ : (Singular (Y:=Y)).Subcomplex)).chainComplex rationalCoeff) ≅
      (SSetPair.of f).chainComplex rationalCoeff :=
  ((SSetPair.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).mapIso (nativeTopPairIso f)

def nativeOrdinaryRelativeAugmentation :
    nativeRelativeTotal f (⊤ : (Singular (Y:=Y)).Subcomplex) U ⟶
      (SSetPair.of f).chainComplex rationalCoeff :=
  nativeRelativeAugmentation f ⊤ U ≫ (nativeTopRelativeChainIso f).hom

#print axioms nativeRelativeAugmentation_π
#print axioms nativeRelativeAugmentation_quasiIso
#print axioms nativeRelative_cycle_lift
#print axioms nativeRelative_filling_lift
#print axioms nativeOrdinaryRelativeAugmentation

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P009Relative
