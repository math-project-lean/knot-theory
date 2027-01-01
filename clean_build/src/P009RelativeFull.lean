import P009RelativeQuotient
import P009Applications
import P009HomologyWitnesses

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P009Relative
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059 P009Applications

variable {Y : Type} [TopologicalSpace Y]
variable {K L : (Singular (Y:=Y)).Subcomplex}
variable {m : ℕ} (U : Fin m → Set Y)

abbrev fullPair (h : K ≤ L) : SSetPair := SSetPair.of (SSet.Subcomplex.homOfLE h)

abbrev fullInclusion (h : K ≤ L) : chains K ⟶ chains L :=
  SSet.chainComplexMap (SSet.Subcomplex.homOfLE h) rationalCoeff

theorem small_forget_natural (h : K ≤ L) :
    smallInclusion U h ≫ smallChainForget L U =
      smallChainForget K U ≫ fullInclusion h := by
  change ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _ ≫
    ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _ =
    ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _ ≫
      ((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

theorem full_augmentation_natural (h : K ≤ L) :
    totalInclusion U h ≫ speciesFullAugmentation L U =
      speciesFullAugmentation K U ≫ fullInclusion h := by
  unfold speciesFullAugmentation
  rw [← Category.assoc, total_augmentation_natural, Category.assoc,
    small_forget_natural, ← Category.assoc]

def relativeFullAugmentation (h : K ≤ L) :
    relativeTotal U h ⟶ (fullPair h).chainComplex rationalCoeff :=
  cokernel.desc (totalInclusion U h)
    (speciesFullAugmentation L U ≫ (fullPair h).chainComplexπ rationalCoeff) (by
      rw [← Category.assoc, full_augmentation_natural, Category.assoc]
      exact (congrArg (fun t => speciesFullAugmentation K U ≫ t)
        ((fullPair h).chainComplex_condition rationalCoeff)).trans (comp_zero))

theorem relative_full_augmentation_desc (h : K ≤ L) :
    relativeTotalπ U h ≫ relativeFullAugmentation U h =
      speciesFullAugmentation L U ≫ (fullPair h).chainComplexπ rationalCoeff :=
  cokernel.π_desc _ _ _

def fullAugmentationShortComplexMap (h : K ≤ L) :
    totalShortComplex U h ⟶ (fullPair h).chainComplexShortComplex rationalCoeff where
  τ₁ := speciesFullAugmentation K U
  τ₂ := speciesFullAugmentation L U
  τ₃ := relativeFullAugmentation U h
  comm₁₂ := (full_augmentation_natural U h).symm
  comm₂₃ := (relative_full_augmentation_desc U h).symm

theorem relativeFullAugmentation_quasiIso (h : K ≤ L)
    (hK : AffineClosed K) (hL : AffineClosed L)
    (PK : SubdivisionPacket K hK) (PL : SubdivisionPacket L hL)
    (AK : SmallApproximationPacket K hK PK) (AL : SmallApproximationPacket L hL PL)
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) :
    QuasiIso (relativeFullAugmentation U h) := by
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃
    (fullAugmentationShortComplexMap U h) (totalShortExact U h)
    ((fullPair h).shortExact_chainComplexShortComplex rationalCoeff)
    (species_full_quasiIso K hK PK AK U hU hcov)
    (species_full_quasiIso L hL PL AL U hU hcov)

def relativeFullHomologyIso (h : K ≤ L)
    (hK : AffineClosed K) (hL : AffineClosed L)
    (PK : SubdivisionPacket K hK) (PL : SubdivisionPacket L hL)
    (AK : SmallApproximationPacket K hK PK) (AL : SmallApproximationPacket L hL PL)
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) (q : ℕ) :
    (relativeTotal U h).homology q ≅ ((fullPair h).chainComplex rationalCoeff).homology q := by
  letI := relativeFullAugmentation_quasiIso U h hK hL PK PL AK AL hU hcov
  exact isoOfQuasiIsoAt (relativeFullAugmentation U h) q

theorem relativeFull_cycle_lift (h : K ≤ L)
    (hK : AffineClosed K) (hL : AffineClosed L)
    (PK : SubdivisionPacket K hK) (PL : SubdivisionPacket L hL)
    (AK : SmallApproximationPacket K hK PK) (AL : SmallApproximationPacket L hL PL)
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ)
    (q : ℕ) (c : ((fullPair h).chainComplex rationalCoeff).X q)
    (hc : (((fullPair h).chainComplex rationalCoeff).d q (q-1)).hom c = 0) :
    ∃ z : (relativeTotal U h).X q,
      ((relativeTotal U h).d q (q-1)).hom z = 0 ∧
      ∃ b : ((fullPair h).chainComplex rationalCoeff).X (q+1),
        c - ((relativeFullAugmentation U h).f q).hom z =
          (((fullPair h).chainComplex rationalCoeff).d (q+1) q).hom b := by
  letI := relativeFullAugmentation_quasiIso U h hK hL PK PL AK AL hU hcov
  exact P009Bridge.cycle_lift_of_quasiIso (relativeFullAugmentation U h) q c hc

theorem relativeFull_filling_lift (h : K ≤ L)
    (hK : AffineClosed K) (hL : AffineClosed L)
    (PK : SubdivisionPacket K hK) (PL : SubdivisionPacket L hL)
    (AK : SmallApproximationPacket K hK PK) (AL : SmallApproximationPacket L hL PL)
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ)
    (q : ℕ) (z : (relativeTotal U h).X q)
    (hz : ((relativeTotal U h).d q (q-1)).hom z = 0)
    (b : ((fullPair h).chainComplex rationalCoeff).X (q+1))
    (hb : (((fullPair h).chainComplex rationalCoeff).d (q+1) q).hom b =
      ((relativeFullAugmentation U h).f q).hom z) :
    ∃ a : (relativeTotal U h).X (q+1), ((relativeTotal U h).d (q+1) q).hom a = z := by
  letI := relativeFullAugmentation_quasiIso U h hK hL PK PL AK AL hU hcov
  exact P009Bridge.filling_lift_of_quasiIso (relativeFullAugmentation U h) q z hz b hb

#print axioms relativeFullAugmentation_quasiIso
#print axioms relativeFull_cycle_lift
#print axioms relativeFull_filling_lift

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P009Relative
