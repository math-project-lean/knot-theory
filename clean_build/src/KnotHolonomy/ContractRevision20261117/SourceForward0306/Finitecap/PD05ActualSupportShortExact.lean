import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ActualSupportRanges
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05SignedProjectionRows
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Limits Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open DG01 DG01.RationalCap
variable {X : Type} [TopologicalSpace X] (K L : Set X) (n : ℕ)
local notation "B" => supportChains K
local notation "C" => supportChains L
local notation "T" => nativeChainT K L
local notation "F" => smallSupportF K L
local notation "S" => actualSmallSupportRow K L
local notation "P" => qSubsetPair (K ∪ L)ᶜ
local notation "Q" => ambientSupportSmallPair K L

private abbrev proj (P' : SSetPair.{0}) := ((P'.chainComplexπ coeff).f n).hom
private abbrev a := ((supportRestrictChain (K:=K∪L) (L:=K) Set.subset_union_left).f n).hom
private abbrev b := ((supportRestrictChain (K:=K∪L) (L:=L) Set.subset_union_right).f n).hom
private abbrev u := ((SSetPair.chainComplexMap (leftSupportToSmall K L) coeff).f n).hom
private abbrev v := ((SSetPair.chainComplexMap (rightSupportToSmall K L) coeff).f n).hom
local notation "pA" => proj n (P)
local notation "pB" => proj n (qSubsetPair Kᶜ)
local notation "pC" => proj n (qSubsetPair Lᶜ)
local notation "pD" => proj n (Q)

private theorem mapA : (a K L n).comp (pA) = (pB) :=
  congrArg (fun t : (QF.obj (TopCat.toSSet.obj (TopCat.of X))) ⟶ (B) => (t.f n).hom) (restrictionProjection (X:=X) (Set.subset_union_left (s:=K) (t:=L)))

private theorem mapB : (b K L n).comp (pA) = (pC) :=
  congrArg (fun t : (QF.obj (TopCat.toSSet.obj (TopCat.of X))) ⟶ (C) => (t.f n).hom) (restrictionProjection (X:=X) (Set.subset_union_right (s:=K) (t:=L)))

private theorem mapU : (u K L n).comp (pB) = (pD) :=
  congrArg (fun t : (QF.obj (TopCat.toSSet.obj (TopCat.of X))) ⟶ (Q).chainComplex coeff => (t.f n).hom) (leftProjection_toSmall K L)

private theorem mapV : (v K L n).comp (pC) = (pD) :=
  congrArg (fun t : (QF.obj (TopCat.toSSet.obj (TopCat.of X))) ⟶ (Q).chainComplex coeff => (t.f n).hom) (rightProjection_toSmall K L)

private theorem T_at (z : (supportChains (K ∪ L)).X n) :
    degreePair (B) (C) n (((T).f n).hom z) =
    ((a K L n).prod (-(b K L n))) z :=
  degreePair_lift (B) (C) n _ _ z

private theorem F_at (z : ((B).X n) × ((C).X n)) :
    ((F).f n).hom (degreeUnpair (B) (C) n z) =
    ((u K L n).coprod (v K L n)) z :=
  degreeDesc_unpair (B) (C) n _ _ z

theorem actualSmallSupportRow_shortExact : (S).ShortExact where
  mono_f := HomologicalComplex.mono_of_mono_f _ fun n => by
    apply (ModuleCat.mono_iff_injective _).mpr
    intro z w he
    have hker : (proj n (P)).ker = (proj n (qSubsetPair Kᶜ)).ker ⊓ (proj n (qSubsetPair Lᶜ)).ker := by
      simp only [proj,pairDegreeProjection_ker_eq_range]
      exact (actualDenominatorRanges K L n).1
    have inj := signed_projection_inj _ _ _ _ _ (mapA K L n) (mapB K L n)
      (pairDegreeProjection_surjective (P) n) hker
    exact inj ((T_at K L n z).symm.trans ((congrArg (degreePair (B) (C) n) he).trans (T_at K L n w)))
  epi_g := HomologicalComplex.epi_of_epi_f _ fun n => by
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro z
    obtain ⟨w,hw⟩ := summing_projection_surj (proj n (qSubsetPair Kᶜ)) (proj n (Q)) (u K L n) (v K L n) (mapU K L n)
      (pairDegreeProjection_surjective (Q) n) z
    exact ⟨degreeUnpair (B) (C) n w,(F_at K L n w).trans hw⟩
  exact := HomologicalComplex.exact_of_degreewise_exact _ fun n => by
    apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro z hz
    let w := degreePair (B) (C) n z
    have hw : ((u K L n).coprod (v K L n)) w = 0 :=
      (F_at K L n w).symm.trans ((congrArg ((F).f n).hom (degreeUnpair_pair (B) (C) n z)).trans hz)
    have hker : (proj n (Q)).ker = (proj n (qSubsetPair Kᶜ)).ker ⊔ (proj n (qSubsetPair Lᶜ)).ker := by
      simp only [proj,pairDegreeProjection_ker_eq_range]
      exact (actualDenominatorRanges K L n).2
    obtain ⟨t,ht⟩ := signed_projection_exact _ _ _ _ _ _ _ _ (mapA K L n) (mapB K L n)
      (mapU K L n) (mapV K L n) (pairDegreeProjection_surjective (qSubsetPair Kᶜ) n)
      (pairDegreeProjection_surjective (qSubsetPair Lᶜ) n) hker w hw
    refine ⟨t,?_⟩
    have e := (T_at K L n t).trans ht
    exact (degreePairIso (B) (C) n).injective e

#print axioms actualSmallSupportRow_shortExact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
