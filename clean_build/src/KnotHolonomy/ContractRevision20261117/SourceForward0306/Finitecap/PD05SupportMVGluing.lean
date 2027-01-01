import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ActualSupportMVExact
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05PositiveSupportGluingStep
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
variable {X : Type} [TopologicalSpace X] (K L : Set X) (hK : IsClosed K) (hL : IsClosed L)
variable (n : ℕ)
local notation "T" => nativeHomologyT n K L
local notation "F" => nativeHomologyF n K L
local notation "rK" => supportRestriction n (Set.subset_union_left (s:=K) (t:=L))
local notation "rL" => supportRestriction n (Set.subset_union_right (s:=K) (t:=L))

private theorem left_coordinate (x : supportH n (K ∪ L)) :
    (biprod.fst : _ ⟶ supportH n K).hom (ConcreteCategory.hom (T) x) = rK x :=
  ConcreteCategory.congr_hom (biprod.lift_fst _ _) x

private theorem right_coordinate (x : supportH n (K ∪ L)) :
    (biprod.snd : _ ⟶ supportH n L).hom (ConcreteCategory.hom (T) x) = -(rL x) :=
  ConcreteCategory.congr_hom (biprod.lift_snd _ _) x

private theorem mid_eq (x y : ↑(supportH n K ⊞ supportH n L))
    (hfst : (biprod.fst : _ ⟶ supportH n K).hom x = (biprod.fst : _ ⟶ supportH n K).hom y)
    (hsnd : (biprod.snd : _ ⟶ supportH n L).hom x = (biprod.snd : _ ⟶ supportH n L).hom y) :
    x = y := by
  have e (w : ↑(supportH n K ⊞ supportH n L)) :
      (biprod.inl : supportH n K ⟶ _).hom ((biprod.fst : _ ⟶ supportH n K).hom w) +
      (biprod.inr : supportH n L ⟶ _).hom ((biprod.snd : _ ⟶ supportH n L).hom w) = w :=
    ConcreteCategory.congr_hom biprod.total w
  exact (e x).symm.trans ((congrArg₂ (· + ·) (congrArg _ hfst) (congrArg _ hsnd)).trans (e y))

include hK hL in
theorem native_support_glue (hI : Subsingleton (supportH (n+1) (K ∩ L)))
    (a : supportH n K) (b : supportH n L)
    (h : supportRestriction n Set.inter_subset_left a = supportRestriction n Set.inter_subset_right b) :
    ∃! c : supportH n (K ∪ L), rK c = a ∧ rL c = b := by
  let iK : supportH n K ⟶ supportH n K ⊞ supportH n L := biprod.inl
  let iL : supportH n L ⟶ supportH n K ⊞ supportH n L := biprod.inr
  let z := iK.hom a + iL.hom (-b)
  have hz : (ConcreteCategory.hom (F)) z = 0 := by
    change (F).hom (iK.hom a + iL.hom (-b)) = 0
    rw [map_add]
    have h1 := ConcreteCategory.congr_hom (biprod.inl_desc
      (supportRestrictH n (Set.inter_subset_left (s:=K) (t:=L))) (supportRestrictH n Set.inter_subset_right)) a
    have h2 := ConcreteCategory.congr_hom (biprod.inr_desc
      (supportRestrictH n (Set.inter_subset_left (s:=K) (t:=L))) (supportRestrictH n Set.inter_subset_right)) (-b)
    change (F).hom (iK.hom a) = _ at h1
    change (F).hom (iL.hom (-b)) = _ at h2
    rw [h1,h2,show supportRestriction n Set.inter_subset_right (-b) =
      -supportRestriction n Set.inter_subset_right b from map_neg _ _,h,add_neg_cancel]
  obtain ⟨c,hc⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (actualSupportHomologyRow_exact K L hK hL n) z hz
  have zK : (biprod.fst : _ ⟶ supportH n K).hom z = a := by
    change (biprod.fst : _ ⟶ supportH n K).hom (iK.hom a + iL.hom (-b)) = _
    rw [map_add]
    exact congrArg₂ (· + ·) (ConcreteCategory.congr_hom (biprod.inl_fst (X:=supportH n K) (Y:=supportH n L)) a)
      (ConcreteCategory.congr_hom (biprod.inr_fst (X:=supportH n K) (Y:=supportH n L)) (-b)) |>.trans (add_zero _)
  have zL : (biprod.snd : _ ⟶ supportH n L).hom z = -b := by
    change (biprod.snd : _ ⟶ supportH n L).hom (iK.hom a + iL.hom (-b)) = _
    rw [map_add]
    exact congrArg₂ (· + ·) (ConcreteCategory.congr_hom (biprod.inl_snd (X:=supportH n K) (Y:=supportH n L)) a)
      (ConcreteCategory.congr_hom (biprod.inr_snd (X:=supportH n K) (Y:=supportH n L)) (-b)) |>.trans (zero_add _)
  have eK := ((left_coordinate K L n c).symm.trans (congrArg _ hc)).trans zK
  have eL := neg_injective (((right_coordinate K L n c).symm.trans (congrArg _ hc)).trans zL)
  refine ⟨c,⟨eK,eL⟩,?_⟩
  intro q hq
  apply (ModuleCat.mono_iff_injective (T)).mp (actualSupportHomologyT_mono_of_overlap_zero K L hK hL n hI)
  apply mid_eq K L n
  · exact (left_coordinate K L n q).trans (hq.1.trans (eK.symm.trans (left_coordinate K L n c).symm))
  · exact (right_coordinate K L n q).trans
      ((congrArg Neg.neg (hq.2.trans eL.symm)).trans (right_coordinate K L n c).symm)

include hK hL in
theorem allPointRestrictionInjective_union
    (hI : Subsingleton (supportH (n+1) (K ∩ L)))
    (iK : allPointRestrictionInjective n K) (iL : allPointRestrictionInjective n L) :
    allPointRestrictionInjective n (K ∪ L) := by
  intro a b h
  have k : rK a = rK b := iK _ _ (fun p =>
    (supportRestriction_comp n Set.subset_union_left (singleton_subset_iff.mpr p.property) a).trans
    ((h ⟨p.val,Or.inl p.property⟩).trans
      (supportRestriction_comp n Set.subset_union_left (singleton_subset_iff.mpr p.property) b).symm))
  have l : rL a = rL b := iL _ _ (fun p =>
    (supportRestriction_comp n Set.subset_union_right (singleton_subset_iff.mpr p.property) a).trans
    ((h ⟨p.val,Or.inr p.property⟩).trans
      (supportRestriction_comp n Set.subset_union_right (singleton_subset_iff.mpr p.property) b).symm))
  apply (ModuleCat.mono_iff_injective (T)).mp (actualSupportHomologyT_mono_of_overlap_zero K L hK hL n hI)
  apply mid_eq K L n
  · exact (left_coordinate K L n a).trans (k.trans (left_coordinate K L n b).symm)
  · exact (right_coordinate K L n a).trans ((congrArg Neg.neg l).trans (right_coordinate K L n b).symm)

#print axioms native_support_glue
#print axioms allPointRestrictionInjective_union
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
