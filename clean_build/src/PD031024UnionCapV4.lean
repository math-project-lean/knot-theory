import PD031024DegreeQuotientV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits TopCat
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
open DG01 DG01.RationalCap
variable (Y : TopCat.{0}) (A B : Set Y)
abbrev subsetPair (A : Set Y) : TopPair.{0} := TopPair.ofSubset (X:=Y) A
abbrev unionSmallDenominator := Y.smallSingularSubcomplex ![A,B]
def unionSmallPair : SSetPair.{0} :=
  MorphismProperty.Arrow.mk (unionSmallDenominator Y A B).ι
    (show Mono (unionSmallDenominator Y A B).ι by infer_instance)

def outputCap (D : SC20Data) (C : PD01Data D) (p q : ℕ)
    (α : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).X p ⟶ coeff) :=
  C.cap Y p q (pairπ (subsetPair Y A) p ≫ α) ≫ pairπ (subsetPair Y B) q

theorem outputCap_left (D : SC20Data) (C : PD01Data D) (S : PD02Data D C) (p q : ℕ)
    (α : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).X p ⟶ coeff) :
    (qPush (subsetPair Y A).hom).f (p+q) ≫ outputCap Y A B D C p q α = 0 := by
  have h := congrArg (fun f => f ≫ pairπ (subsetPair Y B) q) (S.supported (subsetPair Y A) p q α)
  change ((qPush (subsetPair Y A).hom).f (p+q) ≫
    C.cap Y p q (pairπ (subsetPair Y A) p ≫ α)) ≫ pairπ (subsetPair Y B) q =
      0 ≫ pairπ (subsetPair Y B) q at h
  simpa only [outputCap,Category.assoc,zero_comp] using h

theorem outputCap_right (D : SC20Data) (C : PD01Data D) (S : PD02Data D C) (p q : ℕ)
    (α : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).X p ⟶ coeff) :
    (qPush (subsetPair Y B).hom).f (p+q) ≫ outputCap Y A B D C p q α = 0 := by
  have h := congrArg (fun f => f ≫ pairπ (subsetPair Y B) q)
    (S.natural (subsetPair Y B).hom p q (pairπ (subsetPair Y A) p ≫ α))
  change ((qPush (subsetPair Y B).hom).f (p+q) ≫
    C.cap Y p q (pairπ (subsetPair Y A) p ≫ α)) ≫ pairπ (subsetPair Y B) q =
      (C.cap (subsetPair Y B).left p q
        ((qPush (subsetPair Y B).hom).f p ≫ pairπ (subsetPair Y A) p ≫ α) ≫
        (qPush (subsetPair Y B).hom).f q) ≫ pairπ (subsetPair Y B) q at h
  calc
    _ = (C.cap (subsetPair Y B).left p q
        ((qPush (subsetPair Y B).hom).f p ≫ pairπ (subsetPair Y A) p ≫ α) ≫
        (qPush (subsetPair Y B).hom).f q) ≫ pairπ (subsetPair Y B) q := by
      simpa only [outputCap,Category.assoc] using h
    _ = _ := Category.assoc _ _ _
    _ = 0 := by rw [support_to_relative_zero,comp_zero]

theorem union_denominator_cap_zero (D : SC20Data) (C : PD01Data D) (S : PD02Data D C) (p q : ℕ)
    (α : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).X p ⟶ coeff) :
    (SSet.chainComplexMap (unionSmallDenominator Y A B).ι coeff).f (p+q) ≫
      outputCap Y A B D C p q α = 0 := by
  apply (unionSmallDenominator Y A B).toSSet.chainComplex_hom_ext
  intro s
  rw [← Category.assoc,SSet.ι_chainComplexMap_f,comp_zero]
  change (toSSet.obj Y).ιChainComplex (R:=coeff) s.val ≫ outputCap Y A B D C p q α = 0
  obtain ⟨i,hi⟩ := (mem_smallSingularSubcomplex_iff Y _ s.val).mp s.property
  fin_cases i
  · have hm := (mem_range_toSSet_subtypeVal_iff (X:=Y) A (Opposite.op ⦋p+q⦌) s.val).mpr hi
    obtain ⟨t,ht⟩ := hm
    rw [← ht,← SSet.ι_chainComplexMap_f,Category.assoc]
    change _ ≫ (qPush (subsetPair Y A).hom).f (p+q) ≫ outputCap Y A B D C p q α = 0
    rw [outputCap_left Y A B D C S,comp_zero]
  · have hm := (mem_range_toSSet_subtypeVal_iff (X:=Y) B (Opposite.op ⦋p+q⦌) s.val).mpr hi
    obtain ⟨t,ht⟩ := hm
    rw [← ht,← SSet.ι_chainComplexMap_f,Category.assoc]
    change _ ≫ (qPush (subsetPair Y B).hom).f (p+q) ≫ outputCap Y A B D C p q α = 0
    rw [outputCap_right Y A B D C S,comp_zero]

def unionCap (D : SC20Data) (C : PD01Data D) (S : PD02Data D C) (p q : ℕ)
    (α : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).X p ⟶ coeff) :
    ((unionSmallPair Y A B).chainComplex coeff).X (p+q) ⟶
      ((TopPair.toSSetPair.obj (subsetPair Y B)).chainComplex coeff).X q :=
  degreeDesc (unionSmallPair Y A B) (p+q) (outputCap Y A B D C p q α)
    (union_denominator_cap_zero Y A B D C S p q α)

theorem unionCap_readback (D : SC20Data) (C : PD01Data D) (S : PD02Data D C) (p q : ℕ)
    (α : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).X p ⟶ coeff) :
    degreeπ (unionSmallPair Y A B) (p+q) ≫ unionCap Y A B D C S p q α =
      outputCap Y A B D C p q α :=
  degreeDesc_π _ _ _ _
#print axioms union_denominator_cap_zero
#print axioms unionCap_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
