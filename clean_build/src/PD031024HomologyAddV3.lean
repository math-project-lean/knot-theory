import PD031024HomologyCapV2
import PD031024MiddleHomotopyV2
import PD031024CapAddV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
open DG01 DG01.RationalCap
variable (Y : TopCat.{0}) (A B : Set Y)
variable (D : SC20Data) (C : PD01Data D) (S : PD02Data D C)
variable (p : ℕ)
variable (a b : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).X p ⟶ coeff)
variable (ha : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).d (p+1) p ≫ a = 0)
variable (hb : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).d (p+1) p ≫ b = 0)

include ha hb

theorem cocycle_add : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).d (p+1) p ≫ (a+b) = 0 := by
  rw [Preadditive.comp_add,ha,hb,add_zero]

theorem smallHomologyCap_add (q : ℕ) :
    smallHomologyCap Y A B D C S p (a+b) (cocycle_add Y A p a b ha hb) q =
      smallHomologyCap Y A B D C S p a ha q + smallHomologyCap Y A B D C S p b hb q := by
  let K := (unionSmallPair Y A B).chainComplex coeff
  let T := (TopPair.toSSetPair.obj (subsetPair Y B)).chainComplex coeff
  let La := fun q => unionCap Y A B D C S p q a
  let Lb := fun q => unionCap Y A B D C S p q b
  let Lab := fun q => unionCap Y A B D C S p q (a+b)
  have hLa := fun q => unionCap_boundary Y A B D C S p q a ha
  have hLb := fun q => unionCap_boundary Y A B D C S p q b hb
  have hLab := fun q => unionCap_boundary Y A B D C S p q (a+b) (cocycle_add Y A p a b ha hb)
  cases q with
  | zero =>
    change gradedZeroHomologyMap K T p Lab hLab = gradedZeroHomologyMap K T p La hLa + gradedZeroHomologyMap K T p Lb hLb
    unfold gradedZeroHomologyMap
    have h : ShortComplex.homologyMap (gradedZeroShortMap K T p Lab hLab) =
        ShortComplex.homologyMap (gradedZeroShortMap K T p La hLa) + ShortComplex.homologyMap (gradedZeroShortMap K T p Lb hLb) := by
      rw [← ShortComplex.homologyMap_add]
      apply homologyMap_eq_of_middle _ _ 0 0
      change unionCap Y A B D C S p 0 (a+b) = K.d p (p-1) ≫ (0 : K.X (p-1) ⟶ T.X 0) +
        (0 : K.X p ⟶ T.X 1) ≫ T.d 1 0 + (unionCap Y A B D C S p 0 a + unionCap Y A B D C S p 0 b)
      simp only [comp_zero,zero_comp,zero_add]
      exact unionCap_add D C S Y A B p 0 a b
    rw [h,Preadditive.add_comp,Preadditive.comp_add]
  | succ q =>
    change gradedPositiveHomologyMap K T p Lab hLab q = gradedPositiveHomologyMap K T p La hLa q + gradedPositiveHomologyMap K T p Lb hLb q
    unfold gradedPositiveHomologyMap
    have h : ShortComplex.homologyMap (gradedPositiveShortMap K T p Lab hLab q) =
        ShortComplex.homologyMap (gradedPositiveShortMap K T p La hLa q) + ShortComplex.homologyMap (gradedPositiveShortMap K T p Lb hLb q) := by
      rw [← ShortComplex.homologyMap_add]
      apply homologyMap_eq_of_middle _ _ 0 0
      change unionCap Y A B D C S p (q+1) (a+b) = K.d (p+(q+1)) (p+q) ≫ (0 : K.X (p+q) ⟶ T.X (q+1)) +
        (0 : K.X (p+(q+1)) ⟶ T.X (q+2)) ≫ T.d (q+2) (q+1) + (unionCap Y A B D C S p (q+1) a + unionCap Y A B D C S p (q+1) b)
      simp only [comp_zero,zero_comp,zero_add]
      exact unionCap_add D C S Y A B p (q+1) a b
    rw [h,Preadditive.add_comp,Preadditive.comp_add]

theorem publicHomologyCap_add (hA : IsOpen A) (hB : IsOpen B) (q : ℕ) :
    publicHomologyCap Y A B D C S p (a+b) (cocycle_add Y A p a b ha hb) hA hB q =
      publicHomologyCap Y A B D C S p a ha hA hB q + publicHomologyCap Y A B D C S p b hb hA hB q := by
  unfold publicHomologyCap
  rw [smallHomologyCap_add Y A B D C S p a b ha hb q,Preadditive.comp_add]
#print axioms publicHomologyCap_add
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
