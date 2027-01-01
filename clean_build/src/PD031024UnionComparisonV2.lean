import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01IntegralRationalRelativeChain
import PD031024PairLES
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits TopCat TauCeti
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
open DG01 DG01.RationalCap
variable (Y : TopCat.{0}) (A B : Set Y)
abbrev unionSpace := TopCat.of ↥(A ∪ B)
def unionCover : Fin 2 → Set (unionSpace Y A B) :=
  ![Subtype.val ⁻¹' A,Subtype.val ⁻¹' B]

theorem unionCover_open (hA : IsOpen A) (hB : IsOpen B) : ∀ i, IsOpen (unionCover Y A B i) := by
  intro i
  fin_cases i
  · exact hA.preimage continuous_subtype_val
  · exact hB.preimage continuous_subtype_val

theorem unionCover_covers : ⋃ i, unionCover Y A B i = univ := by
  ext p
  simp only [mem_iUnion,Fin.exists_fin_two,unionCover,Matrix.cons_val_zero,
    Matrix.cons_val_one,mem_preimage,mem_univ,iff_true]
  exact p.property

abbrev fullUnionPair : SSetPair.{0} := qSubsetPair (A ∪ B)
abbrev internalDenominator := (unionSpace Y A B).smallSingularSubcomplex (unionCover Y A B)
def internalUnionPair : SSetPair.{0} :=
  MorphismProperty.Arrow.mk ((internalDenominator Y A B).ι ≫ (fullUnionPair Y A B).hom)
    (show Mono ((internalDenominator Y A B).ι ≫ (fullUnionPair Y A B).hom) by infer_instance)
def internalComparison : internalUnionPair Y A B ⟶ fullUnionPair Y A B :=
  SSetPair.homMk (internalDenominator Y A B).ι (𝟙 _) (by
    change _ = ((internalDenominator Y A B).ι ≫ (fullUnionPair Y A B).hom) ≫ 𝟙 _
    exact (Category.comp_id _).symm)

theorem internalComparison_quasiIso (hA : IsOpen A) (hB : IsOpen B) :
    QuasiIso (SSetPair.chainComplexMap (internalComparison Y A B) coeff) := by
  apply nativePair_map_quasiIso
  · constructor
    intro n
    apply (quasiIsoAt_iff_isIso_homologyMap _ n).mpr
    change IsIso (HomologicalComplex.homologyMap
      (SSet.chainComplexMap (internalDenominator Y A B).ι coeff) n)
    rw [← smallSingularHomologyIso_hom coeff (unionCover Y A B)
      (unionCover_open Y A B hA hB) (unionCover_covers Y A B) n]
    infer_instance
  · change QuasiIso (QF.map (𝟙 (fullUnionPair Y A B).right))
    rw [QF.map_id]
    infer_instance

def internalUnionHomologyIso (hA : IsOpen A) (hB : IsOpen B) (n : ℕ) :
    ((internalUnionPair Y A B).chainComplex coeff).homology n ≅
      ((fullUnionPair Y A B).chainComplex coeff).homology n := by
  let := internalComparison_quasiIso Y A B hA hB
  exact asIso (HomologicalComplex.homologyMap (SSetPair.chainComplexMap (internalComparison Y A B) coeff) n)
#print axioms internalComparison_quasiIso
#print axioms internalUnionHomologyIso
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
