import AD05_H_1051.ActualOrderedPresentCancellationV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051
open SC20Actual AD02Reentry1015 AD03Reentry1023
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y)

def actualEmptyLabel : actualOrderedLabels (ι:=ι) 0 :=
 OrderEmbedding.ofStrictMono (fun j => Fin.elim0 j) (by intro j; exact Fin.elim0 j)

def actualSmallToEmpty : (smallSpecies K U).toSSet ⟶
 (actualIntersectionSpecies K U (actualEmptyLabel (ι:=ι))).toSSet :=
 SSet.Subcomplex.homOfLE (by
  intro m s hs
  exact ⟨hs,fun _ j => Fin.elim0 j⟩)

def actualEmptyRowMap (q : ℕ) : (chains (smallSpecies K U)).X q ⟶ actualOrderedRow K U 0 q :=
 (SSet.chainComplexMap (actualSmallToEmpty K U) rationalCoeff).f q ≫
 Sigma.ι (fun l : actualOrderedLabels (ι:=ι) 0 => (chains (actualIntersectionSpecies K U l)).X q) actualEmptyLabel

def actualIntersectionToSmall {n : ℕ} (l : actualOrderedLabels (ι:=ι) n) :
 (actualIntersectionSpecies K U l).toSSet ⟶ (smallSpecies K U).toSSet :=
 SSet.Subcomplex.homOfLE (by intro m s hs; exact hs.1)

theorem actual_intersection_to_small_original {n : ℕ} (l : actualOrderedLabels (ι:=ι) n) :
 actualIntersectionToSmall K U l = supportForget (smallSpecies K U) (actualLabelIntersection U l) := rfl

def actualRowAugmentationReadback (q : ℕ) : actualOrderedRow K U 0 q ⟶ (chains (smallSpecies K U)).X q :=
 Sigma.desc (fun l => (SSet.chainComplexMap (actualIntersectionToSmall K U l) rationalCoeff).f q)

theorem actual_empty_map_generator {q : ℕ} (s : (smallSpecies K U).toSSet.obj (Opposite.op ⦋q⦌)) :
 (smallSpecies K U).toSSet.ιChainComplex (R:=rationalCoeff) s ≫ actualEmptyRowMap K U q =
 actualRowGenerator K U q actualEmptyLabel ((actualSmallToEmpty K U).app (Opposite.op ⦋q⦌) s) := by
 unfold actualEmptyRowMap
 rw [←Category.assoc,SSet.ι_chainComplexMap_f]
 rfl

theorem actual_empty_readback_generator {q : ℕ} (l : actualOrderedLabels (ι:=ι) 0)
 (s : (actualIntersectionSpecies K U l).toSSet.obj (Opposite.op ⦋q⦌)) :
 actualRowGenerator K U q l s ≫ actualRowAugmentationReadback K U q =
 (smallSpecies K U).toSSet.ιChainComplex (R:=rationalCoeff) (actualSmallOfIntersection K U q l s) := by
 unfold actualRowGenerator
 rw [Category.assoc]
 simp only [actualRowAugmentationReadback,Sigma.ι_comp_desc]
 rw [SSet.ι_chainComplexMap_f]
 rfl

theorem actual_empty_map_readback (q : ℕ) :
 actualEmptyRowMap K U q ≫ actualRowAugmentationReadback K U q = 𝟙 _ := by
 apply (smallSpecies K U).toSSet.chainComplex_hom_ext
 intro s
 rw [←Category.assoc,actual_empty_map_generator,actual_empty_readback_generator,Category.comp_id]
 rfl

theorem actual_empty_readback_map (q : ℕ) :
 actualRowAugmentationReadback K U q ≫ actualEmptyRowMap K U q = 𝟙 _ := by
 apply actual_row_hom_ext K U
 intro l s
 rw [←Category.assoc,actual_empty_readback_generator,actual_empty_map_generator,Category.comp_id]
 apply actual_row_generator_congr K U
 · ext j
   exact Fin.elim0 j
 · rfl
#print axioms actualEmptyLabel
#print axioms actualSmallToEmpty
#print axioms actualEmptyRowMap
#print axioms actualIntersectionToSmall
#print axioms actual_intersection_to_small_original
#print axioms actualRowAugmentationReadback
#print axioms actual_empty_map_generator
#print axioms actual_empty_readback_generator
#print axioms actual_empty_map_readback
#print axioms actual_empty_readback_map
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051
