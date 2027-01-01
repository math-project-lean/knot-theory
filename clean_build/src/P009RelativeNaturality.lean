import AD05_T_1059.ActualTotalSupport
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P009Relative
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059

variable {Y : Type} [TopologicalSpace Y]
variable {K L : (Singular (Y:=Y)).Subcomplex}
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y)

def smallLE (h : K ≤ L) : smallSpecies K U ≤ smallSpecies L U := by
  intro n s hs
  exact ⟨h n hs.1, hs.2⟩

def intersectionLE (h : K ≤ L) {n : ℕ} (l : actualOrderedLabels (ι:=ι) n) :
    actualIntersectionSpecies K U l ≤ actualIntersectionSpecies L U l := by
  intro q s hs
  exact ⟨⟨h q hs.1.1, hs.1.2⟩, hs.2⟩

def rowInclusion (h : K ≤ L) (n q : ℕ) :
    actualOrderedRow K U n q ⟶ actualOrderedRow L U n q :=
  Sigma.desc (fun l =>
    (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (intersectionLE U h l)) rationalCoeff).f q ≫
      Sigma.ι (fun e : actualOrderedLabels (ι:=ι) n =>
        (chains (actualIntersectionSpecies L U e)).X q) l)

theorem chainMap_comp {A B C : SSet} (f : A ⟶ B) (g : B ⟶ C) (q : ℕ) :
    (SSet.chainComplexMap (f ≫ g) rationalCoeff).f q =
      (SSet.chainComplexMap f rationalCoeff).f q ≫
        (SSet.chainComplexMap g rationalCoeff).f q := by
  change (((SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoeff).map (f ≫ g)).f q = _
  rw [Functor.map_comp, HomologicalComplex.comp_f]

theorem rowInclusion_vertical (h : K ≤ L) (n p q : ℕ) :
    rowInclusion U h n p ≫ actualVertical L U n p q =
      actualVertical K U n p q ≫ rowInclusion U h n q := by
  apply Sigma.hom_ext
  intro l
  simp only [rowInclusion, actualVertical, ← Category.assoc, Sigma.ι_comp_desc]
  simp only [Category.assoc, Sigma.ι_comp_desc]
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (fun t => t ≫ Sigma.ι
    (fun e : actualOrderedLabels (ι:=ι) n => (chains (actualIntersectionSpecies L U e)).X q) l)
    ((SSet.chainComplexMap (SSet.Subcomplex.homOfLE (intersectionLE U h l)) rationalCoeff).comm p q)

theorem intersection_face (h : K ≤ L) {n : ℕ}
    (l : actualOrderedLabels (ι:=ι) (n+1)) (j : Fin (n+1)) :
    SSet.Subcomplex.homOfLE (intersectionLE U h l) ≫ actualFaceInclusion L U l j =
      actualFaceInclusion K U l j ≫
        SSet.Subcomplex.homOfLE (intersectionLE U h (actualDeleteLabel l j)) := rfl

theorem rowInclusion_horizontal (h : K ≤ L) (n q : ℕ) :
    rowInclusion U h (n+1) q ≫ actualHorizontalBoundary L U n q =
      actualHorizontalBoundary K U n q ≫ rowInclusion U h n q := by
  apply Sigma.hom_ext
  intro l
  simp only [rowInclusion, actualHorizontalBoundary, ← Category.assoc, Sigma.ι_comp_desc]
  simp only [Category.assoc, Sigma.ι_comp_desc, Preadditive.comp_sum,
    Preadditive.comp_zsmul, Preadditive.sum_comp, Preadditive.zsmul_comp]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  rw [← Category.assoc, ← Category.assoc, ← chainMap_comp, ← chainMap_comp,
    intersection_face U h]

theorem row_generator_inclusion (h : K ≤ L) {n q : ℕ}
    (l : actualOrderedLabels (ι:=ι) n)
    (s : (actualIntersectionSpecies K U l).toSSet.obj (Opposite.op ⦋q⦌)) :
    actualRowGenerator K U q l s ≫ rowInclusion U h n q =
      actualRowGenerator L U q l ⟨s.val, intersectionLE U h l _ s.property⟩ := by
  unfold actualRowGenerator
  rw [Category.assoc]
  simp only [rowInclusion, Sigma.ι_comp_desc]
  rw [← Category.assoc, SSet.ι_chainComplexMap_f]
  rfl

def rowRetraction (h : K ≤ L) (n q : ℕ) :
    actualOrderedRow L U n q ⟶ actualOrderedRow K U n q := by
  classical
  exact Sigma.desc (fun l => Sigma.desc (fun s :
    (actualIntersectionSpecies L U l).toSSet.obj (Opposite.op ⦋q⦌) =>
      if hs : s.val ∈ (actualIntersectionSpecies K U l).obj (Opposite.op ⦋q⦌) then
        actualRowGenerator K U q l ⟨s.val, hs⟩ else 0))

theorem rowInclusion_retraction (h : K ≤ L) (n q : ℕ) :
    rowInclusion U h n q ≫ rowRetraction U h n q = 𝟙 _ := by
  apply actual_row_hom_ext K U
  intro l s
  rw [← Category.assoc, row_generator_inclusion]
  simp [rowRetraction, actualRowGenerator, Category.assoc, SSet.ιChainComplex, s.property]

instance rowInclusion_mono (h : K ≤ L) (n q : ℕ) : Mono (rowInclusion U h n q) := by
  have : IsSplitMono (rowInclusion U h n q) :=
    IsSplitMono.mk' ⟨rowRetraction U h n q, rowInclusion_retraction U h n q⟩
  infer_instance

def totalInclusionLinear (h : K ≤ L) (N : ℕ) : actualTotal K U N →ₗ[ℚ] actualTotal L U N :=
  LinearMap.pi (fun a => (rowInclusion U h (a.val.1+1) a.val.2).hom.comp (LinearMap.proj a))

theorem totalInclusion_d (h : K ≤ L) (N : ℕ) (c : actualTotal K U (N+1)) :
    actualTotalD L U N (totalInclusionLinear U h (N+1) c) =
      totalInclusionLinear U h N (actualTotalD K U N c) := by
  funext a
  have hh := ConcreteCategory.congr_hom
    (rowInclusion_horizontal U h (a.val.1+1) a.val.2) (c (actualDiagonalH a))
  have hv := ConcreteCategory.congr_hom
    (rowInclusion_vertical U h (a.val.1+1) (a.val.2+1) a.val.2) (c (actualDiagonalV a))
  change _ + ((-1 : ℤ)^a.val.1) • _ =
    (rowInclusion U h (a.val.1+1) a.val.2).hom (_ + ((-1 : ℤ)^a.val.1) • _)
  rw [map_add, map_zsmul]
  exact congrArg₂ (fun x y => x + ((-1 : ℤ)^a.val.1) • y) hh hv

def totalInclusion (h : K ≤ L) : actualTotalChain K U ⟶ actualTotalChain L U where
  f n := ModuleCat.ofHom (totalInclusionLinear U h n)
  comm' i j hij := by
    change j+1=i at hij
    subst i
    rw [actual_total_chain_d, actual_total_chain_d]
    apply ConcreteCategory.hom_ext
    intro c
    exact totalInclusion_d U h j c

instance totalInclusion_f_mono (h : K ≤ L) (N : ℕ) : Mono ((totalInclusion U h).f N) := by
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y hxy
  funext a
  have hh := congrFun hxy a
  exact (ModuleCat.mono_iff_injective (rowInclusion U h (a.val.1+1) a.val.2)).mp inferInstance hh

instance totalInclusion_mono (h : K ≤ L) : Mono (totalInclusion U h) :=
  HomologicalComplex.mono_of_mono_f _ (fun _ => inferInstance)

def smallInclusion (h : K ≤ L) : chains (smallSpecies K U) ⟶ chains (smallSpecies L U) :=
  SSet.chainComplexMap (SSet.Subcomplex.homOfLE (smallLE U h)) rationalCoeff

theorem readback_natural (h : K ≤ L) (q : ℕ) :
    rowInclusion U h 0 q ≫ actualRowAugmentationReadback L U q =
      actualRowAugmentationReadback K U q ≫ (smallInclusion U h).f q := by
  apply Sigma.hom_ext
  intro l
  simp only [rowInclusion, actualRowAugmentationReadback, ← Category.assoc,
    Sigma.ι_comp_desc]
  rw [Category.assoc, Sigma.ι_comp_desc]
  unfold smallInclusion
  rw [← chainMap_comp, ← chainMap_comp]
  rfl

theorem augmentation_natural (h : K ≤ L) (q : ℕ) :
    rowInclusion U h 1 q ≫ actualTotalAugmentation L U q =
      actualTotalAugmentation K U q ≫ (smallInclusion U h).f q := by
  unfold actualTotalAugmentation
  rw [← Category.assoc, rowInclusion_horizontal, Category.assoc,
    readback_natural, ← Category.assoc]

theorem total_augmentation_natural (h : K ≤ L) :
    totalInclusion U h ≫ actualTotalToSmall L U =
      actualTotalToSmall K U ≫ smallInclusion U h := by
  ext q c
  exact ConcreteCategory.congr_hom (augmentation_natural U h q)
    (c (actualDiagonalZero q))

instance smallInclusion_mono (h : K ≤ L) : Mono (smallInclusion U h) := by
  exact inferInstanceAs (Mono (SSet.chainComplexMap
    (SSetPair.of (SSet.Subcomplex.homOfLE (smallLE U h))).hom rationalCoeff))

#print axioms totalInclusion
#print axioms total_augmentation_natural
#print axioms totalInclusion_mono

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P009Relative
