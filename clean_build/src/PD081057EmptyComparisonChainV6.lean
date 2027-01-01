import PD081057AbsoluteCapCarrierV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

/-- Actual same-ambient pair morphism, using the explicit inclusion A union empty into A. -/
def originalEmptyPairMapV6 (Y : TopCat.{0}) (A : Set Y) :
    unionSmallPair Y A ∅ ⟶ TopPair.toSSetPair.obj (subsetPair Y A) :=
  publicUnionComparison Y A ∅ ≫ TopPair.toSSetPair.map
    (TopPair.ofSubsetMap (𝟙 Y) (show Set.MapsTo (𝟙 Y) (A ∪ ∅) A from by
      intro x hx
      change x ∈ A
      simpa only [Set.union_empty] using hx))

def originalEmptyComparisonV6 (Y : TopCat.{0}) (A : Set Y) :
    (unionSmallPair Y A ∅).chainComplex coeff ⟶ relativeChains Y A :=
  SSetPair.chainComplexMap (originalEmptyPairMapV6 Y A) coeff

theorem originalEmptyComparisonV6_projection (Y : TopCat.{0}) (A : Set Y) :
    (unionSmallPair Y A ∅).chainComplexπ coeff ≫ originalEmptyComparisonV6 Y A =
      (TopPair.toSSetPair.obj (subsetPair Y A)).chainComplexπ coeff := by
  have h := SSetPair.chainComplexπ_naturality coeff (originalEmptyPairMapV6 Y A)
  have hr : (originalEmptyPairMapV6 Y A).right = 𝟙 _ := rfl
  rw [hr] at h
  change SSet.chainComplexMap (𝟙 (TopPair.toSSetPair.obj (subsetPair Y A)).right) coeff ≫
    (TopPair.toSSetPair.obj (subsetPair Y A)).chainComplexπ coeff =
    (unionSmallPair Y A ∅).chainComplexπ coeff ≫ originalEmptyComparisonV6 Y A at h
  have hi : SSet.chainComplexMap (𝟙 (TopPair.toSSetPair.obj (subsetPair Y A)).right) coeff = 𝟙 _ :=
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff).map_id _
  rw [hi, Category.id_comp] at h
  exact h.symm

theorem originalEmptyComparisonV6_degree (Y : TopCat.{0}) (A : Set Y) (k : ℕ) :
    degreeπ (unionSmallPair Y A ∅) k ≫ (originalEmptyComparisonV6 Y A).f k =
      pairπ (subsetPair Y A) k := by
  exact congrArg (fun f => f.f k) (originalEmptyComparisonV6_projection Y A)

/-- The public quotient cap factors through the original relative AW cap via
its genuine comparison chain map. No assertion that this map is a chain iso. -/
theorem original_union_cap_empty_factor_v6 (Y : TopCat.{0}) (A : Set Y) (p q : ℕ)
    (a : (relativeChains Y A).X p ⟶ coeff) :
    unionCap Y A ∅ SC20.actual PD01Data.actual PD02Data.actual p q a =
      (originalEmptyComparisonV6 Y A).f (p+q) ≫
        relativeAWChains (subsetPair Y A) p q a ≫ pairπ (subsetPair Y ∅) q := by
  apply (cancel_epi (degreeπ (unionSmallPair Y A ∅) (p+q))).mp
  rw [original_relative_union_cap_square]
  rw [← Category.assoc, ← Category.assoc, originalEmptyComparisonV6_degree]
  simp only [Category.assoc]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
