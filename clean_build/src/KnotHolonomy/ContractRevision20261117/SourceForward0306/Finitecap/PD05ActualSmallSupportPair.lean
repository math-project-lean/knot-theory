import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05OpenComplementSmallComparison
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Limits TopCat
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open DG01 DG01.RationalCap
variable {X : Type} [TopologicalSpace X]

/-- The true support intersection pair has the whole complement as denominator. -/
abbrev fullIntersectionPair (K L : Set X) : SSetPair.{0} := qSubsetPair ((K ∩ L)ᶜ)

def smallIntersectionPair (K L : Set X) : SSetPair.{0} :=
  MorphismProperty.Arrow.mk ((smallUnionDenominator K L).ι ≫ (fullIntersectionPair K L).hom)
    (show Mono ((smallUnionDenominator K L).ι ≫ (fullIntersectionPair K L).hom) by infer_instance)

/-- Literal map of pairs, identity on the ambient singular simplicial set. -/
def smallToFullIntersection (K L : Set X) : smallIntersectionPair K L ⟶ fullIntersectionPair K L :=
  SSetPair.homMk (smallUnionDenominator K L).ι (𝟙 _) (by
    change _ = ((smallUnionDenominator K L).ι ≫ (fullIntersectionPair K L).hom) ≫ 𝟙 _
    rw [Category.comp_id])

def smallToFullSupportChains (K L : Set X) :
    (smallIntersectionPair K L).chainComplex coeff ⟶ supportChains (K ∩ L) :=
  SSetPair.chainComplexMap (smallToFullIntersection K L) coeff

theorem smallToFullSupportChains_π (K L : Set X) :
    (smallIntersectionPair K L).chainComplexπ coeff ≫ smallToFullSupportChains K L =
      (fullIntersectionPair K L).chainComplexπ coeff := by
  have h := SSetPair.chainComplexπ_naturality coeff (smallToFullIntersection K L)
  change SSet.chainComplexMap (𝟙 (fullIntersectionPair K L).right) coeff ≫ _ = _ at h
  have idmap : SSet.chainComplexMap (𝟙 (fullIntersectionPair K L).right) coeff = 𝟙 _ :=
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff).map_id _
  rw [idmap,Category.id_comp] at h
  exact h.symm

#print axioms smallIntersectionPair
#print axioms smallToFullSupportChains_π
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
