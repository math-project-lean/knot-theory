import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05AmbientSignedSupportRow
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open DG01 DG01.RationalCap
variable {X : Type} [TopologicalSpace X] (K L : Set X)

theorem leftProjection_toSmall :
    ((qSubsetPair Kᶜ).chainComplexπ coeff) ≫
      SSetPair.chainComplexMap (leftSupportToSmall K L) coeff =
    (ambientSupportSmallPair K L).chainComplexπ coeff := by
  have h := SSetPair.chainComplexπ_naturality coeff (leftSupportToSmall K L)
  change QF.map (𝟙 (TopCat.toSSet.obj (TopCat.of X))) ≫
    (ambientSupportSmallPair K L).chainComplexπ coeff = _ at h
  rw [QF.map_id,Category.id_comp] at h
  exact h.symm

theorem rightProjection_toSmall :
    ((qSubsetPair Lᶜ).chainComplexπ coeff) ≫
      SSetPair.chainComplexMap (rightSupportToSmall K L) coeff =
    (ambientSupportSmallPair K L).chainComplexπ coeff := by
  have h := SSetPair.chainComplexπ_naturality coeff (rightSupportToSmall K L)
  change QF.map (𝟙 (TopCat.toSSet.obj (TopCat.of X))) ≫
    (ambientSupportSmallPair K L).chainComplexπ coeff = _ at h
  rw [QF.map_id,Category.id_comp] at h
  exact h.symm

theorem restrictionProjection {A B : Set X} (h : B ⊆ A) :
    (qSubsetPair Aᶜ).chainComplexπ coeff ≫ supportRestrictChain h =
      (qSubsetPair Bᶜ).chainComplexπ coeff := by
  have e := SSetPair.chainComplexπ_naturality coeff (TopPair.toSSetPair.map (supportRestrictPair h))
  change QF.map (TopCat.toSSet.map (𝟙 (TopCat.of X))) ≫ (qSubsetPair Bᶜ).chainComplexπ coeff = _ at e
  rw [TopCat.toSSet.map_id,QF.map_id,Category.id_comp] at e
  exact e.symm

theorem nativeChainT_smallSupportF_zero :
    nativeChainT K L ≫ smallSupportF K L = 0 := by
  apply (cancel_epi ((qSubsetPair (K ∪ L)ᶜ).chainComplexπ coeff)).mp
  simp only [nativeChainT,smallSupportF,biprod.lift_desc,Preadditive.neg_comp,
    Preadditive.comp_add,Preadditive.comp_neg,comp_zero]
  rw [←Category.assoc,restrictionProjection,leftProjection_toSmall,
    ←Category.assoc,restrictionProjection,rightProjection_toSmall,add_neg_cancel]

def actualSmallSupportRow := ShortComplex.mk (nativeChainT K L) (smallSupportF K L)
  (nativeChainT_smallSupportF_zero K L)

#print axioms nativeChainT_smallSupportF_zero
#print axioms actualSmallSupportRow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
