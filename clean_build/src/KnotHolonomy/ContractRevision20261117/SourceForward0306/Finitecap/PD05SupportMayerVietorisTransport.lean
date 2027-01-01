import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ActualSmallRowComplex
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05AmbientSmallPairIso
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open DG01 DG01.RationalCap
variable {X : Type} [TopologicalSpace X] (K L : Set X)
local notation "P" => smallIntersectionPair K L
local notation "Q" => ambientSupportSmallPair K L
local notation "S" => TopCat.toSSet.obj (TopCat.of X)

def ambientSmallToFull :
    (Q).chainComplex coeff ⟶ supportChains (K ∩ L) :=
  SSetPair.chainComplexMap (ambientSupportPairIso K L).inv coeff ≫ smallToFullSupportChains K L

theorem ambientSmallToFull_π :
    (Q).chainComplexπ coeff ≫ ambientSmallToFull K L =
      (fullIntersectionPair K L).chainComplexπ coeff := by
  have h := SSetPair.chainComplexπ_naturality coeff (ambientSupportPairIso K L).inv
  change QF.map (𝟙 (S)) ≫ (P).chainComplexπ coeff = _ at h
  rw [QF.map_id,Category.id_comp] at h
  unfold ambientSmallToFull
  rw [←Category.assoc,←h,smallToFullSupportChains_π]

theorem ambientSmallSupportF_full : smallSupportF K L ≫ ambientSmallToFull K L = nativeChainF K L := by
  apply biprod.hom_ext'
  · simp only [smallSupportF,nativeChainF,biprod.inl_desc_assoc,biprod.inl_desc]
    apply (cancel_epi ((qSubsetPair Kᶜ).chainComplexπ coeff)).mp
    rw [←Category.assoc,leftProjection_toSmall,ambientSmallToFull_π,restrictionProjection]
  · simp only [smallSupportF,nativeChainF,biprod.inr_desc_assoc,biprod.inr_desc]
    apply (cancel_epi ((qSubsetPair Lᶜ).chainComplexπ coeff)).mp
    rw [←Category.assoc,rightProjection_toSmall,ambientSmallToFull_π,restrictionProjection]

theorem actualAmbientSupportHomologyIso_hom (hK : IsClosed K) (hL : IsClosed L) (n : ℕ) :
    (actualAmbientSupportHomologyIso K L hK hL n).hom =
      HomologicalComplex.homologyMap (ambientSmallToFull K L) n := by
  exact (((HomologicalComplex.homologyFunctor _ _ n).map_comp _ _).symm)

#print axioms ambientSmallSupportF_full
#print axioms actualAmbientSupportHomologyIso_hom
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
