import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05SignedPushoutDegrees
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05PairDegreeQuotient
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05ActualSmallRowComplex
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Limits TopCat Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open DG01 DG01.RationalCap DG08.CurrentMVShortExact DG08.CurrentSphereMVPushout
variable {X : Type} [TopologicalSpace X] (K L : Set X) (n : ℕ)
local notation "D" => ambientSmallDenominator (X:=TopCat.of X) K L

theorem pairDegreeProjection_ker_eq_range (P : SSetPair.{0}) :
    ((P.chainComplexπ coeff).f n).hom.ker = LinearMap.range ((QF.map P.hom).f n).hom := by
  ext x
  exact pairDegreeProjection_zero_iff P n x

theorem actualDenominatorRanges :
    LinearMap.range ((QF.map (qSubsetPair (K ∪ L)ᶜ).hom).f n).hom =
      LinearMap.range ((QF.map (qSubsetPair Kᶜ).hom).f n).hom ⊓
      LinearMap.range ((QF.map (qSubsetPair Lᶜ).hom).f n).hom ∧
    LinearMap.range ((QF.map (ambientSupportSmallPair K L).hom).f n).hom =
      LinearMap.range ((QF.map (qSubsetPair Kᶜ).hom).f n).hom ⊔
      LinearMap.range ((QF.map (qSubsetPair Lᶜ).hom).f n).hom := by
  let ps := currentSmallCoverChainPushout (X:=TopCat.of X) Kᶜ Lᶜ
  let h := currentSmallCoverChainShortExact (X:=TopCat.of X) Kᶜ Lᶜ
  let j := QF.map (D).ι
  have KL : QF.map (leftSmallDenomMap K L) ≫ j = QF.map (qSubsetPair Kᶜ).hom := by
    exact (QF.map_comp _ _).symm.trans
      (congrArg QF.map (toSmallSingularSubcomplex_ι (X:=TopCat.of X) _ _))
  have LL : QF.map (rightSmallDenomMap K L) ≫ j = QF.map (qSubsetPair Lᶜ).hom := by
    exact (QF.map_comp _ _).symm.trans
      (congrArg QF.map (toSmallSingularSubcomplex_ι (X:=TopCat.of X) _ _))
  let a₀ := toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s:=Kᶜ) (t:=Lᶜ))))
  have U : a₀ ≫ (qSubsetPair Kᶜ).hom =
    toSSet.map (ofHom (ContinuousMap.subtypeVal (Kᶜ ∩ Lᶜ))) := by
    change toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s:=Kᶜ) (t:=Lᶜ)))) ≫
      toSSet.map (ofHom (ContinuousMap.subtypeVal Kᶜ)) = _
    rw [←toSSet.map_comp]
    rfl
  letI Jmono : Mono j := qChainsMap_mono (D).ι
  have JmonoN : Mono (j.f n) :=
    inferInstanceAs (Mono ((HomologicalComplex.eval _ _ n).map j))
  have hi := degreeSignedPushout_range_inf ps.toCommSq h n j
    ((ModuleCat.mono_iff_injective (j.f n)).mp JmonoN)
  have hs := degreeSignedPushout_range_sup ps.toCommSq h n j
  change _ = LinearMap.range ((QF.map (leftSmallDenomMap K L) ≫ j).f n).hom ⊓ _ at hi
  change LinearMap.range ((QF.map a₀ ≫ QF.map (leftSmallDenomMap K L) ≫ j).f n).hom =
    _ ⊓ LinearMap.range ((QF.map (rightSmallDenomMap K L) ≫ j).f n).hom at hi
  change _ = LinearMap.range ((QF.map (leftSmallDenomMap K L) ≫ j).f n).hom ⊔
    LinearMap.range ((QF.map (rightSmallDenomMap K L) ≫ j).f n).hom at hs
  rw [KL,LL,←QF.map_comp,U] at hi
  rw [KL,LL] at hs
  refine ⟨?_,hs⟩
  change LinearMap.range
    ((QF.map (toSSet.map (ofHom (ContinuousMap.subtypeVal ((K ∪ L)ᶜ))))).f n).hom = _
  rw [Set.compl_union]
  exact hi

#print axioms actualDenominatorRanges
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
