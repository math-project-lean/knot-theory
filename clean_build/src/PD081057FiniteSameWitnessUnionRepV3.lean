import PD081057SameLiftLiteralUnionCapChainV2
import PD081057FourCellLiteralUnionCycleReadback
import PD081057OrdinaryUnionHomologyReadback
import PD081057OrdinaryCyclesFromSignedMiddleV2
import PD081057SameLiftSignedLocalBoundaries

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set CategoryTheory CategoryTheory.Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

private abbrev finiteRepLeft {Y : TopCat.{0}} (K L : Set Y) :
    PD05.supportChains K ⟶ (PD05.actualSmallSupportRow K L).X₂ := biprod.inl

private abbrev finiteRepRight {Y : TopCat.{0}} (K L : Set Y) :
    PD05.supportChains L ⟶ (PD05.actualSmallSupportRow K L).X₂ := biprod.inr

private abbrev finiteRepB {Y : TopCat.{0}} (K L : Set Y) (p : ℕ)
    (beta : ((PD05.ambientSupportSmallPair K L).chainComplex coeff).X (p+1) ⟶ coeff) :
    (awQChains Y).X (p+1) ⟶ coeff :=
  ((PD05.ambientSupportSmallPair K L).chainComplexπ coeff).f (p+1) ≫ beta

/-- On one exact finite-support lift and one exact closed four-cell input,
the original ordinary connecting map sends the local closed γ cap to the
signed cap cycle of the same actual sum-relative β. The comparison inverse
for β is a separate step. -/
theorem actual_finite_same_witness_union_delta
    (Y : TopCat.{0}) (K L U V : Set Y)
    (hKclosed : IsClosed K) (hLclosed : IsClosed L) (hUopen : IsOpen U) (hVopen : IsOpen V)
    (hKU : K ⊆ U) (hLV : L ⊆ V) (p q : ℕ)
    (a : (dualSupportRow K L).X₂.X p)
    (beta : ((PD05.ambientSupportSmallPair K L).chainComplex coeff).X (p+1) ⟶ coeff)
    (hK : (awQChains Y).d (p+1) p ≫
      ((((qSubsetPair Kᶜ).chainComplexπ coeff ≫ finiteRepLeft K L).f p) ≫ a) =
      finiteRepB K L p beta)
    (hL : (awQChains Y).d (p+1) p ≫
      ((((qSubsetPair Lᶜ).chainComplexπ coeff ≫ finiteRepRight K L).f p) ≫ a) =
      finiteRepB K L p beta)
    (γ : (relQ (subsetPair Y (K ∪ L)ᶜ)).X p ⟶ coeff)
    (hγ : (relQ (subsetPair Y (K ∪ L)ᶜ)).d (p+1) p ≫ γ = 0)
    (hΓ : pairπ (subsetPair Y (K ∪ L)ᶜ) p ≫ γ =
      (show (awQChains Y).X p ⟶ coeff from
        (((qSubsetPair Kᶜ).chainComplexπ coeff ≫ finiteRepLeft K L).f p) ≫ a) -
      (show (awQChains Y).X p ⟶ coeff from
        (((qSubsetPair Lᶜ).chainComplexπ coeff ≫ finiteRepRight K L).f p) ≫ a))
    (c : (actualFourCellChains Y K L U V).X (p+q+1))
    (hc : ((actualFourCellChains Y K L U V).d (p+q+1) (p+q)).hom c = 0)
    (vY : (awQChains Y).homology (p+q+1))
    (hcv : (HomologicalComplex.homologyMap (actualFourCellForget Y K L U V) (p+q+1)).hom
       (((actualFourCellChains Y K L U V).homologyπ (p+q+1)).hom
         ((actualFourCellChains Y K L U V).moduleCatCyclesMk c (p+q) (by simp) hc)) = vY) :
    let aK : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff := (finiteRepLeft K L).f p ≫ a
    let aL : (relQ (subsetPair Y Lᶜ)).X p ⟶ coeff := (finiteRepRight K L).f p ≫ a
    let beta0 : ((unionSmallPair Y Kᶜ Lᶜ).chainComplex coeff).X (p+1) ⟶ coeff := beta
    let c' := (complexCast (actualFourCellChains Y K L U V)
      (by omega : p+q+1 = (p+1)+q)).hom c
    let _u := (actualLocalCapMap Y K U p (q+1) aK).hom
      (((actualFourToLocalLeft Y K L U V).f (p+(q+1))).hom c)
    let _v := (actualLocalCapMap Y L V p (q+1) aL).hom
      (((actualFourToLocalRight Y K L U V).f (p+(q+1))).hom c)
    let b := (actualFourSumCapMap Y K L U V (p+1) q beta0).hom c'
    ∃ bC : (actualOrdinarySmallRow Y U V).X₁.cycles q,
      ((actualOrdinarySmallRow Y U V).X₁.iCycles q).hom bC = ((-1 : ℤ)^(p+1)) • b ∧
      (actualOpenOrdinaryBoundary Y U V hUopen hVopen q).hom
        ((actualLocalAbsoluteGradedCap Y (K ∪ L) (U ∪ V) (hKclosed.union hLclosed)
          (hUopen.union hVopen) (Set.union_subset_union hKU hLV) p (q+1) γ hγ).hom vY) =
        ((actualOrdinarySmallRow Y U V).X₁.homologyπ q).hom bC := by
  let S := actualOrdinarySmallRow Y U V
  let C := awQChains (actualUnionTop Y U V)
  let T := actualOrdinaryChainToLiteralUnion Y U V
  let aK : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff := (finiteRepLeft K L).f p ≫ a
  let aL : (relQ (subsetPair Y Lᶜ)).X p ⟶ coeff := (finiteRepRight K L).f p ≫ a
  let beta0 : ((unionSmallPair Y Kᶜ Lᶜ).chainComplex coeff).X (p+1) ⟶ coeff := beta
  let u := (actualLocalCapMap Y K U p (q+1) aK).hom
    (((actualFourToLocalLeft Y K L U V).f (p+(q+1))).hom c)
  let v := (actualLocalCapMap Y L V p (q+1) aL).hom
    (((actualFourToLocalRight Y K L U V).f (p+(q+1))).hom c)
  let b := (actualFourSumCapMap Y K L U V (p+1) q beta0).hom
    ((complexCast (actualFourCellChains Y K L U V)
      (by omega : p+q+1 = (p+1)+q)).hom c)
  let mid := actualOrdinarySignedMiddleChain Y U V (q+1) u v
  let sB := ((-1 : ℤ)^(p+1)) • b
  rcases actual_same_lift_signed_local_boundaries Y K L U V p q a beta hK hL c hc with
    ⟨hbU,hbV⟩
  have hm : (S.f.f q).hom sB = (S.X₂.d (q+1) q).hom mid :=
    actual_ordinary_signed_middle_boundary Y U V q u v sB hbU hbV
  obtain ⟨z,bC,hz,hbC,hδ⟩ :=
    actual_ordinary_open_delta_from_signed_middle Y U V hUopen hVopen q mid sB hm
  have hnext : (ComplexShape.down ℕ).next (p+(q+1)) = p+q := by
    change (ComplexShape.down ℕ).next (p+q+1) = p+q
    simp
  obtain ⟨w,hw,hwH⟩ := actual_four_literal_union_cycle_readback Y K L U V
    hKclosed hLclosed hUopen hVopen hKU hLV p (q+1) (p+q) hnext γ hγ c hc
  let cap := actualLocalAbsoluteGradedCap Y (K ∪ L) (U ∪ V) (hKclosed.union hLclosed)
    (hUopen.union hVopen) (Set.union_subset_union hKU hLV) p (q+1) γ hγ
  have hwV : cap.hom vY = (C.homologyπ (q+1)).hom w := by
    change cap.hom ((HomologicalComplex.homologyMap (actualFourCellForget Y K L U V) (p+q+1)).hom
      (((actualFourCellChains Y K L U V).homologyπ (p+q+1)).hom
        ((actualFourCellChains Y K L U V).moduleCatCyclesMk c (p+q) (by simp) hc))) =
        (C.homologyπ (q+1)).hom w at hwH
    exact (congrArg cap.hom hcv).symm.trans hwH
  have hin := actual_same_lift_literal_union_cap_chain Y K L U V p q a γ hΓ c
  change (T.f (q+1)).hom ((S.g.f (q+1)).hom mid) = _ at hin
  change (S.X₃.iCycles (q+1)).hom z = (S.g.f (q+1)).hom mid at hz
  have hZ := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i T (q+1)) z
  change (C.iCycles (q+1)).hom ((HomologicalComplex.cyclesMap T (q+1)).hom z) =
    (T.f (q+1)).hom ((S.X₃.iCycles (q+1)).hom z) at hZ
  have hi : Function.Injective (C.iCycles (q+1)).hom :=
    (ModuleCat.mono_iff_injective (C.iCycles (q+1))).mp inferInstance
  have hwz : (HomologicalComplex.cyclesMap T (q+1)).hom z = w :=
    hi (hZ.trans ((congrArg (T.f (q+1)).hom hz).trans (hin.trans hw)))
  have hπ := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality T (q+1)) z
  change (HomologicalComplex.homologyMap T (q+1)).hom ((S.X₃.homologyπ (q+1)).hom z) =
    (C.homologyπ (q+1)).hom ((HomologicalComplex.cyclesMap T (q+1)).hom z) at hπ
  have hComp := ConcreteCategory.congr_hom
    (actual_ordinary_union_homology_comparison_readback Y U V hUopen hVopen (q+1))
    ((S.X₃.homologyπ (q+1)).hom z)
  change ((actualAmbientSmallUnionHomologyIso Y U V hUopen hVopen (q+1)).hom).hom
    ((S.X₃.homologyπ (q+1)).hom z) =
    (HomologicalComplex.homologyMap T (q+1)).hom ((S.X₃.homologyπ (q+1)).hom z) at hComp
  have hSame := hComp.trans (hπ.trans ((congrArg (C.homologyπ (q+1)).hom hwz).trans hwV.symm))
  let δ := actualOpenOrdinaryBoundary Y U V hUopen hVopen q
  exact ⟨bC,hbC,(congrArg δ.hom hSame.symm).trans hδ⟩

#print axioms actual_finite_same_witness_union_delta

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
