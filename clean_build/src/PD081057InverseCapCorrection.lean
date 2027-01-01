import PD081057IntersectionInverseCorrectionV2
import PD081057FourCellRepresentativeCorrectionV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024 PD07Reentry1056

/-- Literal cochain readback from the original dual support row, not a new
identification of the sum and union quotient. -/
abbrev actualSumRowCochain (Y : TopCat.{0}) (K L : Set Y) (p : ℕ)
    (z : (dualSupportRow K L).X₁.X p) :
    ((unionSmallPair Y Kᶜ Lᶜ).chainComplex coeff).X p ⟶ coeff := z

theorem actual_inverse_cap_correction (Y : TopCat.{0}) (K L U V : Set Y)
    (hK : IsClosed K) (hL : IsClosed L) (p : ℕ)
    (b : (dualSupportRow K L).X₁.cycles (p+1)) :
    let F := (TauCeti.ChainComplex.linearYonedaFunctor ℚ coeff).map
      (PD05.ambientSmallToFull K L).op
    ∃ (a : (relativeCochains Y (K ∩ L)ᶜ).X (p+1))
      (ha : (relativeCochains Y (K ∩ L)ᶜ).d (p+1) (p+2) a = 0),
      (relativeCochains Y (K ∩ L)ᶜ).homologyπ (p+1)
        ((relativeCochains Y (K ∩ L)ᶜ).moduleCatCyclesMk a (p+2) (by simp) ha) =
          (supportIntersectionComparisonIso K L hK hL (p+1)).inv
            ((dualSupportRow K L).X₁.homologyπ (p+1) b) ∧
      ∀ (q : ℕ) (c : (actualFourCellChains Y K L U V).X (p+q+1)),
        (actualFourCellChains Y K L U V).d (p+q+1) (p+q) c = 0 →
        ∃ w : (awQChains (subsetPair Y (U ∩ V)).left).X (q+1),
          (awQChains (subsetPair Y (U ∩ V)).left).d (q+1) q w =
            actualFourSumCapMap Y K L U V (p+1) q
              (actualSumRowCochain Y K L (p+1) ((dualSupportRow K L).X₁.iCycles (p+1) b))
              (complexCast (actualFourCellChains Y K L U V) (by omega : p+q+1=(p+1)+q) c) -
            actualFourSumCapMap Y K L U V (p+1) q
              (actualSumRowCochain Y K L (p+1) (F.f (p+1) a))
              (complexCast (actualFourCellChains Y K L U V) (by omega : p+q+1=(p+1)+q) c) := by
  dsimp only
  obtain ⟨a,ha,he,ell,hell⟩ := actual_intersection_inverse_correction Y K L hK hL p b
  refine ⟨a,ha,he,?_⟩
  intro q c hc
  let F := (TauCeti.ChainComplex.linearYonedaFunctor ℚ coeff).map
    (PD05.ambientSmallToFull K L).op
  let aa := actualSumRowCochain Y K L (p+1) (F.f (p+1) a)
  let bb := actualSumRowCochain Y K L (p+1) ((dualSupportRow K L).X₁.iCycles (p+1) b)
  let ll := actualSumRowCochain Y K L p ell
  have hraw : ((unionSmallPair Y Kᶜ Lᶜ).chainComplex coeff).d (p+1) p ≫ ll = bb-aa := by
    exact hell
  have hab : bb = aa + ((unionSmallPair Y Kᶜ Lᶜ).chainComplex coeff).d (p+1) p ≫ ll := by
    rw [hraw]
    abel
  exact actual_four_representative_correction Y K L U V p q aa bb ll hab c hc
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
