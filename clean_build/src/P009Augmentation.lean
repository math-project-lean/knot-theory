import P009HomologyBridge
import AD05_T_1059.ActualFillingInjection

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false

open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P009Augmentation
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059

variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] [WellFoundedLT ι] (U : ι → Set Y)

/-- The original finite total chase proves the actual augmentation is a quasi-isomorphism. -/
instance actualTotalToSmall_quasiIso : QuasiIso (actualTotalToSmall K U) := by
  apply P009Bridge.quasiIso_of_cycle_boundary_witnesses
  · intro n y hy
    obtain ⟨x, hx, he⟩ := actual_cycle_onto K U n y hy
    refine ⟨x, hx, 0, ?_⟩
    change y - actualTotalE K U n x = _
    rw [he, sub_self, map_zero]
  · intro n x hx b hb
    obtain ⟨a, ha, _⟩ := actual_filling_injection K U n x hx b hb
    refine ⟨a, ?_⟩
    exact (ConcreteCategory.congr_hom (actual_total_chain_d K U n) a).trans ha

/-- The homology isomorphism is induced by the same original augmentation chain map. -/
def actualAugmentationHomologyIso (n : ℕ) :
    (actualTotalChain K U).homology n ≅ (chains (smallSpecies K U)).homology n :=
  asIso (HomologicalComplex.homologyMap (actualTotalToSmall K U) n)

theorem actualAugmentationHomologyIso_hom (n : ℕ) :
    (actualAugmentationHomologyIso K U n).hom =
      HomologicalComplex.homologyMap (actualTotalToSmall K U) n := rfl

theorem actualAugmentationHomologyIso_hom_inv (n : ℕ) :
    HomologicalComplex.homologyMap (actualTotalToSmall K U) n ≫
      (actualAugmentationHomologyIso K U n).inv = 𝟙 _ :=
  (actualAugmentationHomologyIso K U n).hom_inv_id

theorem actualAugmentationHomologyIso_inv_hom (n : ℕ) :
    (actualAugmentationHomologyIso K U n).inv ≫
      HomologicalComplex.homologyMap (actualTotalToSmall K U) n = 𝟙 _ :=
  (actualAugmentationHomologyIso K U n).inv_hom_id

/-- The supplied filler maps to the GIVEN small filling, in every degree including zero. -/
theorem actualAugmentationFilling (n : ℕ) (c : (actualTotalChain K U).X n)
    (hc : ((actualTotalChain K U).d n (n-1)).hom c = 0)
    (b : (chains (smallSpecies K U)).X (n+1))
    (hb : ((chains (smallSpecies K U)).d (n+1) n).hom b =
      ((actualTotalToSmall K U).f n).hom c) :
    ∃ a : (actualTotalChain K U).X (n+1),
      ((actualTotalChain K U).d (n+1) n).hom a = c ∧
      ((actualTotalToSmall K U).f (n+1)).hom a = b := by
  obtain ⟨a, ha, he⟩ := actual_filling_injection K U n c hc b hb
  exact ⟨a, (ConcreteCategory.congr_hom (actual_total_chain_d K U n) a).trans ha, he⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P009Augmentation
