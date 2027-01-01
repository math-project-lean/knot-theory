import PD031024DenominatorSumV3
import PD031024PairLES
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
open DG01 DG01.RationalCap
variable (Y : TopCat.{0}) (A B : Set Y) (k : ℕ)

def sumQuotientπ : (awQChains Y).X k ⟶ ModuleCat.of ℚ (((awQChains Y).X k) ⧸ sumSubspace Y A B k) :=
  ModuleCat.ofHom (sumSubspace Y A B k).mkQ

instance sumQuotientπ_epi : Epi (sumQuotientπ Y A B k) :=
  (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)

theorem sumQuotientπ_kills_denominator :
    (SSet.chainComplexMap (unionSmallDenominator Y A B).ι coeff).f k ≫ sumQuotientπ Y A B k = 0 := by
  ext x
  change _ ∈ LinearMap.ker (sumSubspace Y A B k).mkQ
  rw [Submodule.ker_mkQ,← denominator_range_eq_sum Y A B k]
  exact ⟨x,rfl⟩

theorem sum_le_degreeπ_ker : sumSubspace Y A B k ≤ LinearMap.ker (degreeπ (unionSmallPair Y A B) k).hom := by
  rw [← denominator_range_eq_sum Y A B k]
  rintro x ⟨c,rfl⟩
  have h := congrArg (fun f => f.f k) (nativePairSES (unionSmallPair Y A B)).zero
  exact ConcreteCategory.congr_hom h c

def smallToSum := degreeDesc (unionSmallPair Y A B) k (sumQuotientπ Y A B k)
  (sumQuotientπ_kills_denominator Y A B k)

def sumToSmall : ModuleCat.of ℚ (((awQChains Y).X k) ⧸ sumSubspace Y A B k) ⟶
    ((unionSmallPair Y A B).chainComplex coeff).X k :=
  ModuleCat.ofHom ((sumSubspace Y A B k).liftQ (degreeπ (unionSmallPair Y A B) k).hom (sum_le_degreeπ_ker Y A B k))

theorem smallToSum_readback : degreeπ (unionSmallPair Y A B) k ≫ smallToSum Y A B k = sumQuotientπ Y A B k :=
  degreeDesc_π _ _ _ _

theorem sumToSmall_readback : sumQuotientπ Y A B k ≫ sumToSmall Y A B k = degreeπ (unionSmallPair Y A B) k := by
  ext x
  rfl

/-- Genuine degreewise identification of the actual relative chain cokernel with
C(Y)/(C(A)+C(B)), not a falsely asserted full-union chain equivalence. -/
def literalSumQuotientIso :
    ((unionSmallPair Y A B).chainComplex coeff).X k ≅ ModuleCat.of ℚ (((awQChains Y).X k) ⧸ sumSubspace Y A B k) where
  hom := smallToSum Y A B k
  inv := sumToSmall Y A B k
  hom_inv_id := by
    apply (cancel_epi (degreeπ (unionSmallPair Y A B) k)).mp
    rw [← Category.assoc,smallToSum_readback,sumToSmall_readback,Category.comp_id]
  inv_hom_id := by
    apply (cancel_epi (sumQuotientπ Y A B k)).mp
    rw [← Category.assoc,sumToSmall_readback,smallToSum_readback,Category.comp_id]

theorem sumCap_actual_readback (D : SC20Data) (C : PD01Data D) (S : PD02Data D C) (p q : ℕ)
    (a : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).X p ⟶ coeff) :
    (literalSumQuotientIso Y A B (p+q)).inv ≫ unionCap Y A B D C S p q a = sumCap Y A B D C S p q a := by
  apply (cancel_epi (sumQuotientπ Y A B (p+q))).mp
  change sumQuotientπ Y A B (p+q) ≫ (sumToSmall Y A B (p+q) ≫ unionCap Y A B D C S p q a) = _
  rw [← Category.assoc,sumToSmall_readback,unionCap_readback]
  exact (sumCap_readback Y A B D C S p q a).symm
#print axioms literalSumQuotientIso
#print axioms sumCap_actual_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
