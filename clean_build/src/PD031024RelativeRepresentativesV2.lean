import PD031024CycleClassesV2
import PD031024DenominatorSumV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
open DG01 DG01.RationalCap
variable (Y : TopCat.{0}) (A B : Set Y)

theorem denominator_fullπ_zero (k : ℕ) :
    (SSet.chainComplexMap (unionSmallDenominator Y A B).ι coeff).f k ≫
      degreeπ (fullUnionPair Y A B) k = 0 := by
  have hz := congrArg (fun f => f.f k) (nativePairSES (unionSmallPair Y A B)).zero
  change (SSet.chainComplexMap (unionSmallDenominator Y A B).ι coeff).f k ≫
    degreeπ (unionSmallPair Y A B) k = 0 at hz
  have hπ := congrArg (fun f => f.f k) (publicUnionComparison_π Y A B)
  change degreeπ (unionSmallPair Y A B) k ≫
    (SSetPair.chainComplexMap (publicUnionComparison Y A B) coeff).f k = degreeπ (fullUnionPair Y A B) k at hπ
  rw [← hπ,← Category.assoc,hz,zero_comp]

/-- Actual ordinary representatives differing by a next boundary and a chain in
C(A)+C(B) (the proved literal small-denominator image) define the same public cap. -/
theorem publicHomologyCap_chain_representatives (D : SC20Data) (C : PD01Data D) (S : PD02Data D C)
    (hA : IsOpen A) (hB : IsOpen B) (p q : ℕ)
    (a : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).X p ⟶ coeff)
    (ha : ((TopPair.toSSetPair.obj (subsetPair Y A)).chainComplex coeff).d (p+1) p ≫ a=0)
    {T : ModuleCat.{0} ℚ} (x y : T ⟶ (awQChains Y).X (p+q))
    (hx : (x ≫ degreeπ (fullUnionPair Y A B) (p+q)) ≫ ((fullUnionPair Y A B).chainComplex coeff).d (p+q) (p+q-1)=0)
    (hy : (y ≫ degreeπ (fullUnionPair Y A B) (p+q)) ≫ ((fullUnionPair Y A B).chainComplex coeff).d (p+q) (p+q-1)=0)
    (w : T ⟶ (awQChains Y).X (p+q+1))
    (v : T ⟶ ((unionSmallDenominator Y A B).toSSet.chainComplex coeff).X (p+q))
    (h : x = y + w ≫ (awQChains Y).d (p+q+1) (p+q) +
      v ≫ (SSet.chainComplexMap (unionSmallDenominator Y A B).ι coeff).f (p+q)) :
    cycleClass ((fullUnionPair Y A B).chainComplex coeff) (p+q) (x ≫ degreeπ (fullUnionPair Y A B) (p+q)) hx ≫
      publicHomologyCap Y A B D C S p a ha hA hB q =
    cycleClass ((fullUnionPair Y A B).chainComplex coeff) (p+q) (y ≫ degreeπ (fullUnionPair Y A B) (p+q)) hy ≫
      publicHomologyCap Y A B D C S p a ha hA hB q := by
  apply cycleClass_map_boundary_change _ _ _ _ _ hx hy (w ≫ degreeπ (fullUnionPair Y A B) (p+q+1))
  have hd := ((fullUnionPair Y A B).chainComplexπ coeff).comm (p+q+1) (p+q)
  change degreeπ (fullUnionPair Y A B) (p+q+1) ≫ _ =
    (awQChains Y).d (p+q+1) (p+q) ≫ degreeπ (fullUnionPair Y A B) (p+q) at hd
  rw [h,Preadditive.add_comp,Preadditive.add_comp]
  simp only [Category.assoc,denominator_fullπ_zero Y A B (p+q),comp_zero,add_zero,hd]
#print axioms publicHomologyCap_chain_representatives
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
