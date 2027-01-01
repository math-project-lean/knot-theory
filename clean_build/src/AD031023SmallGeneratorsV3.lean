import AD031023SmallFactor
import AD031023IterationReadback
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD03Reentry1023
open AD02Reentry1015 SC20Actual TauCeti
variable {Y : Type} [TopologicalSpace Y] {ι : Type}
variable (K : (Singular (Y:=Y)).Subcomplex) (hK : AffineClosed K)

theorem generator_eventually_small (P : SubdivisionPacket K hK) (U : ι → Set Y)
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) (n : ℕ)
    (s : K.toSSet.obj (Opposite.op ⦋n⦌)) :
    ∃ N, ∀ m ≥ N, ∀ r : rationalCoeff,
      sdIter K hK n m ((K.toSSet.ιChainComplex (R := rationalCoeff) s).hom r) ∈
        LinearMap.range ((smallChainForget K U).f n).hom := by
  obtain ⟨N,hN⟩ := exists_iterate_singularSubdivision_factor_small rationalCoeff U hU hcov s.val
  refine ⟨N,?_⟩
  intro m hm r
  obtain ⟨f,hf⟩ := hN m hm
  apply admitted_small_factor K U n _ (f.hom r)
  have he := ConcreteCategory.congr_hom hf r
  have hi : K.toSSet.ιChainComplex (R := rationalCoeff) s ≫ (inclusion K).f n =
      (Singular (Y:=Y)).ιChainComplex (R := rationalCoeff) s.val := by
    simp only [AD02Reentry1015.inclusion,SSet.ι_chainComplexMap_f]
    rfl
  rw [sdIter_readback K hK P]
  have hh := ConcreteCategory.congr_hom hi r
  change ((inclusion K).f n).hom ((K.toSSet.ιChainComplex (R := rationalCoeff) s).hom r) =
    ((Singular (Y:=Y)).ιChainComplex (R := rationalCoeff) s.val).hom r at hh
  rw [hh]
  exact he
#print axioms generator_eventually_small
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD03Reentry1023
