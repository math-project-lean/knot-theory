import TE06OriginalProductPunctureQuotient
import TE06OriginalTwoSquareCycleEvaluation

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW TE04.NormalizedProduct
open KnotHolonomy.Topology.SingularLoopClass

def originalShufflePure (X Y : TopCat.{0}) (r p q : ℕ) (h : p+q=r)
    (a : (chainComplexQ X).X p) (b : (chainComplexQ Y).X q) :
    (chainComplexQ (actualProduct X Y)).X r :=
  (actualShuffleChainMap X Y).f r (tensorPureAt X Y r p q h a b)

theorem originalShufflePure_add_left (X Y : TopCat.{0}) (r p q : ℕ) (h : p+q=r)
    (a a' : (chainComplexQ X).X p) (b : (chainComplexQ Y).X q) :
    originalShufflePure X Y r p q h (a+a') b =
      originalShufflePure X Y r p q h a b + originalShufflePure X Y r p q h a' b := by
  simp only [originalShufflePure, tensorPureAt, TensorProduct.add_tmul, map_add]
  exact ((actualShuffleChainMap X Y).f r).hom.map_add _ _

theorem originalShufflePure_add_right (X Y : TopCat.{0}) (r p q : ℕ) (h : p+q=r)
    (a : (chainComplexQ X).X p) (b b' : (chainComplexQ Y).X q) :
    originalShufflePure X Y r p q h a (b+b') =
      originalShufflePure X Y r p q h a b + originalShufflePure X Y r p q h a b' := by
  simp only [originalShufflePure, tensorPureAt, TensorProduct.tmul_add, map_add]
  exact ((actualShuffleChainMap X Y).f r).hom.map_add _ _

theorem originalShufflePure_boundary (X Y : TopCat.{0}) (p q : ℕ)
    (a : (chainComplexQ X).X (p+1)) (b : (chainComplexQ Y).X (q+1)) :
    (chainComplexQ (actualProduct X Y)).d (p+q+2) (p+q+1)
      (originalShufflePure X Y (p+q+2) (p+1) (q+1) (by omega) a b) =
      originalShufflePure X Y (p+q+1) p (q+1) rfl ((chainComplexQ X).d (p+1) p a) b +
        ((-1 : ℤ)^(p+1)) • originalShufflePure X Y (p+q+1) (p+1) q (by omega)
          a ((chainComplexQ Y).d (q+1) q b) := by
  let z := tensorPureAt X Y (p+q+2) (p+1) (q+1) (by omega) a b
  have h := congrArg (fun f : awTotal X Y (p+q+2) ⟶
      (chainComplexQ (actualProduct X Y)).X (p+q+1) => f z)
    ((actualShuffleChainMap X Y).comm (p+q+2) (p+q+1))
  change (chainComplexQ (actualProduct X Y)).d (p+q+2) (p+q+1)
      (originalShufflePure X Y (p+q+2) (p+1) (q+1) (by omega) a b) =
    (actualShuffleChainMap X Y).f (p+q+1) ((awTotalComplex X Y).d (p+q+2) (p+q+1) z) at h
  let L := tensorPureAt X Y (p+q+1) p (q+1) rfl ((chainComplexQ X).d (p+1) p a) b
  let R := tensorPureAt X Y (p+q+1) (p+1) q (by omega) a ((chainComplexQ Y).d (q+1) q b)
  let e : ℤ := (-1)^(p+1)
  let M := ((actualShuffleChainMap X Y).f (p+q+1)).hom
  have hd : (awTotalComplex X Y).d (p+q+2) (p+q+1) z = L + e • R := by
    rw [awTotalComplex_d]
    exact originalTensor_d_pure_both X Y p q a b
  calc
    _ = M ((awTotalComplex X Y).d (p+q+2) (p+q+1) z) := h
    _ = M (L + e • R) := congrArg M hd
    _ = M L + M (e • R) := M.map_add _ _
    _ = M L + e • M R := congrArg (fun k => M L + k) (map_zsmul M e R)
    _ = _ := rfl

#print axioms originalShufflePure_add_left
#print axioms originalShufflePure_add_right
#print axioms originalShufflePure_boundary

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
