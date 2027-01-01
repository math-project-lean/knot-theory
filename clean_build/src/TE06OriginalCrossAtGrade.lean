import TE06OriginalExternalAWPairing
import TE06OriginalShuffleFlipLinear

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW TE04.NormalizedProduct
open KnotHolonomy.Topology.SingularLoopClass

def originalCrossAt (X Y : TopCat.{0}) (n : ℕ) (c : Bidegree n)
    (a : RationalFunctional X c.1.1) (b : RationalFunctional Y c.1.2) :
    RationalFunctional (actualProduct X Y) n :=
  (tensorRationalFunctional X Y c.1.1 c.1.2 a b).comp
    ((awTotalComponent X Y n c).comp
      ((originalTensorPTotal X Y n).hom.comp ((actualAWChainMap X Y).f n).hom))

theorem originalCrossAt_shuffle_total (X Y : TopCat.{0}) (n : ℕ) (c : Bidegree n)
    (a : RationalFunctional X c.1.1) (b : RationalFunctional Y c.1.2)
    (z : awTotal X Y n) :
    originalCrossAt X Y n c a b ((actualShuffleChainMap X Y).f n z) =
      tensorRationalFunctional X Y c.1.1 c.1.2 a b
        (awTotalComponent X Y n c (originalTensorPTotal X Y n z)) := by
  have h := congrArg (fun F : awTotalComplex X Y ⟶ awTotalComplex X Y => F.f n z)
    (actual_AS_preserves_original_tensor_projection X Y)
  change originalTensorPTotal X Y n
    ((actualAWChainMap X Y).f n ((actualShuffleChainMap X Y).f n z)) =
      originalTensorPTotal X Y n z at h
  change tensorRationalFunctional X Y c.1.1 c.1.2 a b
    (awTotalComponent X Y n c
      (originalTensorPTotal X Y n ((actualAWChainMap X Y).f n ((actualShuffleChainMap X Y).f n z)))) = _
  rw [h]

theorem originalCrossAt_shuffle_same (X Y : TopCat.{0}) (n : ℕ) (c : Bidegree n)
    (a : RationalFunctional X c.1.1) (b : RationalFunctional Y c.1.2) (z : awSummand X Y c) :
    originalCrossAt X Y n c a b ((actualShuffleChainMap X Y).f n (awTotalInclusion X Y n c z)) =
      tensorRationalFunctional X Y c.1.1 c.1.2 a b
        (originalTensorPBlock X Y c.1.1 c.1.2 z) := by
  rw [originalCrossAt_shuffle_total, originalTensorPTotal_inclusion, awTotalComponent_inclusion_same]

theorem originalCrossAt_shuffle_other (X Y : TopCat.{0}) (n : ℕ) (c d : Bidegree n)
    (a : RationalFunctional X c.1.1) (b : RationalFunctional Y c.1.2)
    (hd : d ≠ c) (z : awSummand X Y d) :
    originalCrossAt X Y n c a b ((actualShuffleChainMap X Y).f n (awTotalInclusion X Y n d z)) = 0 := by
  rw [originalCrossAt_shuffle_total, originalTensorPTotal_inclusion,
    awTotalComponent_inclusion_other X Y n d c hd, map_zero]

theorem original_projected_block_swap_eval (X Y : TopCat.{0}) (p q : ℕ)
    (a : RationalFunctional X p) (b : RationalFunctional Y q) (z : awTarget X Y p q) :
    tensorRationalFunctional Y X q p b a
      (originalTensorPBlock Y X q p (originalTensorFlip X Y p q z)) =
    tensorRationalFunctional X Y p q a b (originalTensorPBlock X Y p q z) := by
  let L := (tensorRationalFunctional Y X q p b a).comp
    ((originalTensorPBlock Y X q p).comp (originalTensorFlip X Y p q))
  let R := (tensorRationalFunctional X Y p q a b).comp (originalTensorPBlock X Y p q)
  have h : L = R := by
    apply TensorProduct.ext'
    intro u v
    change tensorRationalFunctional Y X q p b a
        (originalTensorPBlock Y X q p (v ⊗ₜ[ℚ] u)) =
      tensorRationalFunctional X Y p q a b (originalTensorPBlock X Y p q (u ⊗ₜ[ℚ] v))
    simp only [originalTensorPBlock, TensorProduct.map_tmul]
    change tensorRationalFunctional Y X q p b a (((originalAD07P Y).f q v) ⊗ₜ[ℚ] ((originalAD07P X).f p u)) =
      tensorRationalFunctional X Y p q a b (((originalAD07P X).f p u) ⊗ₜ[ℚ] ((originalAD07P Y).f q v))
    rw [tensorRationalFunctional_pure, tensorRationalFunctional_pure]
    exact mul_comm _ _
  exact congrArg (fun F : awTarget X Y p q →ₗ[ℚ] ℚ => F z) h

#print axioms originalCrossAt_shuffle_total
#print axioms originalCrossAt_shuffle_same
#print axioms originalCrossAt_shuffle_other
#print axioms original_projected_block_swap_eval

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
