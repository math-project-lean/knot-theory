import TE06OriginalShuffleFixedGrade
import TE06OriginalCrossAtGrade

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

theorem originalCrossAt_flip_all_shuffle (X Y : TopCat.{0}) (n : ℕ) (c : Bidegree n)
    (a : RationalFunctional X c.1.1) (b : RationalFunctional Y c.1.2) (z : awTotal X Y n) :
    originalCrossAt Y X n (originalReversedTag c) b a
      ((originalChainPush (originalFactorFlip X Y)).f n ((actualShuffleChainMap X Y).f n z)) =
    ((-1 : ℤ)^(c.1.1*c.1.2)) • originalCrossAt X Y n c a b ((actualShuffleChainMap X Y).f n z) := by
  let L : awTotal X Y n →ₗ[ℚ] ℚ := (originalCrossAt Y X n (originalReversedTag c) b a).comp
    (((originalChainPush (originalFactorFlip X Y)).f n).hom.comp ((actualShuffleChainMap X Y).f n).hom)
  let R : awTotal X Y n →ₗ[ℚ] ℚ := ((-1 : ℤ)^(c.1.1*c.1.2)) •
    ((originalCrossAt X Y n c a b).comp ((actualShuffleChainMap X Y).f n).hom)
  have he : L = R := by
    apply DirectSum.linearMap_ext ℚ
    intro d
    apply LinearMap.ext
    intro u
    change originalCrossAt Y X n (originalReversedTag c) b a
      ((originalChainPush (originalFactorFlip X Y)).f n
        ((actualShuffleChainMap X Y).f n (awTotalInclusion X Y n d u))) =
      ((-1 : ℤ)^(c.1.1*c.1.2)) • originalCrossAt X Y n c a b
        ((actualShuffleChainMap X Y).f n (awTotalInclusion X Y n d u))
    rw [actualShuffle_flip_fixed_grade, map_zsmul]
    by_cases hd : d = c
    · subst d
      let e (t : ℚ) := ((-1 : ℤ)^(c.1.1*c.1.2)) • t
      have hl := originalCrossAt_shuffle_same Y X n (originalReversedTag c) b a
        (originalTensorFlip X Y c.1.1 c.1.2 u)
      have hr := originalCrossAt_shuffle_same X Y n c a b u
      exact (congrArg e hl).trans
        ((congrArg e (original_projected_block_swap_eval X Y c.1.1 c.1.2 a b u)).trans
          (congrArg e hr.symm))
    · have hrev : originalReversedTag d ≠ originalReversedTag c :=
        fun h => hd (originalReversedTag_injective h)
      have hl := originalCrossAt_shuffle_other Y X n (originalReversedTag c) (originalReversedTag d)
        b a hrev (originalTensorFlip X Y d.1.1 d.1.2 u)
      have hr := originalCrossAt_shuffle_other X Y n c d a b hd u
      calc
        _ = 0 := (congrArg (fun v : ℚ => ((-1 : ℤ)^(d.1.1*d.1.2)) • v) hl).trans (smul_zero _)
        _ = _ := ((congrArg (fun v : ℚ => ((-1 : ℤ)^(c.1.1*c.1.2)) • v) hr).trans (smul_zero _)).symm
  exact congrArg (fun F : awTotal X Y n →ₗ[ℚ] ℚ => F z) he

#print axioms originalCrossAt_flip_all_shuffle

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
