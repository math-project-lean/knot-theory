import FourierCompletedMatrix
import NegativeFourierDual
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open scoped Topology ENNReal BigOperators ContDiff InnerProductSpace SchwartzMap
open MeasureTheory Filter
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeWeakJetFaithfulness NativeCompactMultipliers
open P038.FourierCompletedMatrix P038.NegativeFourierDual

namespace P038.NegativeMatrixMultiplier

section Pullback
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Exact real transpose by composition, without extending a functional. -/
def pullback (R : F →L[ℝ] E) : StrongDual ℝ E →L[ℝ] StrongDual ℝ F :=
  (ContinuousLinearMap.compL ℝ F E ℝ).flip R

@[simp] theorem pullback_apply (R : F →L[ℝ] E) (T : StrongDual ℝ E) (u : F) :
    pullback R T u = T (R u) := rfl

theorem pullback_norm (R : F →L[ℝ] E) (T : StrongDual ℝ E) :
    ‖pullback R T‖ ≤ ‖R‖ * ‖T‖ := by
  exact (T.opNorm_comp_le R).trans_eq (mul_comm _ _)

end Pullback

variable {d r t : ℕ}

/-- Pointwise real adjoint: it is exactly transpose in the original Euclidean
coefficient inner products, not conjugation of physical fields. -/
def adjointField (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (x : NativeE d) : NativeE t →L[ℝ] NativeE r :=
  ContinuousLinearMap.adjoint (A x)

theorem adjointField_smooth {m : ℕ∞}
    (A : NativeE d → (NativeE r →L[ℝ] NativeE t)) (hA : ContDiff ℝ m A) :
    ContDiff ℝ m (adjointField A) :=
  ((ContinuousLinearMap.adjoint : (NativeE r →L[ℝ] NativeE t) ≃ₗᵢ⋆[ℝ]
    (NativeE t →L[ℝ] NativeE r)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff).comp hA

theorem adjointField_support
    (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (P : Set (NativeE d)) (hP : IsClosed P) (hAsupp : tsupport A ⊆ P) :
    tsupport (adjointField A) ⊆ P := by
  apply closure_minimal _ hP
  intro x hx
  change adjointField A x ≠ 0 at hx
  by_contra hxp
  have hz : A x = 0 := by
    by_contra hA
    exact hxp (hAsupp (subset_tsupport A hA))
  apply hx
  simp only [adjointField,hz,map_zero]

theorem adjointField_pairing
    (A : NativeE d → (NativeE r →L[ℝ] NativeE t)) (x : NativeE d)
    (a : NativeE r) (b : NativeE t) :
    inner ℝ a (adjointField A x b) = inner ℝ (A x a) b :=
  ContinuousLinearMap.adjoint_inner_right (A x) a b

variable {m : ℕ}

/-- E13: transpose the actual completed E12 multiplier by the pointwise
transpose coefficient. Every argument is the same original graph/dual family. -/
def negativeCompactMatrix (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (m : ℕ∞) A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) : Negative d r m →L[ℝ] Negative d t m :=
  pullback (completedCompactMatrix (adjointField A) (adjointField_smooth A hA) P hP
    (adjointField_support A P hP.isClosed hAsupp))

theorem negativeCompactMatrix_apply (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (m : ℕ∞) A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) (T : Negative d r m)
    (v : SchwartzGraphCompletion d t m) :
    negativeCompactMatrix A hA P hP hAsupp T v =
      T (completedCompactMatrix (adjointField A) (adjointField_smooth A hA) P hP
        (adjointField_support A P hP.isClosed hAsupp) v) := rfl

theorem negativeCompactMatrix_bound (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (m : ℕ∞) A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) (T : Negative d r m) :
    ‖negativeCompactMatrix A hA P hP hAsupp T‖ ≤
      completedMatrixConstant d m
        (coefficientBound (adjointField A) (adjointField_smooth A hA) P hP
          (adjointField_support A P hP.isClosed hAsupp)) * ‖T‖ :=
  (pullback_norm _ T).trans (mul_le_mul_of_nonneg_right
    (completedCompactMatrix_norm _ _ _ _ _) (norm_nonneg _))

theorem smoothProduct_compact
    (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (P : Set (NativeE d)) (hP : IsCompact P) (hAsupp : tsupport A ⊆ P)
    (f : SchwartzMap (NativeE d) (NativeE r)) :
    HasCompactSupport (fun x => A x (f x)) := by
  apply HasCompactSupport.intro hP
  intro x hx
  have hz : A x = 0 := by
    by_contra hA
    exact hx (hAsupp (subset_tsupport A hA))
  rw [hz]
  rfl

def smoothProduct (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ ∞ A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) (f : SchwartzMap (NativeE d) (NativeE r)) :
    SchwartzMap (NativeE d) (NativeE t) :=
  (smoothProduct_compact A P hP hAsupp f).toSchwartzMap (hA.clm_apply f.smooth')

theorem completedCompactMatrix_smoothCore
    (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ ∞ A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) (f : SchwartzMap (NativeE d) (NativeE r)) :
    completedCompactMatrix A (hA.of_le (by simp)) P hP hAsupp
      ((show SchwartzGraphCore d r m from f) : SchwartzGraphCompletion d r m) =
        ((show SchwartzGraphCore d t m from smoothProduct A hA P hP hAsupp f) :
          SchwartzGraphCompletion d t m) := by
  apply completedWeakH0_injective d t m
  let fc : SchwartzGraphCore d r m := f
  let gc : SchwartzGraphCore d t m := smoothProduct A hA P hP hAsupp f
  change completedWeakSlot d t m (zeroJetIndex d m)
    (completedCompactMatrix A (hA.of_le (by simp)) P hP hAsupp (fc : SchwartzGraphCompletion d r m)) =
    completedWeakSlot d t m (zeroJetIndex d m) (gc : SchwartzGraphCompletion d t m)
  have hg0 : completedWeakSlot d t m (zeroJetIndex d m) (gc : SchwartzGraphCompletion d t m) =
      (smoothProduct A hA P hP hAsupp f).toLp 2 volume := completedWeakJet_zero_core d t m gc
  have hf0 : completedWeakSlot d r m (zeroJetIndex d m) (fc : SchwartzGraphCompletion d r m) =
      f.toLp 2 volume := completedWeakJet_zero_core d r m fc
  rw [hg0]
  apply Lp.ext
  have h := completedCompactMatrix_zero_ae A (hA.of_le (by simp)) P hP hAsupp
    (fc : SchwartzGraphCompletion d r m)
  rw [hf0] at h
  filter_upwards [h,f.coeFn_toLp 2 volume,(smoothProduct A hA P hP hAsupp f).coeFn_toLp 2 volume]
    with x hprod hf hg
  change completedWeakSlot d t m (zeroJetIndex d m)
    (completedCompactMatrix A (hA.of_le (by simp)) P hP hAsupp (fc : SchwartzGraphCompletion d r m)) x = _
  rw [hprod,hf,hg]
  rfl

/-- Literal distribution multiplication on the unchanged original test.
This is stronger than a bounded map whose representative is unspecified. -/
theorem negativeCompactMatrix_distribution
    (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ ∞ A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) (T : Negative d r m)
    (f : SchwartzMap (NativeE d) (NativeE t)) :
    negativeCompactMatrix A (hA.of_le (by simp)) P hP hAsupp T
      ((show SchwartzGraphCore d t m from f) : SchwartzGraphCompletion d t m) =
      T ((show SchwartzGraphCore d r m from
        smoothProduct (adjointField A) (adjointField_smooth A hA) P hP
          (adjointField_support A P hP.isClosed hAsupp) f) : SchwartzGraphCompletion d r m) := by
  rw [negativeCompactMatrix_apply]
  congr 1
  exact completedCompactMatrix_smoothCore (adjointField A) (adjointField_smooth A hA) P hP
    (adjointField_support A P hP.isClosed hAsupp) f

end P038.NegativeMatrixMultiplier
