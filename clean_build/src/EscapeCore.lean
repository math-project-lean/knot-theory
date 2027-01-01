import EndBijection

/-! Reduce the two conditions at infinity to compact-core support tests.
In particular, only one direction of the target map is tested. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1030000
open ContinuousLinearMap Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace Knot036.Excision

variable {X Y Z W : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

variable {U : ℕ → Z ≃L[ℝ] Z} {M : ℝ}
theorem Escape.core_test {ι : Type*} (hu : Escape U M)
    (f : ι → Z) (hf : DenseRange f) (L : Z →L[ℝ] Z)
    (ha : ∀ i j, ∀ᶠ n : ℕ in atTop,
      ⟪(U n).symm (L (U n (f i)) - U n (f i)), f j⟫_ℝ = 0) :
    weak_limit_id U L := by
  let F := L - (1 : Z →L[ℝ] Z)
  let W (n : ℕ) := (U n).symm.toContinuousLinearMap.comp (F.comp (U n).toContinuousLinearMap)
  have hM := hu.pos
  have h (n : ℕ) (z : Z) : ‖W n z‖ ≤ M * ‖F‖ * M * ‖z‖ := by
    calc
      _ ≤ M * ‖F (U n z)‖ := hu.reverse _ _
      _ ≤ M * (‖F‖ * (M * ‖z‖)) := mul_le_mul_of_nonneg_left
        ((F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hu.bounded n z) (norm_nonneg _))) hM
      _ = _ := by ring
  have hz := weak_of_dense_eventually_zero W _ (mul_nonneg
    (mul_nonneg hM (norm_nonneg _)) hM) h f hf ha
  intro x z
  have ht := (hz x z).add_const ⟪x,z⟫_ℝ
  rw [zero_add] at ht
  convert ht using 1
  funext n
  change ⟪(U n).symm (L (U n x)),z⟫_ℝ =
    ⟪(U n).symm (L (U n x)-U n x),z⟫_ℝ + ⟪x,z⟫_ℝ
  rw [map_sub,ContinuousLinearEquiv.symm_apply_apply,inner_sub_left,sub_add_cancel]

theorem Escape.into_range {ι : Type*} (hu : Escape U M)
    (f : ι → Z) (hf : DenseRange f) (p : X →L[ℝ] Z) (b : Z →L[ℝ] X)
    (ha : ∀ i, ∀ᶠ n : ℕ in atTop, p (b (U n (f i))) = U n (f i)) :
    weak_limit_id U (p.comp b) := by
  apply hu.core_test f hf
  intro i j
  filter_upwards [ha i] with n hn
  rw [comp_apply,hn,sub_self,map_zero,inner_zero_left]

theorem Escape.away_from {ι : Type*} (hu : Escape U M)
    (f : ι → Z) (hf : DenseRange f) (q : X →L[ℝ] Z) (d : Z →L[ℝ] X)
    (tail : Y →L[ℝ] Z) (he : ∀ x, ∃ y, q (d x) - x = tail y)
    (ha : ∀ j, ∀ᶠ n : ℕ in atTop, ∀ y, ⟪(U n).symm (tail y),f j⟫_ℝ = 0) :
    weak_limit_id U (q.comp d) := by
  apply hu.core_test f hf
  intro i j
  filter_upwards [ha j] with n hn
  obtain ⟨y,hy⟩ := he (U n (f i))
  rw [comp_apply,hy,hn]

#print axioms Escape.core_test
#print axioms Escape.into_range
#print axioms Escape.away_from
end Knot036.Excision
end
