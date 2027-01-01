import EndParametrix
import LimitInverse

/-! A translated end of a Fredholm operator is invertible if the two
compressions approach the identity on that end. No Fredholm hypothesis
is imposed on the cylinder or on the caps. -/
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

def weak_limit_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : ℕ → E ≃L[ℝ] E) (L : E →L[ℝ] E) : Prop :=
  ∀ x z, Tendsto (fun n => ⟪(U n).symm (L (U n x)), z⟫_ℝ) atTop (𝓝 ⟪x,z⟫_ℝ)

structure Escape {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : ℕ → E ≃L[ℝ] E) (M : ℝ) : Prop where
  pos : 0 ≤ M
  bounded : ∀ n x, ‖U n x‖ ≤ M * ‖x‖
  reverse : ∀ n x, ‖(U n).symm x‖ ≤ M * ‖x‖
  weak : ∀ x z, Tendsto (fun n => ⟪(U n).symm x,z⟫_ℝ) atTop (𝓝 0)

theorem Escape.lift {U : ℕ → Z ≃L[ℝ] Z} {M : ℝ} (u : Escape U M)
    (A B : Z →L[ℝ] Z) (h : IsCompactOperator (A - B)) (hb : weak_limit_id U B) :
    weak_limit_id U A := by
  intro x z
  have hlim := compact_moving_weak_zero (A-B) h
    (fun n => (U n).symm.toContinuousLinearMap) M u.pos u.reverse u.weak
    (fun n => U n x) (M*‖x‖) (fun n => u.bounded n x) z
  have he := hlim.add (hb x z)
  rw [zero_add] at he
  convert he using 1
  funext n
  change ⟪(U n).symm (A (U n x)),z⟫_ℝ =
    ⟪(U n).symm (A (U n x) - B (U n x)),z⟫_ℝ + ⟪(U n).symm (B (U n x)),z⟫_ℝ
  rw [← inner_add_left,← map_add,sub_add_cancel]

theorem end_bijective (A : X →L[ℝ] Y) (D : Z →L[ℝ] W)
    (p : X →L[ℝ] Z) (q : Y →L[ℝ] W) (b : Z →L[ℝ] X) (d : W →L[ℝ] Y)
    (ha : A.IsFredholm)
    (hf : IsCompactOperator (D.comp p - q.comp A))
    (hg : IsCompactOperator (d.comp D - A.comp b))
    (U : ℕ → Z ≃L[ℝ] Z) (V : ℕ → W ≃L[ℝ] W)
    {M N : ℝ} (u : Escape U M) (v : Escape V N)
    (hD : ∀ n x, D (U n x) = V n (D x))
    (hu : weak_limit_id U (p.comp b)) (hv : weak_limit_id V (q.comp d)) :
    Function.Bijective D ∧ D.toLinearMap.index = 0 := by
  obtain ⟨F,h1,h2⟩ := partial_parametrix A D p q b d ha hf hg
  let P : ℕ → W →L[ℝ] Z := fun n =>
    (U n).symm.toContinuousLinearMap.comp (F.comp (V n).toContinuousLinearMap)
  have hp (n : ℕ) (y : W) : ‖P n y‖ ≤ (M * ‖F‖ * N) * ‖y‖ := by
    calc
      _ ≤ M * ‖F (V n y)‖ := u.reverse _ _
      _ ≤ M * (‖F‖ * (N * ‖y‖)) := mul_le_mul_of_nonneg_left
        ((F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (v.bounded n y) (norm_nonneg _))) u.pos
      _ = _ := by ring
  refine limit_inverse D P (M*‖F‖*N) (mul_nonneg (mul_nonneg u.pos (norm_nonneg _)) v.pos) hp ?_ ?_
  · intro x z
    have H := u.lift _ _ h1 hu x z
    change Tendsto (fun n => ⟪(U n).symm (F (V n (D x))),z⟫_ℝ) atTop (𝓝 ⟪x,z⟫_ℝ)
    simp_rw [← hD]
    exact H
  · have hback (n : ℕ) (x : Z) : D ((U n).symm x) = (V n).symm (D x) := by
      apply (V n).injective
      rw [← hD, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    intro y z
    change Tendsto (fun n => ⟪D ((U n).symm (F (V n y))),z⟫_ℝ) atTop (𝓝 ⟪y,z⟫_ℝ)
    simp_rw [hback]
    exact v.lift _ _ h2 hv y z

#print axioms Escape.lift
#print axioms end_bijective
end Knot036.Excision
end
