import MotionLift
import MovingIndex

/-! A core calculation on the actual graph suffices for a cylinder.
The disjointness tests below require only compactly supported operands. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1160000
open Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace Knot036.Excision.Piece
variable {ι κ : Type*} [AddCommGroup ι] [Module ℝ ι] [AddCommGroup κ] [Module ℝ κ]

theorem moving_index (A : Piece ι κ) (hA : A.D.IsFredholm)
    {C : ℝ} (hc : 0 ≤ C) (R : ℕ → Motion A C)
    (hs : ∀ a b, ∀ᶠ n : ℕ in atTop, ⟪A.src ((R n).u a), A.src b⟫_ℝ = 0)
    (ht : ∀ a b, ∀ᶠ n : ℕ in atTop, ⟪A.tgt ((R n).v a), A.tgt b⟫_ℝ = 0) :
    Function.Bijective A.D ∧ A.D.index = 0 := by
  choose U V hu hv hu₁ hu₂ hv₁ hv₂ hD using fun n => A.lift_motion hc (R n)
  let u : ℕ → A.X →L[ℝ] A.X := fun n => (U n).toContinuousLinearMap
  let v : ℕ → A.Y →L[ℝ] A.Y := fun n => (V n).toContinuousLinearMap
  let M := max C (A.moveBound C)
  have hm : 0 ≤ M := hc.trans (le_max_left _ _)
  have h1 (n : ℕ) (x : A.X) : ‖u n x‖ ≤ M * ‖x‖ :=
    (hu₁ n x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have h2 (n : ℕ) (x : A.X) : ‖x‖ ≤ M * ‖u n x‖ :=
    (hu₂ n x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have h3 (n : ℕ) (y : A.Y) : ‖v n y‖ ≤ M * ‖y‖ :=
    (hv₁ n y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have h4 (n : ℕ) (y : A.Y) : ∃ z, v n z = y ∧ ‖z‖ ≤ M * ‖y‖ := by
    obtain ⟨z,rfl⟩ := (V n).surjective y
    exact ⟨z,rfl,(hv₂ n z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩
  refine moving_shift_bijective A.D hA u v hD M hm h1 h2 h3 h4 ?_ ?_
  · apply weak_of_dense_eventually_zero u M hm h1 A.src A.source_dense
    intro a b
    filter_upwards [hs a b] with n hn
    change ⟪U n (A.src a),A.src b⟫_ℝ = 0
    rw [hu,hn]
  · apply weak_of_dense_eventually_zero v M hm h3 A.tgt A.target_dense
    intro a b
    filter_upwards [ht a b] with n hn
    change ⟪V n (A.tgt a),A.tgt b⟫_ℝ = 0
    rw [hv,hn]

#print axioms moving_index
end Knot036.Excision.Piece
end
