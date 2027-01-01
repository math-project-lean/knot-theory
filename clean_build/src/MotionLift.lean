import CoreBilateral
import CorePiece

/-! Lift the compensated source and target translations from their compact
cores. A uniform constant on the inserted values controls all shifts on the
completed graph as well. No power law or normalization of the shifts is needed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 950000
open Filter Topology Set
open scoped RealInnerProductSpace InnerProductSpace
namespace Knot036.Excision

theorem lift_move {E X : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (a : E →ₗ[ℝ] X) (ha : DenseRange a)
    (U : E →ₗ[ℝ] E) (hs : Function.Surjective U) {C : ℝ}
    (hf : ∀ x, ‖a (U x)‖ ≤ C * ‖a x‖) (hg : ∀ x, ‖a x‖ ≤ C * ‖a (U x)‖) :
    ∃ T : X ≃L[ℝ] X, (∀ x, T (a x) = a (U x)) ∧
      (∀ x, ‖T x‖ ≤ C * ‖x‖) ∧ (∀ x, ‖x‖ ≤ C * ‖T x‖) := by
  have hd : DenseRange (fun x => a (U x)) := by
    intro x
    refine closure_mono ?_ (ha x)
    rintro _ ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := hs y
    exact ⟨z,rfl⟩
  have hl (x y : E) (r : ℝ) :
      ∃ z, a z = a x + r • a y ∧ a (U z) = a (U x) + r • a (U y) :=
    ⟨x+r • y,by simp only [map_add,map_smul],by simp only [map_add,map_smul]⟩
  obtain ⟨T,hT⟩ := core_bilateral a (fun x => a (U x)) ha hd hl C C hf hg
  refine ⟨T,hT,?_,?_⟩
  · intro x
    exact ha.induction_on x
      (isClosed_le (T.continuous.norm) (continuous_const.mul continuous_norm))
      (fun y => by rw [hT]; exact hf y)
  · intro x
    exact ha.induction_on x
      (isClosed_le continuous_norm (continuous_const.mul T.continuous.norm))
      (fun y => by rw [hT]; exact hg y)

namespace Piece
variable {ι κ : Type*} [AddCommGroup ι] [Module ℝ ι] [AddCommGroup κ] [Module ℝ κ]

structure Motion (A : Piece ι κ) (C : ℝ) where
  u : ι →ₗ[ℝ] ι
  v : κ →ₗ[ℝ] κ
  onto_u : Function.Surjective u
  onto_v : Function.Surjective v
  intertwine : ∀ a, A.d (u a) = v (A.d a)
  first : ∀ a, ‖A.J (A.src (u a))‖ ≤ C * ‖A.J (A.src a)‖
  first_back : ∀ a, ‖A.J (A.src a)‖ ≤ C * ‖A.J (A.src (u a))‖
  second : ∀ b, ‖A.tgt (v b)‖ ≤ C * ‖A.tgt b‖
  second_back : ∀ b, ‖A.tgt b‖ ≤ C * ‖A.tgt (v b)‖

variable (A : Piece ι κ)
def moveBound (C : ℝ) := C * (‖A.J‖ + ‖A.D‖)

private theorem step {C : ℝ} (hc : 0 ≤ C) (x y : A.X)
    (hj : ‖A.J y‖ ≤ C * ‖A.J x‖) (hd : ‖A.D y‖ ≤ C * ‖A.D x‖) :
    ‖y‖ ≤ A.moveBound C * ‖x‖ := by
  calc
    _ ≤ C * ‖A.J x‖ + C * ‖A.D x‖ := (A.control y).trans (add_le_add hj hd)
    _ ≤ C * (‖A.J‖ * ‖x‖) + C * (‖A.D‖ * ‖x‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (A.J.le_opNorm _) hc)
        (mul_le_mul_of_nonneg_left (A.D.le_opNorm _) hc)
    _ = _ := by unfold moveBound; ring

theorem lift_motion {C : ℝ} (hc : 0 ≤ C) (R : Motion A C) :
    ∃ (U : A.X ≃L[ℝ] A.X) (V : A.Y ≃L[ℝ] A.Y),
      (∀ a, U (A.src a) = A.src (R.u a)) ∧ (∀ b, V (A.tgt b) = A.tgt (R.v b)) ∧
      (∀ x, ‖U x‖ ≤ A.moveBound C * ‖x‖) ∧ (∀ x, ‖x‖ ≤ A.moveBound C * ‖U x‖) ∧
      (∀ y, ‖V y‖ ≤ C * ‖y‖) ∧ (∀ y, ‖y‖ ≤ C * ‖V y‖) ∧
      (∀ x, A.D (U x) = V (A.D x)) := by
  have hf (a : ι) : ‖A.src (R.u a)‖ ≤ A.moveBound C * ‖A.src a‖ := by
    apply A.step hc _ _ (R.first a)
    rw [A.read,A.read,R.intertwine]
    exact R.second _
  have hg (a : ι) : ‖A.src a‖ ≤ A.moveBound C * ‖A.src (R.u a)‖ := by
    apply A.step hc _ _ (R.first_back a)
    rw [A.read,A.read,R.intertwine]
    exact R.second_back _
  obtain ⟨U,hu,hU,hU'⟩ := lift_move A.src A.source_dense R.u R.onto_u hf hg
  obtain ⟨V,hv,hV,hV'⟩ := lift_move A.tgt A.target_dense R.v R.onto_v R.second R.second_back
  refine ⟨U,V,hu,hv,hU,hU',hV,hV',?_⟩
  intro x
  exact A.source_dense.induction_on x
    (isClosed_eq (A.D.continuous.comp U.continuous) (V.continuous.comp A.D.continuous))
    (fun a => by simp only [Function.comp_apply,hu,A.read,hv,R.intertwine])

#print axioms lift_move
#print axioms lift_motion
end Piece
end Knot036.Excision
end
