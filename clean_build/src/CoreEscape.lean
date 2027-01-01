import EscapeCore

/-! Compact-core conditions yielding two bounded sequences of escape maps. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1540000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
open ContinuousLinearMap Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace Knot036.Excision
open Piece

variable {ι κ ι' κ' : Type*}
  [AddCommGroup ι] [Module ℝ ι] [AddCommGroup κ] [Module ℝ κ]
  [AddCommGroup ι'] [Module ℝ ι'] [AddCommGroup κ'] [Module ℝ κ']

namespace Piece
structure Travels (A : Piece ι κ) (C : ℝ) where
  hc : 0 ≤ C
  R : ℕ → Motion A C
  undo : ℕ → ι → ι
  undoT : ℕ → κ → κ
  right : ∀ n a, (R n).u (undo n a) = a
  rightT : ∀ n a, (R n).v (undoT n a) = a
  away : ∀ a b, ∀ᶠ n : ℕ in atTop, ⟪A.src (undo n a),A.src b⟫_ℝ = 0
  awayT : ∀ a b, ∀ᶠ n : ℕ in atTop, ⟪A.tgt (undoT n a),A.tgt b⟫_ℝ = 0

theorem Travels.escape (A : Piece ι κ) {C : ℝ} (P : Travels A C) :
    ∃ (U : ℕ → A.X ≃L[ℝ] A.X) (V : ℕ → A.Y ≃L[ℝ] A.Y),
      Escape U (A.moveBound C) ∧ Escape V C ∧
      (∀ n x, A.D (U n x) = V n (A.D x)) ∧
      (∀ n a, U n (A.src a) = A.src ((P.R n).u a)) ∧
      (∀ n b, (V n).symm (A.tgt b) = A.tgt (P.undoT n b)) := by
  choose U V hu hv hu₁ hu₂ hv₁ hv₂ hD using fun n => A.lift_motion P.hc (P.R n)
  have hM : 0 ≤ A.moveBound C := mul_nonneg P.hc (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have h₁ (n : ℕ) (x : A.X) : ‖(U n).symm x‖ ≤ A.moveBound C * ‖x‖ := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hu₂ n ((U n).symm x)
  have h₂ (n : ℕ) (x : A.Y) : ‖(V n).symm x‖ ≤ C * ‖x‖ := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hv₂ n ((V n).symm x)
  have he (n : ℕ) (a : ι) : (U n).symm (A.src a) = A.src (P.undo n a) := by
    apply (U n).injective
    rw [ContinuousLinearEquiv.apply_symm_apply,hu,P.right]
  have hf (n : ℕ) (a : κ) : (V n).symm (A.tgt a) = A.tgt (P.undoT n a) := by
    apply (V n).injective
    rw [ContinuousLinearEquiv.apply_symm_apply,hv,P.rightT]
  refine ⟨U,V,⟨hM,hu₁,h₁,?_⟩,⟨P.hc,hv₁,h₂,?_⟩,hD,hu,hf⟩
  · refine weak_of_dense_eventually_zero (fun n => (U n).symm.toContinuousLinearMap)
      _ hM h₁ A.src A.source_dense ?_
    intro a b
    filter_upwards [P.away a b] with n hn
    change ⟪(U n).symm (A.src a),A.src b⟫_ℝ = 0
    rw [he,hn]
  · refine weak_of_dense_eventually_zero (fun n => (V n).symm.toContinuousLinearMap)
      _ P.hc h₂ A.tgt A.target_dense ?_
    intro a b
    filter_upwards [P.awayT a b] with n hn
    change ⟪(V n).symm (A.tgt a),A.tgt b⟫_ℝ = 0
    rw [hf,hn]

#print axioms Travels.escape
end Piece
end Knot036.Excision
end
