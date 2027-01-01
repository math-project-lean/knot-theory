import AffineRows
import AffineRecurrence

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
open Finset
open scoped BigOperators Matrix
namespace Knot036.Gaussian


variable {S I : Type*} [Fintype S] [Fintype I] [DecidableEq S] [DecidableEq I]
  {P : S → S → (Poly →ₗ[ℝ] Poly)} {Q : I → I → (Poly →ₗ[ℝ] Poly)}
  {V : S × I → S × I → ℝ} {L L₀ : Corrections (S × I)}
  {a : ℝ} {U U₀ : ℕ → KernelMatrix (S × I)}

theorem Separated.affine_four (d : Separated P Q V L L₀)
    (h : matrixSolved L a U) (h₀ : matrixSolved L₀ a U₀)
    (D : S → S → (Poly →ₗ[ℝ] Poly))
    (hz : ∀ K, applyRows L 0 K = spinAct D K)
    (hz₀ : ∀ K, applyRows L₀ 0 K = spinAct D K)
    (hδ : ∀ K, PureRows K → ColourFree (applyRows L 2 K - applyRows L₀ 2 K)) :
    transport 4 (tracePoly (U 4 - U₀ 4)) +
      tracePoly (applyRows L 3 (scalarId a) - applyRows L₀ 3 (scalarId a)) =
      (2 * a) • (MvPolynomial.C (squareSum V) : Poly) := by
  have he := d.two_affine h h₀ (fun K => (hz K).trans (hz₀ K).symm)
  have eq₁ : U 1 = U₀ 1 := by
    apply mt_injective 1 (by decide)
    rw [h.first_eq,h₀.first_eq,hz,hz₀]
  have hsc : PureRows (scalarId (I:=S × I) a) := PureRows.scalar a
  have hf₁ : PureRows (U₀ 1) := by
    apply PureRows.of_mt 1 (by decide)
    rw [h₀.first_eq,hz₀]
    exact (hsc.spin D).neg
  have hf₂ : PureRows (U₀ 2) := by
    apply PureRows.of_mt 2 (by decide)
    rw [h₀.second_eq,d.base,hz₀]
    exact ((hsc.spin P).add (hf₁.spin D)).neg
  have h₂ : ColourFree (U 2 - U₀ 2) := by
    rw [he, sub_right_comm, sub_self, zero_sub]
    exact ((ColourFree.lift V d.colour).smul a).neg
  have hi : ColourFree (applyRows L 1 (U 1) - applyRows L₀ 1 (U₀ 1)) := by
    rw [eq₁,d.twisted,d.base,add_sub_right_comm,add_sub_cancel_left]
    exact (hf₁.colour Q d.traceless).add ((hf₁.left V d.colour).smul 2)
  have h₃ : ColourFree (U 3 - U₀ 3) := by
    apply ColourFree.of_mt 3 (by decide)
    have ht := (((hδ _ hsc).add hi).add (h₂.spin D)).neg
    convert ht using 1
    rw [mt_sub,h.third_eq,h₀.third_eq,hz,hz₀,spinAct_sub]
    abel
  have hd₁ := (hδ _ hf₁).trace
  have hd₂ := d.iterate_affine a (U 2) (U₀ 2) he hf₂
  have hd₃ := (h₃.spin D).trace
  rw [spinAct_sub] at hd₃
  have hexpr :
      mt 4 (U 4 - U₀ 4) + (applyRows L 3 (scalarId a) - applyRows L₀ 3 (scalarId a)) =
      (0 - (applyRows L 2 (U₀ 1) - applyRows L₀ 2 (U₀ 1))) -
      (applyRows L 1 (U 2) - applyRows L₀ 1 (U₀ 2)) -
      (spinAct D (U 3) - spinAct D (U₀ 3)) := by
    rw [mt_sub,h.fourth_eq,h₀.fourth_eq,eq₁,hz,hz₀]
    abel
  have hTr := congrArg tracePoly hexpr
  rw [tracePoly_add,trace_mt] at hTr
  conv_rhs at hTr => rw [tracePoly_sub,hd₃,tracePoly_sub,hd₂,tracePoly_sub,hd₁]
  have ht : tracePoly (0 : KernelMatrix (S × I)) = 0 := by simp [tracePoly]
  simpa only [ht,sub_zero,zero_sub,neg_neg] using hTr

#print axioms Separated.affine_four
end Knot036.Gaussian
end
