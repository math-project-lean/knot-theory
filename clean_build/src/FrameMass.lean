import ColumnDiagonal

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open ContinuousLinearMap
open scoped RealInnerProductSpace InnerProductSpace BigOperators

namespace Knot036.ShortIndex

variable {ι H Z : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

variable (j : H →ₗᵢ[ℝ] Z) (V : Z →L[ℝ] H)
local notation "U" => V.comp j.toContinuousLinearMap

private theorem frame_orthogonal (x y : H) :
    ⟪adjoint V x - j (adjoint (U) x), j y⟫_ℝ = 0 := by
  have hRead : ⟪adjoint V x, j y⟫_ℝ = ⟪adjoint (U) x, y⟫_ℝ :=
    (adjoint_inner_left V (j y) x).trans (adjoint_inner_left (U) y x).symm
  rw [inner_sub_left, hRead, j.inner_map_map, sub_self]

private theorem frame_pythagoras (x y : H) :
    ‖adjoint V x - j y‖ ^ 2 =
      ‖adjoint V x - j (adjoint (U) x)‖ ^ 2 + ‖adjoint (U) x - y‖ ^ 2 := by
  let a := adjoint V x - j (adjoint (U) x)
  let b := adjoint (U) x - y
  have hSplit : adjoint V x - j y = a + j b := by
    dsimp only [a, b]
    rw [map_sub, ← add_sub_assoc, sub_add_cancel]
  have hOrth : ⟪a, j b⟫_ℝ = 0 := frame_orthogonal j V x b
  change ‖adjoint V x - j y‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2
  rw [hSplit, norm_add_sq_real, hOrth, j.norm_map] <;> ring

private theorem frame_difference (x : H) :
    0 ≤ ‖adjoint V x‖ ^ 2 - ‖adjoint (U) x‖ ^ 2 ∧
      ‖adjoint V x‖ ^ 2 - ‖adjoint (U) x‖ ^ 2 ≤ ‖adjoint V x - j ((U) x)‖ ^ 2 := by
  have hZero : ‖adjoint V x‖ ^ 2 =
      ‖adjoint V x - j (adjoint (U) x)‖ ^ 2 + ‖adjoint (U) x‖ ^ 2 := by
    simpa only [map_zero, sub_zero] using frame_pythagoras j V x (0 : H)
  have hDiff : ‖adjoint V x‖ ^ 2 - ‖adjoint (U) x‖ ^ 2 =
      ‖adjoint V x - j (adjoint (U) x)‖ ^ 2 := by
    rw [hZero, add_sub_cancel_right]
  rw [hDiff, frame_pythagoras j V x ((U) x)]
  exact ⟨sq_nonneg _, le_add_of_nonneg_right (sq_nonneg _)⟩

private theorem frame_adjoint_hs (e : HilbertBasis ι ℝ H)
    {c : ℝ} (hV : HSBound e (adjoint V) c) :
    HSBound e (adjoint (U)) c := by
  have hPoint (i : ι) : ‖adjoint (U) (e i)‖ ^ 2 ≤ ‖adjoint V (e i)‖ ^ 2 :=
    sub_nonneg.mp (frame_difference j V (e i)).1
  have hs := Summable.of_nonneg_of_le (fun i => sq_nonneg (‖adjoint (U) (e i)‖)) hPoint hV.2.1
  exact ⟨hV.1, hs, (hs.tsum_le_tsum hPoint hV.2.1).trans hV.2.2⟩

theorem frame_hs (e : HilbertBasis ι ℝ H) (j : H →ₗᵢ[ℝ] Z) (V : Z →L[ℝ] H)
    {c : ℝ} (hV : HSBound e (adjoint V) c) :
    HSBound e (V.comp j.toContinuousLinearMap) c := by
  simpa only [adjoint_adjoint] using (frame_adjoint_hs j V e hV).adjoint_bound e

theorem frame_mass (e : HilbertBasis ι ℝ H) (j : H →ₗᵢ[ℝ] Z) (V : Z →L[ℝ] H)
    {c r : ℝ} (hV : HSBound e (adjoint V) c)
    (hE : HSBound e (adjoint V - j.toContinuousLinearMap.comp (V.comp j.toContinuousLinearMap)) r) :
    |(∑' i, ‖adjoint V (e i)‖ ^ 2) - mass e (V.comp j.toContinuousLinearMap)| ≤ r ^ 2 := by
  have hU := frame_adjoint_hs j V e hV
  rw [mass_adjoint (frame_hs e j V hV), mass]
  have hSum := hV.2.1.hasSum.sub hU.2.1.hasSum
  rw [← hSum.tsum_eq]
  have hNonneg : 0 ≤ ∑' i : ι, (‖adjoint V (e i)‖ ^ 2 - ‖adjoint (V.comp j.toContinuousLinearMap) (e i)‖ ^ 2) :=
    tsum_nonneg (fun i => (frame_difference j V (e i)).1)
  rw [abs_of_nonneg hNonneg]
  have hPoint (i : ι) : ‖adjoint V (e i)‖ ^ 2 - ‖adjoint (V.comp j.toContinuousLinearMap) (e i)‖ ^ 2 ≤
      ‖(adjoint V - j.toContinuousLinearMap.comp (V.comp j.toContinuousLinearMap)) (e i)‖ ^ 2 :=
    (frame_difference j V (e i)).2
  exact (hSum.summable.tsum_le_tsum hPoint hE.2.1).trans hE.2.2

#print axioms frame_hs
#print axioms frame_mass
end Knot036.ShortIndex
