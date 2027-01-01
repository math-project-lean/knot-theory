import Mathlib.Analysis.Convex.Function

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1800000

namespace Knot036.Tail

open Set

private theorem convex_of_continuous_midpoint (g : ℝ → ℝ) (hg : ContinuousOn g (Ici 0))
    (hmid : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → g ((x + y) / 2) ≤ (g x + g y) / 2) :
    ConvexOn ℝ (Ici 0) g := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  let point (t : ℝ) := (1 - t) * x + t * y
  let chord (t : ℝ) := (1 - t) * g x + t * g y
  let w (t : ℝ) := g (point t) - chord t
  have hMap : MapsTo point (Icc (0 : ℝ) 1) (Ici 0) := by
    intro t ht
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx) (mul_nonneg ht.1 hy)
  have hPoint : Continuous point :=
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hChord : Continuous chord :=
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hCont : ContinuousOn w (Icc (0 : ℝ) 1) :=
    (hg.comp hPoint.continuousOn hMap).sub hChord.continuousOn
  have hZero : w 0 = 0 := by simp [w, point, chord]
  have hOne : w 1 = 0 := by simp [w, point, chord]
  have hWmid (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
      w ((s + t) / 2) ≤ (w s + w t) / 2 := by
    have hP : point ((s + t) / 2) = (point s + point t) / 2 := by dsimp [point]; ring
    have hC : chord ((s + t) / 2) = (chord s + chord t) / 2 := by dsimp [chord]; ring
    have hG := hmid (point s) (point t) (hMap hs) (hMap ht)
    change g (point ((s + t) / 2)) - chord ((s + t) / 2) ≤
      ((g (point s) - chord s) + (g (point t) - chord t)) / 2
    rw [hP, hC]
    linarith only [hG]
  obtain ⟨m, hm, hMax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) 1).Nonempty from ⟨0, le_rfl, zero_le_one⟩) hCont
  have hUpper (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : w t ≤ w m := hMax ht
  have hMax₀ : w m ≤ 0 := by
    by_cases hHalf : m ≤ 1 / 2
    · have hDouble : 2 * m ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith only [hm.1], by linarith only [hHalf]⟩
      have hM := hWmid 0 (2 * m) (by exact ⟨le_rfl, zero_le_one⟩) hDouble
      rw [show ((0 : ℝ) + 2 * m) / 2 = m by ring, hZero] at hM
      linarith only [hM, hUpper (2 * m) hDouble]
    · have hDouble : 2 * m - 1 ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith only [lt_of_not_ge hHalf], by linarith only [hm.2]⟩
      have hM := hWmid (2 * m - 1) 1 hDouble (by exact ⟨zero_le_one, le_rfl⟩)
      rw [show (2 * m - 1 + 1) / 2 = m by ring, hOne] at hM
      linarith only [hM, hUpper (2 * m - 1) hDouble]
  have hB : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith only [ha, hab]⟩
  have hW : w b ≤ 0 := (hUpper b hB).trans hMax₀
  change g ((1 - b) * x + b * y) - ((1 - b) * g x + b * g y) ≤ 0 at hW
  rw [show 1 - b = a by linarith only [hab]] at hW
  simpa only [smul_eq_mul] using sub_nonpos.mp hW

theorem middle_tilt (f : ℝ → ℝ) (hc : ContinuousOn f (Ici 0))
    (hp : ∀ s, 0 ≤ s → 0 ≤ f s)
    (h : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      2 * u * v * f ((x + y) / 2) ≤ u ^ 2 * f x + v ^ 2 * f y) (c : ℝ) :
    ConvexOn ℝ (Ici 0) (fun s => Real.exp (-c * s) * f s) := by
  let g (s : ℝ) := Real.exp (-c * s) * f s
  have hg : ContinuousOn g (Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hc
  refine convex_of_continuous_midpoint g hg (fun x y hx hy => ?_)
  let a := -c * x / 2
  let b := -c * y / 2
  have ha : Real.exp a ^ 2 = Real.exp (-c * x) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    dsimp [a]
    ring
  have hb : Real.exp b ^ 2 = Real.exp (-c * y) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    dsimp [b]
    ring
  have hab : Real.exp a * Real.exp b = Real.exp (-c * ((x + y) / 2)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [a, b]
    ring
  have hTilt := h x y hx hy (Real.exp a) (Real.exp b) (Real.exp_pos _).le (Real.exp_pos _).le
  rw [mul_assoc (2 : ℝ) (Real.exp a) (Real.exp b), hab, ha, hb] at hTilt
  have hDouble : 2 * g ((x + y) / 2) ≤ g x + g y := by
    simpa only [g, mul_assoc] using hTilt
  linarith only [hDouble]

#print axioms middle_tilt

end Knot036.Tail
end
