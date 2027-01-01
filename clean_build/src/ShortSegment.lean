import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Knot036.ShortIndex

open Set

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

private theorem monotone_segment {t : ℝ} (H : ℝ → ℝ)
    (hc : ContinuousOn H (Icc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, ∃ v : ℝ, HasDerivAt H v s ∧ 0 ≤ v) :
    MonotoneOn H (Icc 0 t) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hc
  · intro s hs
    rw [interior_Icc] at hs
    obtain ⟨v, hv, _⟩ := hd s hs
    exact hv.differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    obtain ⟨v, hv, hv₀⟩ := hd s hs
    rwa [hv.deriv]

private theorem compare_segment {t : ℝ} (ht : 0 < t) (F G : ℝ → ℝ)
    (hF : ContinuousOn F (Icc 0 t)) (hG : ContinuousOn G (Icc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, ∃ v w : ℝ,
      HasDerivAt F v s ∧ HasDerivAt G w s ∧ |v| ≤ w) :
    |F t - F 0| ≤ G t - G 0 := by
  have hmSub : MonotoneOn (fun x => G x - F x) (Icc 0 t) := by
    refine monotone_segment _ (hG.sub hF) (fun s hs => ?_)
    obtain ⟨v, w, hv, hw, hbound⟩ := hd s hs
    exact ⟨w-v, hw.sub hv, sub_nonneg.mpr ((le_abs_self v).trans hbound)⟩
  have hmAdd : MonotoneOn (fun x => G x + F x) (Icc 0 t) := by
    refine monotone_segment _ (hG.add hF) (fun s hs => ?_)
    obtain ⟨v, w, hv, hw, hbound⟩ := hd s hs
    have hlow : -w ≤ v := (abs_le.mp hbound).1
    exact ⟨w+v, hw.add hv, by linarith only [hlow]⟩
  have h0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.le⟩
  have hT : t ∈ Icc 0 t := ⟨ht.le, le_rfl⟩
  have hSub := hmSub h0 hT ht.le
  have hAdd := hmAdd h0 hT ht.le
  exact abs_le.mpr ⟨by linarith only [hAdd], by linarith only [hSub]⟩

/-- A sum of two inverse square-root endpoint bounds controls the endpoint difference. -/
theorem endpoint_bound {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M) (F : ℝ → ℝ)
    (hc : ContinuousOn F (Set.Icc 0 t))
    (hd : ∀ s ∈ Set.Ioo 0 t, ∃ v : ℝ,
      HasDerivAt F v s ∧ |v| ≤ M * (1 / Real.sqrt s + 1 / Real.sqrt (t-s))) :
    |F t - F 0| ≤ 4 * M * Real.sqrt t := by
  let G : ℝ → ℝ := fun s => 2 * |M| * (Real.sqrt s - Real.sqrt (t-s))
  have hG : Continuous G :=
    continuous_const.mul
      (Real.continuous_sqrt.sub (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
  have hGd (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt G (|M| * (1 / Real.sqrt s + 1 / Real.sqrt (t-s))) s := by
    have hs₀ : 0 < s := hs.1
    have hs₁ : 0 < t-s := sub_pos.mpr hs.2
    have hLeft := Real.hasDerivAt_sqrt (ne_of_gt hs₀)
    have hSub : HasDerivAt (fun x : ℝ => t-x) (-1) s :=
      (hasDerivAt_id s).const_sub t
    have hRight := hSub.sqrt (show t-s ≠ 0 from ne_of_gt hs₁)
    have hBoth := (hLeft.sub hRight).const_mul (2 * |M|)
    have hEq :
        (2 * |M|) * (1 / (2 * Real.sqrt s) - (-1) / (2 * Real.sqrt (t-s))) =
          |M| * (1 / Real.sqrt s + 1 / Real.sqrt (t-s)) := by
      have hs' : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hs₀)
      have ht' : Real.sqrt (t-s) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hs₁)
      field_simp [hs', ht'] <;> ring
    rw [hEq] at hBoth
    exact hBoth
  have hBound := compare_segment ht F G hc hG.continuousOn (fun s hs => by
    obtain ⟨v, hv, hle⟩ := hd s hs
    exact ⟨v, _, hv, hGd s hs, by simpa only [abs_of_nonneg hM] using hle⟩)
  have hEndpoint : G t - G 0 = 4 * M * Real.sqrt t := by
    simp only [G, abs_of_nonneg hM, sub_self, sub_zero, Real.sqrt_zero, zero_sub]
    ring
  rwa [hEndpoint] at hBound

/-- A uniform derivative bound controls the difference on the closed segment. -/
theorem half_bound {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M) (F : ℝ → ℝ)
    (hc : ContinuousOn F (Set.Icc 0 t))
    (hd : ∀ s ∈ Set.Ioo 0 t, ∃ v : ℝ, HasDerivAt F v s ∧ |v| ≤ M) :
    |F t - F 0| ≤ M * t := by
  let G : ℝ → ℝ := fun s => |M| * s
  have hG : Continuous G := continuous_const.mul continuous_id
  have hBound := compare_segment ht F G hc hG.continuousOn (fun s hs => by
    obtain ⟨v, hv, hle⟩ := hd s hs
    have hw : HasDerivAt G |M| s := by
      simpa only [G, id_eq, mul_one] using (hasDerivAt_id s).const_mul (|M|)
    exact ⟨v, |M|, hv, hw, by simpa only [abs_of_nonneg hM] using hle⟩)
  simpa only [G, abs_of_nonneg hM, mul_zero, sub_zero] using hBound

#print axioms endpoint_bound
#print axioms half_bound

end Knot036.ShortIndex
