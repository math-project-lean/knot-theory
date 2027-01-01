import ShortSegment
import WeakPair
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Knot036.ShortIndex

open Filter Set
open scoped Topology InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The symmetric terms cancel in the derivative of the reflected column pairing. -/
theorem column_segment (U L R : ℝ → H) (d M t : ℝ) (ht : 0 < t) (hM : 0 ≤ M)
    (hd : ∀ s : ℝ, 0 < s → HasDerivAt U (R s - L s) s)
    (hsym : ∀ s ∈ Set.Ioo 0 t, ⟪L s,U (2*t-s)⟫_ℝ = ⟪U s,L (2*t-s)⟫_ℝ)
    (hr : ∀ s ∈ Set.Ioo 0 t,
      |⟪R s,U (2*t-s)⟫_ℝ| ≤ M ∧ |⟪U s,R (2*t-s)⟫_ℝ| ≤ M)
    (hinit : Filter.Tendsto (fun s => ⟪U s,U (2*t-s)⟫_ℝ) (𝓝[>] (0:ℝ)) (𝓝 d)) :
    |‖U t‖ ^ 2 - d| ≤ 2 * M * t := by
  let G : ℝ → ℝ := fun s => ⟪U s,U (2*t-s)⟫_ℝ
  let F : ℝ → ℝ := fun s => if s = 0 then d else G s
  have hFzero : F 0 = d := ite_eq_left rfl
  have hFderiv (s : ℝ) (hs : 0 < s) (hst : s ≤ t) :
      HasDerivAt F
        (⟪U s, -(R (2*t-s) - L (2*t-s))⟫_ℝ +
          ⟪R s - L s, U (2*t-s)⟫_ℝ) s := by
    have hRefPos : 0 < 2*t-s := by linarith only [ht, hst]
    have hRef : HasDerivAt (fun x : ℝ => 2*t-x) (-1) s :=
      (hasDerivAt_id s).const_sub (2*t)
    have hSecond : HasDerivAt (fun x => U (2*t-x)) (-(R (2*t-s) - L (2*t-s))) s := by
      simpa only [Function.comp_def, neg_one_smul] using
        (hd (2*t-s) hRefPos).scomp s hRef
    have hGderiv :
        HasDerivAt G
          (⟪U s, -(R (2*t-s) - L (2*t-s))⟫_ℝ +
            ⟪R s - L s, U (2*t-s)⟫_ℝ) s :=
      HasDerivAt.inner (𝕜 := ℝ) (hd s hs) hSecond
    apply hGderiv.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds (show s ∈ Ioi (0 : ℝ) from hs)] with x hx
    exact ite_eq_right (ne_of_gt hx)
  have hAtZero : ContinuousWithinAt F (Ioi 0) 0 := by
    change Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0))
    rw [hFzero]
    refine hinit.congr' ?_
    filter_upwards
      [show ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi (0 : ℝ) from self_mem_nhdsWithin] with x hx
    exact (ite_eq_right (ne_of_gt hx)).symm
  have hContinuous : ContinuousOn F (Icc 0 t) := by
    intro s hs
    by_cases hzero : s = 0
    · subst s
      refine hAtZero.insert.mono (fun x hx => mem_insert_iff.mpr ?_)
      rcases eq_or_lt_of_le hx.1 with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
    · have hpos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hzero)
      exact (hFderiv s hpos hs.2).continuousAt.continuousWithinAt
  have hBounded (s : ℝ) (hs : s ∈ Ioo 0 t) :
      ∃ v : ℝ, HasDerivAt F v s ∧ |v| ≤ 2*M := by
    have hDiff := hFderiv s hs.1 hs.2.le
    have hCancel :
        ⟪U s, -(R (2*t-s) - L (2*t-s))⟫_ℝ + ⟪R s - L s, U (2*t-s)⟫_ℝ =
          ⟪R s,U (2*t-s)⟫_ℝ - ⟪U s,R (2*t-s)⟫_ℝ := by
      simp only [inner_neg_right, inner_sub_right, inner_sub_left, hsym s hs]
      ring
    rw [hCancel] at hDiff
    obtain ⟨hLeft, hRight⟩ := hr s hs
    obtain ⟨hL₁, hL₂⟩ := abs_le.mp hLeft
    obtain ⟨hR₁, hR₂⟩ := abs_le.mp hRight
    refine ⟨_, hDiff, abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith only [hL₁, hR₂]
    · linarith only [hL₂, hR₁]
  have hFt : F t = ‖U t‖ ^ 2 := by
    change (if t = 0 then d else ⟪U t,U (2*t-t)⟫_ℝ) = ‖U t‖ ^ 2
    rw [ite_eq_right ht.ne', show 2*t-t = t by ring, real_inner_self_eq_norm_sq]
  have hM₂ : (0 : ℝ) ≤ 2*M := mul_nonneg zero_le_two hM
  simpa only [hFt, hFzero] using half_bound ht hM₂ F hContinuous hBounded

#print axioms column_segment

end Knot036.ShortIndex
