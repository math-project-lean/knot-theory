import ColumnSegment

namespace Knot036.ShortIndex

open Filter Set
open scoped Topology InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem limit_to_endpoint {r B d : ℝ} (hr : 0 < r) (hB : 0 ≤ B) (F : ℝ → ℝ)
    (hd : ∀ s ∈ Ioc 0 r, ∃ v : ℝ, HasDerivAt F v s ∧ |v| ≤ B)
    (hi : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 d)) :
    |F r - d| ≤ B * r := by
  let G : ℝ → ℝ := fun s => if s = 0 then d else F s
  have hZero : G 0 = d := if_pos rfl
  have hEnd : G r = F r := if_neg hr.ne'
  have hSlope (s : ℝ) (hs : s ∈ Ioc 0 r) :
      ∃ v : ℝ, HasDerivAt G v s ∧ |v| ≤ B := by
    obtain ⟨v, hv, hb⟩ := hd s hs
    refine ⟨v, hv.congr_of_eventuallyEq ?_, hb⟩
    filter_upwards [isOpen_Ioi.mem_nhds (show s ∈ Ioi (0 : ℝ) from hs.1)] with x hx
    exact if_neg (ne_of_gt hx)
  have hZeroContinuous : ContinuousWithinAt G (Ioi 0) 0 := by
    change Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 (G 0))
    rw [hZero]
    refine hi.congr' ?_
    filter_upwards [show ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s from self_mem_nhdsWithin] with s hs
    exact (if_neg (ne_of_gt hs)).symm
  have hContinuous : ContinuousOn G (Icc 0 r) := by
    intro s hs
    by_cases hz : s = 0
    · subst s
      refine hZeroContinuous.insert.mono (fun x hx => mem_insert_iff.mpr ?_)
      rcases eq_or_lt_of_le hx.1 with he | he
      · exact Or.inl he.symm
      · exact Or.inr he
    · obtain ⟨_, hv, _⟩ := hSlope s ⟨lt_of_le_of_ne hs.1 (Ne.symm hz), hs.2⟩
      exact hv.continuousAt.continuousWithinAt
  simpa only [hEnd, hZero] using
    half_bound hr hB G hContinuous (fun s hs => hSlope s ⟨hs.1, hs.2.le⟩)

theorem mixed_segment (U L R V K S : ℝ → H) (d e M t : ℝ) (ht : 0 < t) (hM : 0 ≤ M)
    (hd : ∀ s, 0 < s → HasDerivAt U (R s - L s) s)
    (hd' : ∀ s, 0 < s → HasDerivAt V (S s - K s) s)
    (hsym : ∀ s ∈ Set.Ioo 0 t, inner ℝ (L s) (V (t - s)) = inner ℝ (U s) (K (t - s)))
    (hr : ∀ s ∈ Set.Ioo 0 t,
      |inner ℝ (R s) (V (t - s))| ≤ M ∧ |inner ℝ (U s) (S (t - s))| ≤ M)
    (hi : Tendsto (fun s => inner ℝ (U s) (V (t - s))) (𝓝[>] (0 : ℝ)) (𝓝 d))
    (he : Tendsto (fun s => inner ℝ (V s) (U (t - s))) (𝓝[>] (0 : ℝ)) (𝓝 e)) :
    |d - e| ≤ 2 * M * t := by
  let F : ℝ → ℝ := fun s => ⟪U s, V (t - s)⟫_ℝ
  let G : ℝ → ℝ := fun s => ⟪V s, U (t - s)⟫_ℝ
  have hReflect : G = F ∘ (fun s : ℝ => t - s) := by
    funext s
    change ⟪V s, U (t - s)⟫_ℝ = ⟪U (t - s), V (t - (t - s))⟫_ℝ
    rw [show t - (t - s) = s by ring]
    exact real_inner_comm _ _
  have hTime (s : ℝ) : HasDerivAt (fun r : ℝ => t - r) (-1) s :=
    (hasDerivAt_id s).const_sub t
  have hFDeriv (s : ℝ) (hs : s ∈ Ioo 0 t) :
      ∃ v : ℝ, HasDerivAt F v s ∧ |v| ≤ 2 * M := by
    have hReflected : HasDerivAt (fun r => V (t - r)) (-(S (t - s) - K (t - s))) s := by
      simpa only [Function.comp_def, neg_one_smul] using
        (hd' (t - s) (sub_pos.mpr hs.2)).scomp s (hTime s)
    have hDeriv : HasDerivAt F
        (⟪U s, -(S (t - s) - K (t - s))⟫_ℝ + ⟪R s - L s, V (t - s)⟫_ℝ) s :=
      HasDerivAt.inner (𝕜 := ℝ) (hd s hs.1) hReflected
    have hCancel : ⟪U s, -(S (t - s) - K (t - s))⟫_ℝ + ⟪R s - L s, V (t - s)⟫_ℝ =
        ⟪R s, V (t - s)⟫_ℝ - ⟪U s, S (t - s)⟫_ℝ := by
      simp only [inner_neg_right, inner_sub_right, inner_sub_left, hsym s hs]
      ring
    rw [hCancel] at hDeriv
    obtain ⟨hLeft, hRight⟩ := hr s hs
    obtain ⟨hL₁, hL₂⟩ := abs_le.mp hLeft
    obtain ⟨hR₁, hR₂⟩ := abs_le.mp hRight
    refine ⟨_, hDeriv, abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith only [hL₁, hR₂]
    · linarith only [hL₂, hR₁]
  have hGDeriv (s : ℝ) (hs : s ∈ Ioo 0 t) :
      ∃ v : ℝ, HasDerivAt G v s ∧ |v| ≤ 2 * M := by
    have hs' : t - s ∈ Ioo 0 t := ⟨sub_pos.mpr hs.2, sub_lt_self t hs.1⟩
    obtain ⟨v, hv, hb⟩ := hFDeriv (t - s) hs'
    refine ⟨-v, ?_, by simpa only [abs_neg] using hb⟩
    rw [hReflect]
    simpa only [mul_neg, mul_one] using hv.comp s (hTime s)
  have hMid : 0 < t / 2 := half_pos ht
  have hMidLt : t / 2 < t := by linarith only [ht]
  have hTwo : 0 ≤ 2 * M := mul_nonneg zero_le_two hM
  have hLeft := limit_to_endpoint hMid hTwo F
    (fun s hs => hFDeriv s ⟨hs.1, hs.2.trans_lt hMidLt⟩) hi
  have hRight := limit_to_endpoint hMid hTwo G
    (fun s hs => hGDeriv s ⟨hs.1, hs.2.trans_lt hMidLt⟩) he
  have hSame : G (t / 2) = F (t / 2) := by
    rw [hReflect]
    change F (t - t / 2) = F (t / 2)
    rw [show t - t / 2 = t / 2 by ring]
  rw [hSame] at hRight
  calc
    |d - e| = |(d - F (t / 2)) + (F (t / 2) - e)| := congrArg abs (by ring)
    _ ≤ |d - F (t / 2)| + |F (t / 2) - e| := abs_add_le _ _
    _ = |F (t / 2) - d| + |F (t / 2) - e| := by rw [abs_sub_comm d (F (t / 2))]
    _ ≤ (2 * M) * (t / 2) + (2 * M) * (t / 2) := add_le_add hLeft hRight
    _ = 2 * M * t := by ring

#print axioms mixed_segment

end Knot036.ShortIndex
