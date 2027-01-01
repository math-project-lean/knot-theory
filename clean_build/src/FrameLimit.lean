import ColumnSegment

namespace Knot036.ShortIndex

open Filter Set
open scoped Topology InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false

variable {H Z : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [hCompleteH : CompleteSpace H]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [hCompleteZ : CompleteSpace Z]

/- A bounded weakly convergent column is strongly continuous when the reflected derivative terms cancel. -/
include hCompleteH hCompleteZ in
theorem frame_strong (V R L : ℝ → Z →L[ℝ] H) {T M : ℝ}
    (hT : 0 < T) (hM : 0 ≤ M)
    (hU : ∀ s ∈ Ioc 0 T, ‖V s‖ ≤ M)
    (hR : ∀ s ∈ Ioc 0 T, ‖R s‖ ≤ M*s)
    (hd : ∀ s : ℝ, 0 < s → ∀ x, HasDerivAt (fun t => V t x) (R s x - L s x) s)
    (hsym : ∀ s : ℝ, 0 < s → ∀ r : ℝ, 0 < r → ∀ x y,
      ⟪L s x,V r y⟫_ℝ = ⟪V s x,L r y⟫_ℝ)
    (hw : ∀ x y, Tendsto (fun t => ⟪V t x,y⟫_ℝ) (𝓝[>] 0) (𝓝 ⟪V 0 x,y⟫_ℝ))
    (x : Z) : ContinuousOn (fun t => V t x) (Ici 0) := by
  let U : ℝ → H := fun t => V t x
  let l : Filter ℝ := 𝓝[>] (0 : ℝ)
  let B := M * ‖x‖
  let C := (M * T * ‖x‖) * B
  have hB : 0 ≤ B := mul_nonneg hM (norm_nonneg x)
  have hRB : 0 ≤ M * T * ‖x‖ := mul_nonneg (mul_nonneg hM hT.le) (norm_nonneg x)
  have hC : 0 ≤ C := mul_nonneg hRB hB
  have hTime : Tendsto (fun t : ℝ => t) l (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hPositive : ∀ᶠ t in l, t ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hNear (a : ℝ) (ha : 0 < a) : ∀ᶠ t in l, t ∈ Ioo 0 a :=
    by
      filter_upwards [hPositive,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)] with t ht ha
      exact ⟨ht,ha⟩
  have hBound (t : ℝ) (ht : t ∈ Ioc 0 T) : ‖U t‖ ≤ B :=
    ((V t).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hU t ht) (norm_nonneg x))
  have hResBound (t : ℝ) (ht : t ∈ Ioc 0 T) : ‖R t x‖ ≤ M * T * ‖x‖ :=
    ((R t).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right ((hR t ht).trans (mul_le_mul_of_nonneg_left ht.2 hM))
        (norm_nonneg x))
  have hInit (t : ℝ) (ht : 0 < t) :
      Tendsto (fun s => ⟪U s,U (2*t-s)⟫_ℝ) l (𝓝 ⟪U 0,U (2*t)⟫_ℝ) := by
    have hReflect : Tendsto (fun s : ℝ => 2*t-s) l (𝓝 (2*t)) := by
      simpa only [sub_zero] using (tendsto_const_nhds.sub hTime :
        Tendsto (fun s : ℝ => 2*t-s) l (𝓝 (2*t-0)))
    have hAt : ContinuousAt U (2*t) := (hd (2*t) (mul_pos zero_lt_two ht) x).continuousAt
    have hMove : Tendsto (fun s : ℝ => U (2*t-s)) l (𝓝 (U (2*t))) :=
      hAt.tendsto.comp hReflect
    let err : ℝ → ℝ := fun s => ⟪U s,U (2*t-s)-U (2*t)⟫_ℝ
    have hMoveNorm := (hMove.sub_const (U (2*t))).norm.const_mul B
    rw [sub_self, norm_zero, mul_zero] at hMoveNorm
    have hErrBound : ∀ᶠ s in l, ‖err s‖ ≤ B * ‖U (2*t-s)-U (2*t)‖ := by
      filter_upwards [hNear T hT] with s hs
      change ‖⟪U s,U (2*t-s)-U (2*t)⟫_ℝ‖ ≤ _
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hBound s ⟨hs.1, hs.2.le⟩) (norm_nonneg _))
    have hErr : Tendsto err l (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall (fun s => norm_nonneg (err s))) hErrBound hMoveNorm)
    have hPair : Tendsto (fun s => ⟪U s,U (2*t)⟫_ℝ) l (𝓝 ⟪U 0,U (2*t)⟫_ℝ) :=
      hw x (U (2*t))
    have hSum := hErr.add hPair
    rw [zero_add] at hSum
    refine hSum.congr' (Eventually.of_forall (fun s => ?_))
    change ⟪U s,U (2*t-s)-U (2*t)⟫_ℝ + ⟪U s,U (2*t)⟫_ℝ = ⟪U s,U (2*t-s)⟫_ℝ
    rw [inner_sub_right, sub_add_cancel]
  have hSegment (t : ℝ) (ht : 0 < t) (htT : 2*t ≤ T) :
      |‖U t‖ ^ 2 - ⟪U 0,U (2*t)⟫_ℝ| ≤ 2*C*t := by
    apply column_segment U (fun s => L s x) (fun s => R s x)
      ⟪U 0,U (2*t)⟫_ℝ C t ht hC (fun s hs => hd s hs x) ?_ ?_ (hInit t ht)
    · intro s hs
      exact hsym s hs.1 (2*t-s) (by linarith only [ht, hs.2]) x x
    · intro s hs
      have hsT : s ∈ Ioc 0 T := ⟨hs.1, by linarith only [htT, hs.2, ht]⟩
      have hrT : 2*t-s ∈ Ioc 0 T :=
        ⟨by linarith only [ht, hs.2], by linarith only [htT, hs.1]⟩
      refine ⟨(abs_real_inner_le_norm _ _).trans ?_, (abs_real_inner_le_norm _ _).trans ?_⟩
      · exact mul_le_mul (hResBound s hsT) (hBound (2*t-s) hrT) (norm_nonneg _) hRB
      · exact (mul_le_mul (hBound s hsT) (hResBound (2*t-s) hrT) (norm_nonneg _) hB).trans_eq
          (mul_comm _ _)
  have hDouble : Tendsto (fun t : ℝ => 2*t) l l := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa only [mul_zero] using hTime.const_mul (2 : ℝ),
      hPositive.mono (fun t ht => show 0 < (2:ℝ)*t from mul_pos zero_lt_two (show 0 < t from ht))⟩
  have hWeakDouble : Tendsto (fun t => ⟪U 0,U (2*t)⟫_ℝ) l (𝓝 ⟪U 0,U 0⟫_ℝ) :=
    ((hw x (U 0)).comp hDouble).congr'
      (Eventually.of_forall (fun t => real_inner_comm (U 0) (U (2*t))))
  let err : ℝ → ℝ := fun t => ‖U t‖ ^ 2 - ⟪U 0,U (2*t)⟫_ℝ
  have hErrBound : ∀ᶠ t in l, ‖err t‖ ≤ 2*C*t := by
    filter_upwards [hNear (T/2) (half_pos hT)] with t ht
    simpa only [err, Real.norm_eq_abs] using hSegment t ht.1 (by linarith only [ht.2])
  have hErr : Tendsto err l (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall (fun t => norm_nonneg (err t))) hErrBound
      (by simpa only [mul_zero] using hTime.const_mul (2*C)))
  have hSquare : Tendsto (fun t => ‖U t‖ ^ 2) l (𝓝 (‖U 0‖ ^ 2)) := by
    simpa only [err, sub_add_cancel, zero_add, real_inner_self_eq_norm_sq] using hErr.add hWeakDouble
  have hWeakSelf : Tendsto (fun t => ⟪U t,U 0⟫_ℝ) l (𝓝 ⟪U 0,U 0⟫_ℝ) := hw x (U 0)
  have hDistanceSq : Tendsto (fun t => ‖U t-U 0‖ ^ 2) l (𝓝 0) := by
    have h := (hSquare.sub (hWeakSelf.const_mul (2 : ℝ))).add_const (‖U 0‖ ^ 2)
    rw [real_inner_self_eq_norm_sq, show ‖U 0‖ ^ 2 - 2 * ‖U 0‖ ^ 2 + ‖U 0‖ ^ 2 = 0 by ring] at h
    exact h.congr' (Eventually.of_forall (fun t => (norm_sub_sq_real (U t) (U 0)).symm))
  have hDistance : Tendsto (fun t => ‖U t-U 0‖) l (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hDistanceSq
  have hDiff : Tendsto (fun t => U t-U 0) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hDistance
  have hRight : ContinuousWithinAt U (Ioi 0) 0 := by
    simpa only [ContinuousWithinAt, l, sub_add_cancel, zero_add] using hDiff.add_const (U 0)
  intro t ht
  rcases eq_or_lt_of_le (show 0 ≤ t from ht) with h | h
  · subst t
    refine hRight.insert.mono (fun s hs => mem_insert_iff.mpr ?_)
    rcases eq_or_lt_of_le (show 0 ≤ s from hs) with h | h
    · exact Or.inl h.symm
    · exact Or.inr h
  · exact (hd t h x).continuousAt.continuousWithinAt

#print axioms frame_strong

end Knot036.ShortIndex
