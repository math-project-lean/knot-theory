import KnotHolonomy.ProofExecution20261113.OriginalRelativeCoulombOverlapKeepsItsActualLimit

noncomputable section

open Filter MeasureTheory Set
open scoped _root_.Topology ContDiff ENNReal

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalFilledBallEnergyExtendsAcrossItsActualCenter

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)

def ExpectedWholeB2585 : Prop :=
  ∀ (R : ℝ), 0 < R →
    let W := Metric.ball (0 : E4) R
    let ν := (volume : Measure E4).restrict W
    ∃ (r : ℕ → ℝ) (K U : ℕ → Set E4) (χ : ℕ → E4 → ℝ),
      StrictAnti r ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ n, 0 < r n ∧ 2 * r n < R ∧
        K n = {x : E4 | r n ≤ ‖x‖ ∧ ‖x‖ ≤ R - r n}) ∧
      (∀ n, IsCompact (K n) ∧ K n ⊆ interior (K (n + 1))) ∧
      (∀ n, IsOpen (U n) ∧ K n ⊆ U n ∧ U n ⊆ W \ {(0 : E4)} ∧
        ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧
        tsupport (χ n) ⊆ {x : E4 | r n / 2 < ‖x‖ ∧ ‖x‖ < R - r n / 2} ∧
        ∀ x ∈ U n, χ n x = 1) ∧
      (⋃ n, K n) = W \ {(0 : E4)} ∧
      ∀ (reg raw : E4 → ℝ), Integrable raw ν →
        (∀ n, reg =ᵐ[(volume : Measure E4).restrict (K n)] raw) →
        reg =ᵐ[ν] raw ∧ Integrable reg ν ∧
        ∀ S : Set E4, (∫ x in S, reg x ∂ν) = ∫ x in S, raw x ∂ν

end KnotHolonomy.ProofExecution20261113.OriginalFilledBallEnergyExtendsAcrossItsActualCenter

namespace KnotHolonomy.ProofExecution20261113.OriginalFilledBallEnergyExtendsAcrossItsActualCenter

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
  (the_actual_compact_overlap_has_its_common_supported_cutoff)

theorem the_same_filled_ball_energy_extends_across_its_actual_center :
    ExpectedWholeB2585 := by
  intro R hR W ν
  let r (n : ℕ) : ℝ := R / ((n : ℝ) + 3)
  let K (n : ℕ) : Set E4 := {x | r n ≤ ‖x‖ ∧ ‖x‖ ≤ R - r n}
  let O (n : ℕ) : Set E4 := {x | r n / 2 < ‖x‖ ∧ ‖x‖ < R - r n / 2}
  have hrPos (n : ℕ) : 0 < r n := by
    exact div_pos hR (by positivity)
  have hrAnti : StrictAnti r := by
    intro m n hmn
    have hCast : (m : ℝ) < n := Nat.cast_lt.mpr hmn
    have hDen : (m : ℝ) + 3 < (n : ℝ) + 3 := by linarith
    exact div_lt_div_of_pos_left hR (by positivity : 0 < (m : ℝ) + 3) hDen
  have hrZero : Tendsto r atTop (𝓝 0) := by
    have hDen : Tendsto (fun n : ℕ => (n : ℝ) + 3) atTop atTop :=
      tendsto_atTop_add_const_right atTop (3 : ℝ) tendsto_natCast_atTop_atTop
    exact hDen.const_div_atTop R
  have hrSmall (n : ℕ) : 2 * r n < R := by
    have hDen : (2 : ℝ) < (n : ℝ) + 3 := by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      2 * r n = (R * 2) / ((n : ℝ) + 3) := by
        dsimp only [r]
        rw [← mul_div_assoc, mul_comm 2 R]
      _ < R := (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 3)).mpr
        (mul_lt_mul_of_pos_left hDen hR)
  have hCompact (n : ℕ) : IsCompact (K n) := by
    have hClosed : IsClosed (K n) :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    refine (isCompact_closedBall (0 : E4) R).of_isClosed_subset hClosed ?_
    intro x hx
    exact Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]
      exact hx.2.trans (sub_le_self R (hrPos n).le))
  have hNested (n : ℕ) : K n ⊆ interior (K (n + 1)) := by
    let T : Set E4 := {x | r (n + 1) < ‖x‖ ∧ ‖x‖ < R - r (n + 1)}
    have hOpen : IsOpen T :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    have hSub : T ⊆ K (n + 1) := fun _ hx => ⟨hx.1.le, hx.2.le⟩
    have hNext : r (n + 1) < r n := hrAnti (Nat.lt_succ_self n)
    intro x hx
    exact interior_maximal hSub hOpen
      ⟨hNext.trans_le hx.1, hx.2.trans_lt (sub_lt_sub_left hNext R)⟩
  have hOpenO (n : ℕ) : IsOpen (O n) :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hKO (n : ℕ) : K n ⊆ O n := by
    have hHalf : r n / 2 < r n := half_lt_self (hrPos n)
    intro x hx
    exact ⟨hHalf.trans_le hx.1, hx.2.trans_lt (sub_lt_sub_left hHalf R)⟩
  have hOPunctured (n : ℕ) : O n ⊆ W \ {(0 : E4)} := by
    intro x hx
    have hHalf : 0 < r n / 2 := half_pos (hrPos n)
    have hX : 0 < ‖x‖ := hHalf.trans hx.1
    refine ⟨?_, ?_⟩
    · exact Metric.mem_ball.mpr (by
        rw [dist_zero_right]
        exact hx.2.trans (sub_lt_self R hHalf))
    · intro hx0
      have hx0' : x = 0 := mem_singleton_iff.mp hx0
      simp only [hx0', norm_zero, lt_irrefl] at hX
  have hCutoffExists (n : ℕ) :
      ∃ (χ : E4 → ℝ) (U : Set E4), IsOpen U ∧ K n ⊆ U ∧ U ⊆ O n ∧
        ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O n ∧
        ∀ x ∈ U, χ x = 1 :=
    the_actual_compact_overlap_has_its_common_supported_cutoff
      (K n) (O n) (hCompact n) (hOpenO n) (hKO n)
  choose χ U hCutoff using hCutoffExists
  have hExhaust : (⋃ n, K n) = W \ {(0 : E4)} := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact hOPunctured n (hKO n hn)
    · intro hx
      have hxBall : ‖x‖ < R := by
        have hb : dist x (0 : E4) < R := Metric.mem_ball.mp hx.1
        simpa only [dist_zero_right] using hb
      have hxPos : 0 < ‖x‖ :=
        norm_pos_iff.mpr (fun hz => hx.2 (mem_singleton_iff.mpr hz))
      have hGap : 0 < R - ‖x‖ := sub_pos.mpr hxBall
      have hNear : ∀ᶠ n in atTop, r n < min ‖x‖ (R - ‖x‖) :=
        hrZero.eventually (gt_mem_nhds (lt_min hxPos hGap))
      obtain ⟨n, hn⟩ := hNear.exists
      have hLo : r n ≤ ‖x‖ := (hn.trans_le (min_le_left _ _)).le
      have hHi : r n < R - ‖x‖ := hn.trans_le (min_le_right _ _)
      exact mem_iUnion.mpr ⟨n, hLo, by linarith⟩
  refine ⟨r, K, U, χ, hrAnti, hrZero, fun n => ⟨hrPos n, hrSmall n, rfl⟩,
    fun n => ⟨hCompact n, hNested n⟩, ?_, hExhaust, ?_⟩
  · intro n
    obtain ⟨hU, hKU, hUO, hχ, hCompactχ, hSupport, hOne⟩ := hCutoff n
    exact ⟨hU, hKU, hUO.trans (hOPunctured n), hχ, hCompactχ, hSupport, hOne⟩
  · intro reg raw hRaw hAEK
    have hNull : (volume : Measure E4) ({0} : Set E4) = 0 := measure_singleton _
    have hAEset : (W \ {(0 : E4)}) =ᵐ[(volume : Measure E4)] W :=
      sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right hNull)
    have hMeasure : (volume : Measure E4).restrict (W \ {(0 : E4)}) = ν :=
      Measure.restrict_congr_set hAEset
    have hAEall : reg =ᵐ[(volume : Measure E4).restrict (⋃ n, K n)] raw :=
      (ae_eq_restrict_iUnion_iff (μ := (volume : Measure E4)) K reg raw).mpr hAEK
    rw [hExhaust, hMeasure] at hAEall
    exact ⟨hAEall, hRaw.congr hAEall.symm,
      fun S => integral_congr_ae (ae_restrict_of_ae (s := S) hAEall)⟩

end KnotHolonomy.ProofExecution20261113.OriginalFilledBallEnergyExtendsAcrossItsActualCenter

