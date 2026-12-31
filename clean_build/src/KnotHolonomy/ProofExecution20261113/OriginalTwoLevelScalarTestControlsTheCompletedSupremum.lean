import KnotHolonomy.ProofExecution20261113.OriginalASDActualGaugeGroupFromItsPositiveEndJets

noncomputable section
open Filter MeasureTheory
open scoped Topology NNReal ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 17000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoLevelScalarTestControlsTheCompletedSupremum

universe u

private theorem chooseScale (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ C * (1 + 2 * D) * r ≤ 1 / 4 := by
  let b := 1 + 4 * (C * (1 + 2 * D))
  have hb : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  have hb' : 0 < b := zero_lt_one.trans_le hb
  refine ⟨1 / b, by positivity, (div_le_iff₀ hb').2 (by simpa using hb), ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ hb']
  dsimp only [b]
  linarith

-- Taking positive real powers is valid at zero as well.
private theorem eighthPowers {u : ℝ} (hu : 0 ≤ u) :
    (u ^ 8) ^ (1 / 2 : ℝ) = u ^ 4 ∧
    (u ^ 8) ^ (3 / 8 : ℝ) = u ^ 3 ∧
    (u ^ 8) ^ (1 / 4 : ℝ) = u ^ 2 := by
  rw [← Real.rpow_natCast_mul hu 8, ← Real.rpow_natCast_mul hu 8,
    ← Real.rpow_natCast_mul hu 8]
  rw [show (↑(8 : ℕ) : ℝ) * (1 / 2) = (↑(4 : ℕ) : ℝ) by norm_num,
      show (↑(8 : ℕ) : ℝ) * (3 / 8) = (↑(3 : ℕ) : ℝ) by norm_num,
      show (↑(8 : ℕ) : ℝ) * (1 / 4) = (↑(2 : ℕ) : ℝ) by norm_num]
  exact ⟨Real.rpow_natCast u 4, Real.rpow_natCast u 3, Real.rpow_natCast u 2⟩

private theorem levelStep {C D r q x y : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hr : 0 < r) (hr1 : r ≤ 1)
    (hsmall : C * (1 + 2 * D) * r ≤ 1 / 4)
    (hq : 0 < q) (hq1 : q ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hbound : x ≤ (r * q) ^ 8)
    (hstep : y ^ (1 / 4 : ℝ) ≤ C * (x ^ (1 / 2 : ℝ) +
      D / (q / 2) * x ^ (3 / 8 : ℝ))) :
    y ≤ (r * (q / 2)) ^ 8 := by
  let w := r * q
  have hw : 0 < w := mul_pos hr hq
  have hwr : w ≤ r := mul_le_of_le_one_right hr.le hq1
  have hsq : w ^ 2 ≤ r := by
    rw [sq]
    exact (mul_le_of_le_one_right hw.le (hwr.trans hr1)).trans hwr
  obtain ⟨hhalf, hthree, _⟩ := eighthPowers hw.le
  have h₁ : x ^ (1 / 2 : ℝ) ≤ r * w ^ 2 := by
    calc
      _ ≤ (w ^ 8) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hx hbound (by norm_num)
      _ = w ^ 2 * w ^ 2 := by rw [hhalf]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have h₂ : D / (q / 2) * x ^ (3 / 8 : ℝ) ≤ 2 * D * r * w ^ 2 := by
    calc
      _ ≤ D / (q / 2) * (w ^ 8) ^ (3 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hbound (by norm_num))
          (by positivity)
      _ = _ := by
        rw [hthree]
        dsimp only [w]
        field_simp
  have hn : 0 ≤ (r * (q / 2)) ^ 8 := by positivity
  apply (Real.rpow_le_rpow_iff hy hn (by norm_num : (0 : ℝ) < 1 / 4)).mp
  rw [(eighthPowers (by positivity : 0 ≤ r * (q / 2))).2.2]
  calc
    _ ≤ C * (r * w ^ 2 + 2 * D * r * w ^ 2) :=
      hstep.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC)
    _ = C * (1 + 2 * D) * r * w ^ 2 := by ring
    _ ≤ 1 / 4 * w ^ 2 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)
    _ = _ := by dsimp only [w]; ring

private theorem extinction {C D r : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hr : 0 < r) (hr1 : r ≤ 1)
    (hsmall : C * (1 + 2 * D) * r ≤ 1 / 4)
    (m : ℝ → ℝ) (hm : ∀ s, 0 ≤ m s)
    (hmono : ∀ s t, 0 < s → s ≤ t → m t ≤ m s)
    (hinit : ∀ s, 0 < s → m s ≤ (s⁻¹) ^ 2)
    (hstep : ∀ s t : ℝ, 0 < s → s < t →
      m t ^ (1 / 4 : ℝ) ≤ C * (m s ^ (1 / 2 : ℝ) +
        D / (t - s) * m s ^ (3 / 8 : ℝ))) :
    m ((r ^ 4)⁻¹ + 1) = 0 := by
  let R := (r ^ 4)⁻¹
  let q := fun n : ℕ => (1 / 2 : ℝ) ^ n
  let s := fun n : ℕ => R + 1 - q n
  have hR : 0 < R := by unfold R; positivity
  have hq (n : ℕ) : 0 < q n := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n
  have hq1 (n : ℕ) : q n ≤ 1 :=
    pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hs (n : ℕ) : 0 < s n := by
    dsimp only [s]
    linarith [hq1 n]
  have hnext (n : ℕ) : q (n + 1) = q n / 2 := by
    dsimp only [q]
    rw [pow_succ]
    ring
  have hgap (n : ℕ) : s (n + 1) - s n = q n / 2 := by
    dsimp only [s]
    rw [hnext]
    ring
  have hb (n : ℕ) : m (s n) ≤ (r * q n) ^ 8 := by
    induction n with
    | zero =>
      have hzero : q 0 = 1 := pow_zero (1 / 2 : ℝ)
      have hs0 : s 0 = R := by simp [s, hzero]
      rw [hs0, hzero, mul_one]
      apply (hinit R hR).trans
      dsimp only [R]
      exact le_of_eq (by rw [inv_inv]; ring)
    | succ n ih =>
      have hlt : s n < s (n + 1) := by
        apply sub_pos.mp
        rw [hgap]
        exact half_pos (hq n)
      have h := hstep (s n) (s (n + 1)) (hs n) hlt
      rw [hgap] at h
      rw [hnext]
      exact levelStep hC hD hr hr1 hsmall (hq n) (hq1 n) (hm _) (hm _) ih h
  have hlim : Tendsto q atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hlim' : Tendsto (fun n => (r * q n) ^ 8) atTop (𝓝 0) := by
    simpa using (hlim.const_mul r).pow 8
  refine le_antisymm ?_ (hm _)
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds hlim'
  exact fun n =>
    (hmono (s n) (R + 1) (hs n) (sub_le_self _ (hq n).le)).trans (hb n)

private theorem levelMeasure {X : Type u} [MeasurableSpace X] (μ : Measure X)
    (a : X → ℝ) (h : eLpNorm a 2 μ ≤ 1) (s : ℝ) (hs : 0 < s) :
    μ {x | s ≤ ‖a x‖} < ∞ ∧ (μ {x | s ≤ ‖a x‖}).toReal ≤ (s⁻¹) ^ 2 := by
  have hsub : {x | s ≤ ‖a x‖} ⊆ {x | ENNReal.ofReal s ≤ ‖a x‖ₑ} := by
    intro x hx
    change ENNReal.ofReal s ≤ ‖a x‖ₑ
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hx
  have hmark := meas_ge_le_mul_pow_eLpNorm_enorm μ (p := 2) (f := a)
    (by norm_num) (by norm_num) (ENNReal.ofReal_pos.mpr hs).ne' (by simp)
  rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, ENNReal.rpow_two] at hmark
  have hle : μ {x | s ≤ ‖a x‖} ≤ ENNReal.ofReal ((s⁻¹) ^ 2) := by
    rw [ENNReal.ofReal_pow (inv_nonneg.mpr hs.le), ENNReal.ofReal_inv_of_pos hs]
    exact ((measure_mono hsub).trans hmark).trans
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) h))
  refine ⟨hle.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (sq_nonneg _)] at ht

private theorem scalarBound {X : Type u} [MeasurableSpace X] (μ : Measure X)
    {C D r : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hr : 0 < r) (hr1 : r ≤ 1)
    (hsmall : C * (1 + 2 * D) * r ≤ 1 / 4)
    (a : X → ℝ) (ha : MemLp a 2 μ) (h : eLpNorm a 2 μ ≤ 1)
    (hstep : ∀ s t : ℝ, 0 < s → s < t →
      (μ {x | t ≤ ‖a x‖}).toReal ^ (1 / 4 : ℝ) ≤
        C * ((μ {x | s ≤ ‖a x‖}).toReal ^ (1 / 2 : ℝ) +
          D / (t - s) * (μ {x | s ≤ ‖a x‖}).toReal ^ (3 / 8 : ℝ))) :
    (∀ᵐ x ∂μ, ‖a x‖ ≤ (r ^ 4)⁻¹ + 1) ∧
      eLpNorm a ∞ μ ≤ ENNReal.ofReal ((r ^ 4)⁻¹ + 1) := by
  let E := fun s : ℝ => {x | s ≤ ‖a x‖}
  let m := fun s => (μ (E s)).toReal
  let L := (r ^ 4)⁻¹ + 1
  have hL : 0 < L := by unfold L; positivity
  have hmono (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) : m t ≤ m s := by
    have hsub : E t ⊆ E s := fun _ hx => hst.trans hx
    exact ENNReal.toReal_mono (levelMeasure μ a h s hs).1.ne (measure_mono hsub)
  have hz : m L = 0 :=
    extinction hC hD hr hr1 hsmall m (fun _ => ENNReal.toReal_nonneg)
      hmono (fun s hs => (levelMeasure μ a h s hs).2) hstep
  have hnull : μ (E L) = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (levelMeasure μ a h L hL).1.ne
  have hae : ∀ᵐ x ∂μ, ‖a x‖ ≤ L := by
    rw [ae_iff]
    apply measure_mono_null _ hnull
    intro x hx
    change ¬ ‖a x‖ ≤ L at hx
    exact (lt_of_not_ge hx).le
  refine ⟨hae, ?_⟩
  rw [eLpNorm_exponent_top ha.aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound hae

private theorem completedBound {X : Type u} [MeasurableSpace X] (μ : Measure X)
    (L : ℝ) (a : ℕ → X → ℝ) (ha : ∀ n, ∀ᵐ x ∂μ, ‖a n x‖ ≤ L)
    (N : ℕ → ℝ) (N₀ : ℝ) (hN : Tendsto N atTop (𝓝 N₀)) (hpos : ∀ n, 0 ≤ N n)
    (A : X → ℝ) (hA : ∀ᵐ x ∂μ, Tendsto (fun n => N n * a n x) atTop (𝓝 (A x))) :
    ∀ᵐ x ∂μ, ‖A x‖ ≤ L * N₀ := by
  have hall : ∀ᵐ x ∂μ, ∀ n, ‖a n x‖ ≤ L := ae_all_iff.mpr ha
  filter_upwards [hall, hA] with x hx hlim
  apply le_of_tendsto_of_tendsto' hlim.norm (hN.const_mul L)
  intro n
  change ‖N n * a n x‖ ≤ L * N n
  rw [norm_mul, Real.norm_of_nonneg (hpos n), mul_comm]
  exact mul_le_mul_of_nonneg_right (hx n) (hpos n)

theorem two_level_scalar_test_controls_the_completed_supremum :
    ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) (C D : ℝ≥0),
      let P := fun a : X → ℝ =>
        AEMeasurable a μ ∧ MemLp a 2 μ ∧ eLpNorm a 2 μ ≤ 1 ∧
          (∀ s t : ℝ, 0 < s → s < t →
            (μ {x | t ≤ ‖a x‖}).toReal ^ (1 / 4 : ℝ) ≤
              (C : ℝ) * ((μ {x | s ≤ ‖a x‖}).toReal ^ (1 / 2 : ℝ) +
                (D : ℝ) / (t - s) * (μ {x | s ≤ ‖a x‖}).toReal ^ (3 / 8 : ℝ)))
      ∃ L : ℝ, 0 < L ∧
        (∀ a : X → ℝ, P a →
          (∀ᵐ x ∂μ, ‖a x‖ ≤ L) ∧ eLpNorm a ∞ μ ≤ ENNReal.ofReal L) ∧
        (∀ a : ℕ → X → ℝ, (∀ n, P (a n)) →
          ∀ (N : ℕ → ℝ) (N₀ : ℝ), Tendsto N atTop (𝓝 N₀) → (∀ n, 0 ≤ N n) →
          ∀ A : X → ℝ, (∀ᵐ x ∂μ, Tendsto (fun n => N n * a n x) atTop (𝓝 (A x))) →
            ∀ᵐ x ∂μ, ‖A x‖ ≤ L * N₀) := by
  intro X _ μ C D P
  obtain ⟨r, hr, hr1, hsmall⟩ := chooseScale C D C.property D.property
  let L := (r ^ 4)⁻¹ + 1
  have hL : 0 < L := by unfold L; positivity
  have hbound (a : X → ℝ) (ha : P a) :
      (∀ᵐ x ∂μ, ‖a x‖ ≤ L) ∧ eLpNorm a ∞ μ ≤ ENNReal.ofReal L := by
    obtain ⟨_, hmem, hn, hstep⟩ := ha
    exact scalarBound μ C.property D.property hr hr1 hsmall a hmem hn hstep
  refine ⟨L, hL, hbound, ?_⟩
  intro a ha N N₀ hN hpos A hA
  exact completedBound μ L a (fun n => (hbound (a n) (ha n)).1) N N₀ hN hpos A hA

private theorem checkedExpected :
  ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) (C D : ℝ≥0),
      let P := fun a : X → ℝ =>
        AEMeasurable a μ ∧ MemLp a 2 μ ∧ eLpNorm a 2 μ ≤ 1 ∧
          (∀ s t : ℝ, 0 < s → s < t →
            (μ {x | t ≤ ‖a x‖}).toReal ^ (1 / 4 : ℝ) ≤
              (C : ℝ) * ((μ {x | s ≤ ‖a x‖}).toReal ^ (1 / 2 : ℝ) +
                (D : ℝ) / (t - s) * (μ {x | s ≤ ‖a x‖}).toReal ^ (3 / 8 : ℝ)))
      ∃ L : ℝ, 0 < L ∧
        (∀ a : X → ℝ, P a →
          (∀ᵐ x ∂μ, ‖a x‖ ≤ L) ∧ eLpNorm a ∞ μ ≤ ENNReal.ofReal L) ∧
        (∀ a : ℕ → X → ℝ, (∀ n, P (a n)) →
          ∀ (N : ℕ → ℝ) (N₀ : ℝ), Tendsto N atTop (𝓝 N₀) → (∀ n, 0 ≤ N n) →
          ∀ A : X → ℝ, (∀ᵐ x ∂μ, Tendsto (fun n => N n * a n x) atTop (𝓝 (A x))) →
            ∀ᵐ x ∂μ, ‖A x‖ ≤ L * N₀) := two_level_scalar_test_controls_the_completed_supremum.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTwoLevelScalarTestControlsTheCompletedSupremum
