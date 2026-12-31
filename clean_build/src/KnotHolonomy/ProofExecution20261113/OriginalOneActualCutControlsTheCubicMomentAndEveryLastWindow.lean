import KnotHolonomy.ProofExecution20261113.OriginalFixedEndpointLimitsGiveTheSameGeometricPhysicalTail
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 197000
set_option synthInstance.maxHeartbeats 8200000
set_option synthInstance.maxSize 8800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1660000000

open Set Filter MeasureTheory
open scoped Topology ENNReal
open KnotHolonomy.ProofExecution20261113.OriginalFixedEndpointLimitsGiveTheSameGeometricPhysicalTail

namespace KnotHolonomy.ProofExecution20261113.OriginalOneActualCutControlsTheCubicMomentAndEveryLastWindow

universe u

/-- The two-unit shift accounts for the right edge and the unit offset of the weight. -/
private theorem cubic_series {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    Summable (fun i : ℕ => ((i : ℝ) + 2) ^ 3 * q ^ i) := by
  have hnorm : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hq]
    exact hq'
  have h₀ : Summable (fun i : ℕ => (i : ℝ) ^ 0 * q ^ i) :=
    summable_pow_mul_geometric_of_norm_lt_one 0 hnorm
  have h₁ : Summable (fun i : ℕ => (i : ℝ) ^ 1 * q ^ i) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have h₂ : Summable (fun i : ℕ => (i : ℝ) ^ 2 * q ^ i) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
  have h₃ : Summable (fun i : ℕ => (i : ℝ) ^ 3 * q ^ i) :=
    summable_pow_mul_geometric_of_norm_lt_one 3 hnorm
  have hs := ((h₃.add (h₂.mul_left 6)).add (h₁.mul_left 12)).add (h₀.mul_left 8)
  refine hs.congr ?_
  intro i
  ring

/-- One constant bounds both every partial sum and each individual terminal term. -/
private theorem uniform_coefficients {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ,
      (∑ i ∈ Finset.range (N + 1), ((i : ℝ) + 2) ^ 3 * q ^ i) ≤ D ∧
      ((N : ℝ) + 2) ^ 2 * q ^ N ≤ D := by
  let w : ℕ → ℝ := fun i => ((i : ℝ) + 2) ^ 3 * q ^ i
  have hw (i : ℕ) : 0 ≤ w i := by
    unfold w
    positivity
  have hs : Summable w := cubic_series hq hq'
  have partialBound (N : ℕ) :
      (∑ i ∈ Finset.range (N + 1), w i) ≤ ∑' i, w i :=
    hs.sum_le_tsum _ (fun i _ => hw i)
  have hpos : 0 < ∑' i, w i := by
    apply lt_of_lt_of_le _ (partialBound 0)
    norm_num [w]
  refine ⟨_, hpos, ?_⟩
  intro N
  refine ⟨partialBound N, ?_⟩
  have hbase : 1 ≤ (N : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  calc
    _ ≤ w N :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hbase (by decide : 2 ≤ 3)) (pow_nonneg hq.le _)
    _ ≤ ∑ i ∈ Finset.range (N + 1), w i :=
      Finset.single_le_sum (f := w) (fun i _ => hw i) (Finset.mem_range.mpr (Nat.lt_succ_self N))
    _ ≤ ∑' i, w i := partialBound N

/-- Restart the decay at a real height, keeping its fractional part fixed. -/
private theorem shifted_decay {q R₀ : ℝ} {T : ℝ → ℝ}
    (hq : 0 < q) (hstep : ∀ r ≥ R₀, T (r + 1) ≤ q * T r)
    {a : ℝ} (ha : R₀ ≤ a) (i : ℕ) :
    T (a + (i : ℝ)) ≤ q ^ i * T a := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hr : R₀ ≤ a + (i : ℝ) :=
      ha.trans (le_add_of_nonneg_right (Nat.cast_nonneg i))
    rw [Nat.cast_succ, ← add_assoc]
    calc
      _ ≤ q * T (a + (i : ℝ)) := hstep _ hr
      _ ≤ q * (q ^ i * T a) := mul_le_mul_of_nonneg_left ih hq.le
      _ = q ^ (i + 1) * T a := by rw [pow_succ', mul_assoc]

private theorem unit_subset (a : ℝ) {i N : ℕ} (hi : i ≤ N) :
    Ioc (a + (i : ℝ)) (a + (i : ℝ) + 1) ⊆ Ioc a (a + (N : ℝ) + 1) := by
  have hle : (i : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hi
  exact Ioc_subset_Ioc (le_add_of_nonneg_right (Nat.cast_nonneg i))
    (by linarith)

/-- Split with half-open windows, so the equality needs no endpoint correction. -/
private theorem split_windows (a : ℝ) (G : ℝ → ℝ) (N : ℕ)
    (hG : IntegrableOn G (Ioc a (a + (N : ℝ) + 1))) :
    (∫ t in Ioc a (a + (N : ℝ) + 1), G t) =
      ∑ i ∈ Finset.range (N + 1), ∫ t in Ioc (a + (i : ℝ)) (a + (i : ℝ) + 1), G t := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hmid : a + ((N + 1 : ℕ) : ℝ) = a + (N : ℝ) + 1 := by
      rw [Nat.cast_succ, ← add_assoc]
    rw [hmid] at hG
    rw [Finset.sum_range_succ, hmid]
    have hab : a ≤ a + (N : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) N]
    have hbc : a + (N : ℝ) + 1 ≤ a + (N : ℝ) + 1 + 1 := by linarith
    have hl : IntegrableOn G (Ioc a (a + (N : ℝ) + 1)) :=
      hG.mono_set (Ioc_subset_Ioc le_rfl hbc)
    have hr : IntegrableOn G (Ioc (a + (N : ℝ) + 1) (a + (N : ℝ) + 1 + 1)) :=
      hG.mono_set (Ioc_subset_Ioc hab le_rfl)
    rw [← ih hl, ← Ioc_union_Ioc_eq_Ioc hab hbc]
    exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hl hr

private theorem cubic_integrable {a b : ℝ} {F : ℝ → ℝ}
    (hF : IntegrableOn F (Ioc a b)) :
    IntegrableOn (fun t => (1 + t - a) ^ 3 * F t) (Ioc a b) := by
  have hc : Continuous (fun t : ℝ => (1 + t - a) ^ 3) :=
    ((continuous_const.add continuous_id').sub continuous_const).pow 3
  exact hF.continuousOn_mul_of_subset hc.continuousOn
    (show IsCompact (Icc a b) from isCompact_Icc) measurableSet_Ioc Ioc_subset_Icc_self

/-- The bound on the unweighted mass is used only after comparison almost everywhere. -/
private theorem one_window {a e : ℝ} {T F : ℝ → ℝ} {N : ℕ}
    (hF : IntegrableOn F (Ioc a (a + (N : ℝ) + 1)))
    (hpos : ∀ᵐ t ∂volume.restrict (Ioc a (a + (N : ℝ) + 1)), 0 ≤ F t)
    (i : ℕ) (hi : i ≤ N)
    (hmass : (∫ t in Ioc (a + (i : ℝ)) (a + (i : ℝ) + 1), F t) ≤
      T (a + (i : ℝ)) + e) :
    (∫ t in Ioc (a + (i : ℝ)) (a + (i : ℝ) + 1), (1 + t - a) ^ 3 * F t) ≤
      ((i : ℝ) + 2) ^ 3 * (T (a + (i : ℝ)) + e) := by
  let I := Ioc (a + (i : ℝ)) (a + (i : ℝ) + 1)
  have hsub := unit_subset a hi
  have hf : IntegrableOn F I := hF.mono_set hsub
  have hg : IntegrableOn (fun t => (1 + t - a) ^ 3 * F t) I :=
    (cubic_integrable hF).mono_set hsub
  have hp : ∀ᵐ t ∂volume.restrict I, 0 ≤ F t :=
    ae_restrict_of_ae_restrict_of_subset hsub hpos
  have hm : MeasurableSet I := measurableSet_Ioc
  calc
    _ ≤ ∫ t in I, ((i : ℝ) + 2) ^ 3 * F t := by
      refine integral_mono_ae hg (Integrable.const_mul hf _) ?_
      filter_upwards [hp, ae_restrict_mem hm] with t ht htI
      have hlo : a + (i : ℝ) < t := htI.1
      have hhi : t ≤ a + (i : ℝ) + 1 := htI.2
      have h₀ : 0 ≤ 1 + t - a := by linarith [Nat.cast_nonneg (α := ℝ) i]
      have h₁ : 1 + t - a ≤ (i : ℝ) + 2 := by linarith
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀ h₁ 3) ht
    _ = ((i : ℝ) + 2) ^ 3 * ∫ t in I, F t := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (by positivity)

/-- A common additive error incurs at most a fourth power of the window length. -/
private theorem error_sum (N : ℕ) {e : ℝ} (he : 0 ≤ e) :
    (∑ i ∈ Finset.range (N + 1), ((i : ℝ) + 2) ^ 3 * e) ≤
      ((N : ℝ) + 2) ^ 4 * e := by
  have hsum :
      (∑ i ∈ Finset.range (N + 1), ((i : ℝ) + 2) ^ 3) ≤
        ((N : ℝ) + 2) ^ 4 := by
    calc
      _ ≤ ∑ _i ∈ Finset.range (N + 1), ((N : ℝ) + 2) ^ 3 := by
        apply Finset.sum_le_sum
        intro i hi
        have hin : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        have hcast : (i : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hin
        exact pow_le_pow_left₀ (by positivity) (by linarith) 3
      _ = ((N : ℝ) + 1) * ((N : ℝ) + 2) ^ 3 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ]
      _ ≤ ((N : ℝ) + 2) * ((N : ℝ) + 2) ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hsum he

private theorem total_moment {a q e D : ℝ} {T F : ℝ → ℝ} {N : ℕ}
    (hT : 0 ≤ T a) (he : 0 ≤ e)
    (hdecay : ∀ i : ℕ, T (a + (i : ℝ)) ≤ q ^ i * T a)
    (hD : (∑ i ∈ Finset.range (N + 1), ((i : ℝ) + 2) ^ 3 * q ^ i) ≤ D)
    (hF : IntegrableOn F (Ioc a (a + (N : ℝ) + 1)))
    (hpos : ∀ᵐ t ∂volume.restrict (Ioc a (a + (N : ℝ) + 1)), 0 ≤ F t)
    (hmass : ∀ i : ℕ, i ≤ N →
      (∫ t in Ioc (a + (i : ℝ)) (a + (i : ℝ) + 1), F t) ≤ T (a + (i : ℝ)) + e) :
    (∫ t in Ioc a (a + (N : ℝ) + 1), (1 + t - a) ^ 3 * F t) ≤
      D * T a + ((N : ℝ) + 2) ^ 4 * e := by
  have hmain :
      (∑ i ∈ Finset.range (N + 1), ((i : ℝ) + 2) ^ 3 * q ^ i * T a) ≤
        D * T a := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hD hT
  rw [split_windows a _ N (cubic_integrable hF)]
  calc
    _ ≤ ∑ i ∈ Finset.range (N + 1),
          (((i : ℝ) + 2) ^ 3 * q ^ i * T a + ((i : ℝ) + 2) ^ 3 * e) := by
      apply Finset.sum_le_sum
      intro i hi
      have hin := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      calc
        _ ≤ ((i : ℝ) + 2) ^ 3 * (T (a + (i : ℝ)) + e) :=
          one_window (T := T) hF hpos i hin (hmass i hin)
        _ ≤ ((i : ℝ) + 2) ^ 3 * (q ^ i * T a + e) :=
          mul_le_mul_of_nonneg_left (add_le_add (hdecay i) le_rfl) (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add hmain (error_sum N he)

/-- The terminal estimate uses the same series constant, without summing its error. -/
private theorem terminal_window {a q e D : ℝ} {T : ℝ → ℝ} {N : ℕ}
    (hT : 0 ≤ T a)
    (hdecay : T (a + (N : ℝ)) ≤ q ^ N * T a)
    (hD : ((N : ℝ) + 2) ^ 2 * q ^ N ≤ D) :
    ((N : ℝ) + 2) ^ 2 * (T (a + (N : ℝ)) + e) ≤
      D * T a + ((N : ℝ) + 2) ^ 2 * e := by
  rw [mul_add]
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ ((N : ℝ) + 2) ^ 2 * (q ^ N * T a) :=
      mul_le_mul_of_nonneg_left hdecay (by positivity)
    _ = ((N : ℝ) + 2) ^ 2 * q ^ N * T a := (mul_assoc _ _ _).symm
    _ ≤ D * T a := mul_le_mul_of_nonneg_right hD hT

/-- The cut threshold and the moment constant are fixed before choosing the
spaces, the measures, the sequence of tails, or the starting height. -/
theorem one_actual_cut_controls_the_cubic_moment_and_every_last_window :
  ∀ (ν : ℕ), 0 < ν → ∀ (phase : ℝ) (C ε : Bool → ℝ),
    (∀ e, 0 ≤ C e) → (∀ e, 0 < ε e) →
    let K := 1 + 8 / 3 * (C true + C false)
    let q := K / (1 + K)
    0 < q ∧ q < 1 ∧ ∃ θ : ℝ, 0 < θ ∧ ∃ D : ℝ, 0 < D ∧
    ∀ {Y : Bool → Type u} [∀ e, MeasurableSpace (Y e)]
      (μ : ∀ e, Measure (Y e)) [∀ e, SFinite (μ e)]
      {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (T : ℕ → ℝ → ℝ) (R₀ : ℝ), 2 ≤ R₀ →
      (∀ j, ∀ r ≥ R₀, ∃ Tₙ Qₙ : ℕ → ℝ → ℝ, ∃ P : ℕ → ℝ,
        Tendsto P atTop (𝓝 0) ∧
        Tendsto (fun n => Tₙ n r) atTop (𝓝 (T j r)) ∧
        Tendsto (fun n => Tₙ n (r + 1)) atTop (𝓝 (T j (r + 1))) ∧
        ∀ᶠ n in atTop, ∃ (f : ∀ e, ℝ × Y e → ℝ) (R : ∀ e, ℝ → Lp E 2 (μ e) → Prop),
          (∀ e, Integrable (f e) (((volume : Measure ℝ).restrict (Ioi 1)).prod (μ e))) ∧
          (∀ e, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 1)), 1 < t →
            ∃ U : Lp E 2 (μ e), R e t U ∧ ∀ᵐ y ∂μ e, ‖U y‖ ^ 2 ≤ f e (t,y)) ∧
          let D := fun e (s : ℝ) => ∫ y, f e (s,y) ∂μ e
          AntitoneOn (Tₙ n) (Ici r) ∧
          (∀ s ≥ r, 0 ≤ Tₙ n s ∧ Qₙ n s ≤ Tₙ n s ∧ Tₙ n s ≤ Qₙ n s + P n) ∧
          0 ≤ P n ∧ P n < θ ∧ Tₙ n r < θ ∧
          (∫ s in Ioc r (r + 1), D false s + D true s) = Tₙ n r - Tₙ n (r + 1) ∧
          (∀ t ∈ Ioc r (r + 1), ∀ U : ∀ e, Lp E 2 (μ e),
            (∀ e, R e t (U e)) → (∀ e, ‖U e‖ < ε e) →
            ∃ J : Bool → ℝ, (∀ e, |J e| ≤ 8 / 3 * C e * ‖U e‖ ^ 2) ∧
              ∃ σ z : ℤ, |σ| ≤ 1 ∧ Qₙ n t - J true + J false =
                2 * Real.pi ^ 2 * ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ)))) →
      ∀ j, (∀ r ≥ R₀, T j (r + 1) ≤ q * T j r) ∧
        ∀ a ≥ R₀, 0 ≤ T j a → ∀ (N : ℕ) (e : ℝ), 0 ≤ e → ∀ F : ℝ → ℝ,
          IntegrableOn F (Ioc a (a + (N : ℝ) + 1)) →
          (∀ᵐ t ∂volume.restrict (Ioc a (a + (N : ℝ) + 1)), 0 ≤ F t) →
          (∀ i : ℕ, i ≤ N →
            (∫ t in Ioc (a + (i : ℝ)) (a + (i : ℝ) + 1), F t) ≤ T j (a + (i : ℝ)) + e) →
          (∫ t in Ioc a (a + (N : ℝ) + 1), (1 + t - a) ^ 3 * F t) ≤
            D * T j a + ((N : ℝ) + 2) ^ 4 * e ∧
          ((N : ℝ) + 2) ^ 2 * (T j (a + (N : ℝ)) + e) ≤
            D * T j a + ((N : ℝ) + 2) ^ 2 * e := by
  intro ν hν phase C ε hC hε K q
  obtain ⟨hq, hq', θ, hθ, htails⟩ :=
    fixed_endpoint_limits_give_the_same_geometric_physical_tail.{u} ν hν phase C ε hC hε
  obtain ⟨D, hD, hcoeff⟩ := uniform_coefficients (q := q) hq hq'
  refine ⟨hq, hq', θ, hθ, D, hD, ?_⟩
  intro Y _ μ _ E _ _ _ T R₀ hR₀ hcores j
  have hstep : ∀ r ≥ R₀, T j (r + 1) ≤ q * T j r :=
    (htails (E := E) μ T R₀ hR₀ hcores j).1
  refine ⟨hstep, ?_⟩
  intro a ha hT N e he F hF hpos hmass
  have hdecay := shifted_decay (q := q) hq hstep ha
  obtain ⟨hsum, hend⟩ := hcoeff N
  exact ⟨total_moment hT he hdecay hsum hF hpos hmass,
    terminal_window (T := T j) hT (hdecay N) hend⟩

private theorem checkedExpected :
  ∀ (ν : ℕ), 0 < ν → ∀ (phase : ℝ) (C ε : Bool → ℝ),
    (∀ e, 0 ≤ C e) → (∀ e, 0 < ε e) →
    let K := 1 + 8 / 3 * (C true + C false)
    let q := K / (1 + K)
    0 < q ∧ q < 1 ∧ ∃ θ : ℝ, 0 < θ ∧ ∃ D : ℝ, 0 < D ∧
    ∀ {Y : Bool → Type u} [∀ e, MeasurableSpace (Y e)]
      (μ : ∀ e, Measure (Y e)) [∀ e, SFinite (μ e)]
      {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (T : ℕ → ℝ → ℝ) (R₀ : ℝ), 2 ≤ R₀ →
      (∀ j, ∀ r ≥ R₀, ∃ Tₙ Qₙ : ℕ → ℝ → ℝ, ∃ P : ℕ → ℝ,
        Tendsto P atTop (𝓝 0) ∧
        Tendsto (fun n => Tₙ n r) atTop (𝓝 (T j r)) ∧
        Tendsto (fun n => Tₙ n (r + 1)) atTop (𝓝 (T j (r + 1))) ∧
        ∀ᶠ n in atTop, ∃ (f : ∀ e, ℝ × Y e → ℝ) (R : ∀ e, ℝ → Lp E 2 (μ e) → Prop),
          (∀ e, Integrable (f e) (((volume : Measure ℝ).restrict (Ioi 1)).prod (μ e))) ∧
          (∀ e, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 1)), 1 < t →
            ∃ U : Lp E 2 (μ e), R e t U ∧ ∀ᵐ y ∂μ e, ‖U y‖ ^ 2 ≤ f e (t,y)) ∧
          let D := fun e (s : ℝ) => ∫ y, f e (s,y) ∂μ e
          AntitoneOn (Tₙ n) (Ici r) ∧
          (∀ s ≥ r, 0 ≤ Tₙ n s ∧ Qₙ n s ≤ Tₙ n s ∧ Tₙ n s ≤ Qₙ n s + P n) ∧
          0 ≤ P n ∧ P n < θ ∧ Tₙ n r < θ ∧
          (∫ s in Ioc r (r + 1), D false s + D true s) = Tₙ n r - Tₙ n (r + 1) ∧
          (∀ t ∈ Ioc r (r + 1), ∀ U : ∀ e, Lp E 2 (μ e),
            (∀ e, R e t (U e)) → (∀ e, ‖U e‖ < ε e) →
            ∃ J : Bool → ℝ, (∀ e, |J e| ≤ 8 / 3 * C e * ‖U e‖ ^ 2) ∧
              ∃ σ z : ℤ, |σ| ≤ 1 ∧ Qₙ n t - J true + J false =
                2 * Real.pi ^ 2 * ((σ : ℝ) * phase + 2 * (z : ℝ) / (ν : ℝ)))) →
      ∀ j, (∀ r ≥ R₀, T j (r + 1) ≤ q * T j r) ∧
        ∀ a ≥ R₀, 0 ≤ T j a → ∀ (N : ℕ) (e : ℝ), 0 ≤ e → ∀ F : ℝ → ℝ,
          IntegrableOn F (Ioc a (a + (N : ℝ) + 1)) →
          (∀ᵐ t ∂volume.restrict (Ioc a (a + (N : ℝ) + 1)), 0 ≤ F t) →
          (∀ i : ℕ, i ≤ N →
            (∫ t in Ioc (a + (i : ℝ)) (a + (i : ℝ) + 1), F t) ≤ T j (a + (i : ℝ)) + e) →
          (∫ t in Ioc a (a + (N : ℝ) + 1), (1 + t - a) ^ 3 * F t) ≤
            D * T j a + ((N : ℝ) + 2) ^ 4 * e ∧
          ((N : ℝ) + 2) ^ 2 * (T j (a + (N : ℝ)) + e) ≤
            D * T j a + ((N : ℝ) + 2) ^ 2 * e := one_actual_cut_controls_the_cubic_moment_and_every_last_window.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneActualCutControlsTheCubicMomentAndEveryLastWindow
