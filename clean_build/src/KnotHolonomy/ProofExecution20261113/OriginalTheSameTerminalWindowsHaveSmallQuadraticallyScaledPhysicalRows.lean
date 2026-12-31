import KnotHolonomy.ProofExecution20261113.OriginalInteriorAndTerminalReadsUseTheSameLocalCorrection

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000000

open Filter MeasureTheory Set
open scoped _root_.Topology InnerProductSpace Classical ENNReal ContDiff
open KnotHolonomy.ProofExecution20261113
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "ℍᵣ" => Quaternion ℝ
open OriginalInteriorAndTerminalReadsUseTheSameLocalCorrection

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameTerminalWindowsHaveSmallQuadraticallyScaledPhysicalRows

universe u


/- First pass from the integer strip of admissible centers to real times.
Treat the two truncated subtractions before casting. This also keeps the
implication valid when the interval of candidate centers is empty. -/
private theorem center_bounds
    (n L N j : ℕ)
    (hN : n + L + 12 + L ^ 6 ≤ N)
    (hlo : N - L - 3 ≤ j)
    (hhi : j < N - 3) :
    (n : ℝ) + 9 + (L : ℝ) ^ 6 ≤ (j : ℝ) ∧
      (j : ℝ) + 4 ≤ (N : ℝ) := by
  have hl : n + 9 + L ^ 6 ≤ j := by omega
  have hu : j + 4 ≤ N := by omega
  constructor
  · exact_mod_cast hl
  · exact_mod_cast hu

private theorem window_geometry
    {a b : ℝ} (n L N j : ℕ)
    (ha : a ≤ (n : ℝ))
    (hN : n + L + 12 + L ^ 6 ≤ N)
    (hb : (N : ℝ) - 1 < b)
    (hlo : N - L - 3 ≤ j)
    (hhi : j < N - 3) :
    Icc ((j : ℝ) - 2) ((j : ℝ) + 2) ⊆ Icc a b ∧
    ∀ t : ℝ, |t - (j : ℝ)| ≤ 2 → (L : ℝ) ^ 6 ≤ 1 + t - a := by
  obtain ⟨hl, hu⟩ := center_bounds n L N j hN hlo hhi
  have hpow : 0 ≤ (L : ℝ) ^ 6 := by positivity
  constructor
  · intro t ht
    obtain ⟨htl, htu⟩ := ht
    constructor
    · linarith only [htl, ha, hl, hpow]
    · linarith only [htu, hu, hb]
  · intro t ht
    have htl := (abs_le.mp ht).1
    linarith only [ha, hl, htl]

section Energy

variable {X : Type u} [MeasurableSpace X] {ν : Measure (ℝ × X)}
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem square_integrable (r : Lp F 2 ν) :
    Integrable (fun p => ‖r p‖ ^ 2) ν := by
  apply (L2.integrable_inner (𝕜 := ℝ) r r).congr
  exact Eventually.of_forall fun p => real_inner_self_eq_norm_sq (r p)

/- No finiteness assumption on the second factor. The bound for the time
multiplier is needed only on the support of the first factor. -/
private theorem weight_integrable
    {a b : ℝ} (ht : ∀ᵐ p ∂ν, p.1 ∈ Icc a b)
    (r : Lp F 2 ν) :
    Integrable (fun p => (1 + p.1 - a) * ‖r p‖ ^ 2) ν := by
  have hc : Continuous (fun t : ℝ => 1 + t - a) :=
    (continuous_const.add continuous_id).sub continuous_const
  obtain ⟨D, hD⟩ := (isCompact_Icc : IsCompact (Icc a b)).exists_bound_of_continuousOn
    hc.continuousOn
  have hb : ∀ᵐ p ∂ν, ‖1 + p.1 - a‖ ≤ D :=
    ht.mono fun p hp => hD p.1 hp
  exact (square_integrable r).bdd_mul
    (hc.measurable.comp measurable_fst).aestronglyMeasurable hb

omit [InnerProductSpace ℝ F] in
private theorem weight_nonnegative
    {a b : ℝ} (ht : ∀ᵐ p ∂ν, p.1 ∈ Icc a b)
    (r : Lp F 2 ν) :
    0 ≤ᵐ[ν] fun p => (1 + p.1 - a) * ‖r p‖ ^ 2 := by
  filter_upwards [ht] with p hp
  have hw : 0 ≤ 1 + p.1 - a := by linarith only [hp.1]
  exact mul_nonneg hw (sq_nonneg _)

/- Keep the local mass on the original measure. On the restricted
measure the lower bound is pointwise, and on the complement only
nonnegativity of the weighted energy is used. -/
private theorem compare_local_mass
    {a : ℝ} (r : Lp F 2 ν) (D : Set (ℝ × X)) (hD : MeasurableSet D)
    (d₀ : ℝ) (hl : ∀ p ∈ D, d₀ ≤ 1 + p.1 - a)
    (hi : Integrable (fun p => (1 + p.1 - a) * ‖r p‖ ^ 2) ν)
    (hp : 0 ≤ᵐ[ν] fun p => (1 + p.1 - a) * ‖r p‖ ^ 2) :
    d₀ * (∫ p in D, ‖r p‖ ^ 2 ∂ν) ≤
      ∫ p, (1 + p.1 - a) * ‖r p‖ ^ 2 ∂ν := by
  have hi₀ : Integrable (fun p => d₀ * ‖r p‖ ^ 2) (ν.restrict D) :=
    ((square_integrable r).const_mul d₀).integrableOn
  have hi₁ : Integrable (fun p => (1 + p.1 - a) * ‖r p‖ ^ 2) (ν.restrict D) :=
    hi.integrableOn
  calc
    d₀ * (∫ p in D, ‖r p‖ ^ 2 ∂ν) =
        ∫ p in D, d₀ * ‖r p‖ ^ 2 ∂ν := (integral_const_mul _ _).symm
    _ ≤ ∫ p in D, (1 + p.1 - a) * ‖r p‖ ^ 2 ∂ν := by
      apply integral_mono_ae hi₀ hi₁
      filter_upwards [ae_restrict_mem hD] with p hpD
      exact mul_le_mul_of_nonneg_right (hl p hpD) (sq_nonneg _)
    _ ≤ ∫ p, (1 + p.1 - a) * ‖r p‖ ^ 2 ∂ν :=
      setIntegral_le_integral hi hp

private theorem window_mass_bound
    {a b E : ℝ} (ht : ∀ᵐ p ∂ν, p.1 ∈ Icc a b)
    (r : Lp F 2 ν)
    (hw : (∫ p, (1 + p.1 - a) * ‖r p‖ ^ 2 ∂ν) ≤ 25 * E)
    (L j : ℕ)
    (hl : ∀ t : ℝ, |t - (j : ℝ)| ≤ 2 → (L : ℝ) ^ 6 ≤ 1 + t - a) :
    (L : ℝ) ^ 6 *
        (∫ p in {p : ℝ × X | |p.1 - (j : ℝ)| ≤ 2}, ‖r p‖ ^ 2 ∂ν) ≤
      25 * E := by
  have hc : Continuous (fun t : ℝ => |t - (j : ℝ)|) :=
    (continuous_id.sub continuous_const).abs
  have hD : MeasurableSet {p : ℝ × X | |p.1 - (j : ℝ)| ≤ 2} :=
    measurableSet_le (hc.measurable.comp measurable_fst) measurable_const
  refine le_trans ?_ hw
  exact compare_local_mass r _ hD ((L : ℝ) ^ 6)
    (fun p hp => hl p.1 hp) (weight_integrable ht r) (weight_nonnegative ht r)

/- The geometric and measure statements are independent of the chart.
In particular Δ is computed before composing any representative with π. -/
private theorem physical_window
    (μ : Measure X) [SigmaFinite μ] (a b : ℝ)
    (r : Lp F 2 ((volume.restrict (Icc a b)).prod μ)) (E : ℝ) :
    let ρ := (volume.restrict (Icc a b)).prod μ
    (∫ p, (1 + p.1 - a) * ‖r p‖ ^ 2 ∂ρ) ≤ 25 * E →
    ∀ (n L N j : ℕ),
    a ≤ (n : ℝ) → n + L + 12 + L ^ 6 ≤ N → (N : ℝ) - 1 < b →
    N - L - 3 ≤ j → j < N - 3 →
    let Δ := ∫ p in {p : ℝ × X | |p.1 - (j : ℝ)| ≤ 2}, ‖r p‖ ^ 2 ∂ρ
    Icc ((j : ℝ) - 2) ((j : ℝ) + 2) ⊆ Icc a b ∧
    (∀ t : ℝ, |t - (j : ℝ)| ≤ 2 → (L : ℝ) ^ 6 ≤ 1 + t - a) ∧
    0 ≤ Δ ∧ (L : ℝ) ^ 6 * Δ ≤ 25 * E := by
  intro ρ hw n L N j ha hN hb hlo hhi Δ
  have ht : ∀ᵐ p ∂ρ, p.1 ∈ Icc a b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  obtain ⟨hsub, hl⟩ := window_geometry n L N j ha hN hb hlo hhi
  have hΔ : 0 ≤ Δ :=
    integral_nonneg fun p => sq_nonneg ‖r p‖
  exact ⟨hsub, hl, hΔ, window_mass_bound ht r hw L j hl⟩

end Energy

/- The sixth power in the time weight pays for the square of a cubic
factor. One power remains outside the sum of the quadratic rows. -/
private theorem cubic_bound
    {l Δ E : ℝ} (hl : 0 ≤ l) (hΔ : 0 ≤ Δ) (hE : 0 ≤ E)
    (hm : l ^ 6 * Δ ≤ 25 * E) :
    l ^ 3 * Real.sqrt Δ ≤ Real.sqrt (25 * E) := by
  have hleft : 0 ≤ l ^ 3 * Real.sqrt Δ :=
    mul_nonneg (pow_nonneg hl _) (Real.sqrt_nonneg _)
  have hright : 0 ≤ 25 * E := by positivity
  apply (Real.le_sqrt hleft hright).2
  calc
    (l ^ 3 * Real.sqrt Δ) ^ 2 = (l ^ 3) ^ 2 * Δ := by
      rw [mul_pow, Real.sq_sqrt hΔ]
    _ = l ^ 6 * Δ := by ring
    _ ≤ 25 * E := hm

section Rows

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem quadratic_norm_sum
    (l : ℝ) (v : Fin 4 → Z) :
    (∑ i, ‖l ^ 2 • v i‖) = l ^ 2 * ∑ i, ‖v i‖ := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg l)]

private theorem scaled_row_bound
    (v : Fin 4 → Z) {l Δ E D : ℝ}
    (hl : 0 ≤ l) (hΔ : 0 ≤ Δ) (hE : 0 ≤ E)
    (hD : 0 ≤ D)
    (hm : l ^ 6 * Δ ≤ 25 * E)
    (hv : (∑ i, ‖v i‖) ≤ D * Real.sqrt Δ) :
    l * (∑ i, ‖l ^ 2 • v i‖) ≤ D * Real.sqrt (25 * E) := by
  have hc := cubic_bound hl hΔ hE hm
  calc
    l * (∑ i, ‖l ^ 2 • v i‖) =
        l * (l ^ 2 * ∑ i, ‖v i‖) := by rw [quadratic_norm_sum]
    _ = l ^ 3 * ∑ i, ‖v i‖ := by ring
    _ ≤ l ^ 3 * (D * Real.sqrt Δ) :=
      mul_le_mul_of_nonneg_left hv (pow_nonneg hl _)
    _ = D * (l ^ 3 * Real.sqrt Δ) := mul_left_comm _ _ _
    _ ≤ D * Real.sqrt (25 * E) := mul_le_mul_of_nonneg_left hc hD

end Rows

theorem the_same_terminal_windows_have_small_quadratically_scaled_physical_rows :
  ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (a b : ℝ),
    let ν := (volume.restrict (Icc a b)).prod μ
    let H := Lp (Quaternion ℝ) 2 ν
    let F := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    let Y := Lp F 2 ν
    let W := WithLp 2 (H × Y)
    a < b →
    ∀ (U : Set E₄) (π : E₄ → ℝ × X) (c : ℝ≥0∞),
    let τ := volume.restrict U
    let Z := Lp ℍᵣ 2 τ
    c ≠ (⊤ : ℝ≥0∞) → Measurable π → τ.map π ≤ c • ν → IsOpen U →
    ∀ (A : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (M : Fin 4 → Fin 4 → E₄ → ℝ) (K : ℝ),
    0 ≤ K →
    ∀ (P : H →L[ℝ] Z) (T : Fin 4 → Y →L[ℝ] Z),
    (∀ z : H, ⇑(P z) =ᵐ[τ] fun u => A u (z (π u))) →
    (∀ i d, ⇑(T i d) =ᵐ[τ] fun u => ∑ k : Fin 4, M k i u • A u (d (π u) k)) →
    (∀ z, ‖P z‖ ≤ c.toReal ^ (1 / 2 : ℝ) * ‖z‖) →
    (∀ i d, ‖T i d‖ ≤ 4 * K * c.toReal ^ (1 / 2 : ℝ) * ‖d‖) →
    ∀ (w g : H) (r : Y) (C : W → Prop),
    (∀ (L : H →L[ℝ] ℝ) (K : Y →L[ℝ] ℝ),
      (∀ q, C q → L q.fst = K q.snd) → L w = K r) →
    ∀ E : ℝ,
    (∀ s : ℝ, (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖w p - g p‖ ^ 2 ∂ν) ≤
      125 * E) →
    (1 + b - a) * (∫ p in {p : ℝ × X | b - 6 ≤ p.1}, ‖w p - g p‖ ^ 2 ∂ν) ≤
      216 * Real.exp 6 * E →
    0 ≤ E →
    (∫ p, (1 + p.1 - a) * ‖r p‖ ^ 2 ∂ν) ≤ 25 * E →
    ∀ (n N j : ℕ),
    let L := n + 1
    a ≤ (n : ℝ) → n + L + 12 + L ^ 6 ≤ N → (N : ℝ) - 1 < b →
    N - L - 3 ≤ j → j < N - 3 → (∀ᵐ z ∂τ, |(π z).1 - (j : ℝ)| ≤ 2) →
    let Δ := ∫ p in {p : ℝ × X | |p.1 - (j : ℝ)| ≤ 2}, ‖r p‖ ^ 2 ∂ν
    (Icc ((j : ℝ) - 2) ((j : ℝ) + 2) ⊆ Icc a b) ∧
    (∀ t : ℝ, |t - (j : ℝ)| ≤ 2 → (L : ℝ) ^ 6 ≤ 1 + t - a) ∧
    (L : ℝ) ^ 6 * Δ ≤ 25 * E ∧
    ‖P w - P g‖ ^ 2 ≤ c.toReal * (125 * E) ∧
    (L : ℝ) * (∑ i, ‖((L : ℝ) ^ 2) • T i r‖) ≤
      16 * K * c.toReal ^ (1 / 2 : ℝ) * Real.sqrt (25 * E) := by
  intro X _ μ _ a b ν H F Y W hab U π c τ Z hc hπ hle hU A M K hK
    P T hP hT hnP hnT w g r C hdual E hmid hend hE hw n N j L ha hN hb hlo hhi hin Δ
  obtain ⟨hsub, hl, hΔ, hm⟩ :=
    physical_window μ a b r E hw n L N j ha hN hb hlo hhi
  obtain ⟨hinterior, _hterminal⟩ :=
    interior_and_terminal_reads_use_the_same_local_correction
      X μ a b hab U π c hc hπ hle hU A M K hK P T hP hT hnP hnT
      w g r C hdual E hmid hend
  obtain ⟨hvalue, hrows⟩ := hinterior (j : ℝ) hin
  refine ⟨hsub, hl, hm, hvalue, ?_⟩
  have hD : 0 ≤ 16 * K * c.toReal ^ (1 / 2 : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) hK)
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  exact scaled_row_bound (fun i => T i r) (Nat.cast_nonneg L) hΔ hE hD hm hrows

private theorem checkedExpected :
  ∀ (X : Type u) [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (a b : ℝ),
    let ν := (volume.restrict (Icc a b)).prod μ
    let H := Lp (Quaternion ℝ) 2 ν
    let F := PiLp 2 (fun _ : Fin 4 => Quaternion ℝ)
    let Y := Lp F 2 ν
    let W := WithLp 2 (H × Y)
    a < b →
    ∀ (U : Set E₄) (π : E₄ → ℝ × X) (c : ℝ≥0∞),
    let τ := volume.restrict U
    let Z := Lp ℍᵣ 2 τ
    c ≠ (⊤ : ℝ≥0∞) → Measurable π → τ.map π ≤ c • ν → IsOpen U →
    ∀ (A : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (M : Fin 4 → Fin 4 → E₄ → ℝ) (K : ℝ),
    0 ≤ K →
    ∀ (P : H →L[ℝ] Z) (T : Fin 4 → Y →L[ℝ] Z),
    (∀ z : H, ⇑(P z) =ᵐ[τ] fun u => A u (z (π u))) →
    (∀ i d, ⇑(T i d) =ᵐ[τ] fun u => ∑ k : Fin 4, M k i u • A u (d (π u) k)) →
    (∀ z, ‖P z‖ ≤ c.toReal ^ (1 / 2 : ℝ) * ‖z‖) →
    (∀ i d, ‖T i d‖ ≤ 4 * K * c.toReal ^ (1 / 2 : ℝ) * ‖d‖) →
    ∀ (w g : H) (r : Y) (C : W → Prop),
    (∀ (L : H →L[ℝ] ℝ) (K : Y →L[ℝ] ℝ),
      (∀ q, C q → L q.fst = K q.snd) → L w = K r) →
    ∀ E : ℝ,
    (∀ s : ℝ, (∫ p in {p : ℝ × X | |p.1 - s| ≤ 2}, ‖w p - g p‖ ^ 2 ∂ν) ≤
      125 * E) →
    (1 + b - a) * (∫ p in {p : ℝ × X | b - 6 ≤ p.1}, ‖w p - g p‖ ^ 2 ∂ν) ≤
      216 * Real.exp 6 * E →
    0 ≤ E →
    (∫ p, (1 + p.1 - a) * ‖r p‖ ^ 2 ∂ν) ≤ 25 * E →
    ∀ (n N j : ℕ),
    let L := n + 1
    a ≤ (n : ℝ) → n + L + 12 + L ^ 6 ≤ N → (N : ℝ) - 1 < b →
    N - L - 3 ≤ j → j < N - 3 → (∀ᵐ z ∂τ, |(π z).1 - (j : ℝ)| ≤ 2) →
    let Δ := ∫ p in {p : ℝ × X | |p.1 - (j : ℝ)| ≤ 2}, ‖r p‖ ^ 2 ∂ν
    (Icc ((j : ℝ) - 2) ((j : ℝ) + 2) ⊆ Icc a b) ∧
    (∀ t : ℝ, |t - (j : ℝ)| ≤ 2 → (L : ℝ) ^ 6 ≤ 1 + t - a) ∧
    (L : ℝ) ^ 6 * Δ ≤ 25 * E ∧
    ‖P w - P g‖ ^ 2 ≤ c.toReal * (125 * E) ∧
    (L : ℝ) * (∑ i, ‖((L : ℝ) ^ 2) • T i r‖) ≤
      16 * K * c.toReal ^ (1 / 2 : ℝ) * Real.sqrt (25 * E) := the_same_terminal_windows_have_small_quadratically_scaled_physical_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameTerminalWindowsHaveSmallQuadraticallyScaledPhysicalRows
