import KnotHolonomy.Unknotting.DiagramEquivalence.CollaredCuspArcStability

/-!
# Actual source-time localization and annular cusp interpolation

The movie time is smoothly centered to zero outside the cusp core before any
polynomial tail is inserted. An explicit second cutoff interpolates to the
collared cusp on the entire required source-chart window, and leaves the
actual time-zero weighted family outside a larger fixed window. These are
actual smooth families, not hypotheses of a completed movie localization.
-/

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Unknotting.DiagramEquivalence.CuspTimeLocalization

open Reidemeister CuspBlowup LocalMoveCollars CollaredCuspArcStability

/-- Actual weighted family with its time centered by the fixed source cutoff. -/
def localized (γ : ℝ × ℝ → Plane) (q : Variables) : Plane :=
  weightedFamily γ (q.1, q.2.1 * cutoff q.2.2, q.2.2)

theorem localized_contDiff {γ : ℝ × ℝ → Plane} (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ (localized γ) :=
  (weightedFamily_contDiff hγ).comp
    (contDiff_fst.prodMk
      ((contDiff_snd.fst.mul (cutoff_smooth.comp contDiff_snd.snd)).prodMk contDiff_snd.snd))

@[simp] theorem localized_zero {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ)
    (τ u : ℝ) : localized γ (0, τ, u) = riTemplate τ 0 u := by
  rw [localized, weightedFamily_zero hγ]
  rfl

/-- At nonzero scale this is the actual centered source-time movie quotient,
with no Taylor replacement or additional smooth-extension hypothesis. -/
theorem localized_division {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ)
    (δ τ u : ℝ) (hδ : δ ≠ 0) :
    localized γ (δ, τ, u) =
      ![(γ (δ^2 * (τ * cutoff u), δ*u) 0 - γ (δ^2 * (τ * cutoff u), 0) 0) / δ^2,
        (γ (δ^2 * (τ * cutoff u), δ*u) 1 - γ (δ^2 * (τ * cutoff u), 0) 1) / δ^3] :=
  weightedFamily_division hγ δ (τ * cutoff u) u hδ

/-- The original actual weighted movie is unchanged on its protected core. -/
theorem localized_core (γ : ℝ × ℝ → Plane) (δ τ u : ℝ) (hu : |u| ≤ 1) :
    localized γ (δ, τ, u) = weightedFamily γ (δ, τ, u) := by
  simp only [localized, cutoff_one hu, mul_one]

/-- The actual time-zero family is independent of event time on the outer collar. -/
theorem localized_outer (γ : ℝ × ℝ → Plane) (δ τ u : ℝ) (hu : 3/2 ≤ |u|) :
    localized γ (δ, τ, u) = weightedFamily γ (δ, 0, u) := by
  simp only [localized, cutoff_zero hu, mul_zero]

theorem localized_common_collar (γ : ℝ × ℝ → Plane) (δ τ σ u : ℝ)
    (hu : 3/2 ≤ |u|) : localized γ (δ, τ, u) = localized γ (δ, σ, u) := by
  rw [localized_outer γ δ τ u hu, localized_outer γ δ σ u hu]

abbrev InterpolationVariables := ℝ × (ℝ × (ℝ × ℝ))

/-- Actual annular interpolation, with parameter order (scale, lambda, time, source). -/
def interpolation (γ : ℝ × ℝ → Plane) (q : InterpolationVariables) : Plane :=
  localized γ (q.1, q.2.2.1, q.2.2.2) +
    (q.2.1 * cutoff (q.2.2.2 / 10)) •
      (collaredCusp γ (q.1, q.2.2.1, q.2.2.2) -
        localized γ (q.1, q.2.2.1, q.2.2.2))

theorem interpolation_contDiff {γ : ℝ × ℝ → Plane} (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ (interpolation γ) := by
  have hq : ContDiff ℝ ∞ (fun q : InterpolationVariables => (q.1, q.2.2.1, q.2.2.2)) :=
    contDiff_fst.prodMk (contDiff_snd.snd.fst.prodMk contDiff_snd.snd.snd)
  exact ((localized_contDiff hγ).comp hq).add
    ((contDiff_snd.fst.mul
      (cutoff_smooth.comp (contDiff_snd.snd.snd.div_const 10))).smul
      (((collaredCusp_contDiff hγ).comp hq).sub ((localized_contDiff hγ).comp hq)))

@[simp] theorem interpolation_zero {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ)
    (l τ u : ℝ) : interpolation γ (0, l, τ, u) = riTemplate τ 0 u := by
  simp only [interpolation, localized_zero hγ, collaredCusp_zero hγ, sub_self, smul_zero, add_zero]

@[simp] theorem interpolation_lambda_zero (γ : ℝ × ℝ → Plane) (δ τ u : ℝ) :
    interpolation γ (δ, 0, τ, u) = localized γ (δ, τ, u) := by
  simp only [interpolation, zero_mul, zero_smul, add_zero]

/-- At lambda one the whole fixed source-chart window is exactly collared. -/
theorem interpolation_lambda_one (γ : ℝ × ℝ → Plane) (δ τ u : ℝ) (hu : |u| ≤ 10) :
    interpolation γ (δ, 1, τ, u) = collaredCusp γ (δ, τ, u) := by
  have hcut : cutoff (u/10) = 1 := cutoff_one (by
    rw [abs_div]
    norm_num
    linarith)
  rw [interpolation, hcut, mul_one, one_smul]
  abel

/-- The protected actual cusp core is fixed throughout the interpolation. -/
theorem interpolation_core (γ : ℝ × ℝ → Plane) (δ l τ u : ℝ) (hu : |u| ≤ 1) :
    interpolation γ (δ, l, τ, u) = weightedFamily γ (δ, τ, u) := by
  rw [interpolation, localized_core γ δ τ u hu, collaredCusp_core γ δ τ u hu]
  simp only [sub_self, smul_zero, add_zero]

/-- Outside the larger source window the interpolation is exactly localized. -/
theorem interpolation_outer (γ : ℝ × ℝ → Plane) (δ l τ u : ℝ) (hu : 15 ≤ |u|) :
    interpolation γ (δ, l, τ, u) = localized γ (δ, τ, u) := by
  have hcut : cutoff (u/10) = 0 := cutoff_zero (by
    rw [abs_div]
    norm_num
    linarith)
  simp only [interpolation, hcut, mul_zero, zero_smul, add_zero]

/-- The entire interpolation and movie time are frozen on the large exterior. -/
theorem interpolation_frozen_outer (γ : ℝ × ℝ → Plane) (δ l τ u : ℝ)
    (hu : 15 ≤ |u|) :
    interpolation γ (δ, l, τ, u) = weightedFamily γ (δ, 0, u) := by
  rw [interpolation_outer γ δ l τ u hu,
    localized_outer γ δ τ u (by linarith)]

/-- Every interpolated event time has the same actual common outer collar. -/
theorem interpolation_common_collar (γ : ℝ × ℝ → Plane) (δ l τ σ u : ℝ)
    (hu : 3/2 ≤ |u|) :
    interpolation γ (δ, l, τ, u) = interpolation γ (δ, l, σ, u) := by
  simp only [interpolation, localized_outer γ δ τ u hu, localized_outer γ δ σ u hu,
    collaredCusp_common_collar γ δ δ τ σ u hu]

/-- The actual endpoint family with lambda retained as a parameter. -/
def endpointFamily (γ : ℝ × ℝ → Plane) (τ : ℝ) (q : ℝ × (ℝ × ℝ)) : Plane :=
  interpolation γ (q.1, q.2.1, τ, q.2.2)

theorem endpointFamily_contDiff {γ : ℝ × ℝ → Plane} (hγ : ContDiff ℝ ∞ γ) (τ : ℝ) :
    ContDiff ℝ ∞ (endpointFamily γ τ) :=
  (interpolation_contDiff hγ).comp
    (contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_const.prodMk contDiff_snd.snd)))

@[simp] theorem endpointFamily_zero {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ)
    (l τ u : ℝ) : endpointFamily γ τ (0, l, u) = riTemplate τ 0 u :=
  interpolation_zero hγ l τ u

/-- The actual spatial derivative of the interpolated endpoint family. -/
def endpointVelocity (γ : ℝ × ℝ → Plane) (τ : ℝ) (q : ℝ × (ℝ × ℝ)) : Plane :=
  fderiv ℝ (endpointFamily γ τ) q (0, 0, 1)

theorem endpointVelocity_contDiff {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) (τ : ℝ) :
    ContDiff ℝ ∞ (endpointVelocity γ τ) :=
  ((endpointFamily_contDiff hγ.smooth τ).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem endpointVelocity_eq_deriv {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ)
    (τ δ l u : ℝ) : endpointVelocity γ τ (δ, l, u) =
      deriv (fun v => interpolation γ (δ, l, τ, v)) u := by
  have hd := ((endpointFamily_contDiff hγ.smooth τ).differentiable
    (by simp) (δ, l, u)).hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_const u δ).prodMk ((hasDerivAt_const u l).prodMk (hasDerivAt_id u)))
  exact hd.deriv.symm

theorem endpointVelocity_zero {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ)
    (τ l u : ℝ) : endpointVelocity γ τ (0, l, u) = deriv (riTemplate τ 0) u := by
  rw [endpointVelocity_eq_deriv hγ]
  congr 1
  funext v
  exact interpolation_zero hγ l τ v

/-- Compactness makes the actual nonzero spatial derivative uniform in both
lambda and source position. No global Diagram or immersion is assumed. -/
theorem exists_uniform_regular_on_compact {γ : ℝ × ℝ → Plane}
    (hγ : NormalizedCusp γ) (τ : ℝ) (hτ : τ ≠ 0)
    (Λ K : Set ℝ) (hΛ : IsCompact Λ) (hK : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ l ∈ Λ, ∀ u ∈ K,
      deriv (fun v => interpolation γ (δ, l, τ, v)) u ≠ 0 := by
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ z ∈ Λ ×ˢ K, endpointVelocity γ τ (δ, z) ≠ 0 := by
    apply (hΛ.prod hK).eventually_forall_of_forall_eventually
    rintro ⟨l, u⟩ hmem
    have hn : endpointVelocity γ τ (0, l, u) ≠ 0 := by
      rw [endpointVelocity_zero hγ]
      exact template_deriv_ne_zero τ hτ u
    exact (endpointVelocity_contDiff hγ τ).continuous.continuousAt.eventually_ne hn
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨r, hr, ?_⟩
  intro δ hδ l hl u hu
  rw [← endpointVelocity_eq_deriv hγ]
  exact hball (by simpa using hδ) (l, u) ⟨hl, hu⟩

/-- A common scale radius gives actual regularity for both RI endpoints
throughout lambda in [0,1] and the full source transition window [-20,20]. -/
theorem exists_ri_annular_regular {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ l ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (-20 : ℝ) 20,
      deriv (fun v => interpolation γ (δ, l, beforeTime, v)) u ≠ 0 ∧
      deriv (fun v => interpolation γ (δ, l, afterTime, v)) u ≠ 0 := by
  obtain ⟨rb, hrb, hb⟩ := exists_uniform_regular_on_compact hγ beforeTime
    (by norm_num [beforeTime]) (Icc (0 : ℝ) 1) (Icc (-20 : ℝ) 20) isCompact_Icc isCompact_Icc
  obtain ⟨ra, hra, ha⟩ := exists_uniform_regular_on_compact hγ afterTime
    (by norm_num [afterTime]) (Icc (0 : ℝ) 1) (Icc (-20 : ℝ) 20) isCompact_Icc isCompact_Icc
  exact ⟨min rb ra, lt_min hrb hra, fun δ hδ l hl u hu =>
    ⟨hb δ (hδ.trans_le (min_le_left _ _)) l hl u hu,
      ha δ (hδ.trans_le (min_le_right _ _)) l hl u hu⟩⟩

/-- Smooth endpoint family with both scale and interpolation parameter
bundled as the actual finite-dimensional parameter space. -/
def parameterFamily (γ : ℝ × ℝ → Plane) (τ : ℝ) (q : (ℝ × ℝ) × ℝ) : Plane :=
  interpolation γ (q.1.1, q.1.2, τ, q.2)

theorem parameterFamily_contDiff {γ : ℝ × ℝ → Plane} (hγ : ContDiff ℝ ∞ γ) (τ : ℝ) :
    ContDiff ℝ ∞ (parameterFamily γ τ) :=
  (interpolation_contDiff hγ).comp
    (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk (contDiff_const.prodMk contDiff_snd)))

/-- Compact collision stability for the actual interpolation. Every base
collision must lie in the specified open source-pair region; regularity at
the diagonal rules out new pairs appearing there. -/
theorem exists_uniform_collision_capture_on_compact {γ : ℝ × ℝ → Plane}
    (hγ : NormalizedCusp γ) (τ : ℝ) (hτ : τ ≠ 0)
    (Λ K : Set ℝ) (hΛ : IsCompact Λ) (hK : IsCompact K)
    (A : Set (ℝ × ℝ)) (hA : IsOpen A)
    (hbase : ∀ s t, s ≠ t → riTemplate τ 0 s = riTemplate τ 0 t → (s, t) ∈ A) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ l ∈ Λ, ∀ s ∈ K, ∀ t ∈ K,
      s ≠ t → interpolation γ (δ, l, τ, s) = interpolation γ (δ, l, τ, t) → (s, t) ∈ A := by
  let G := parameterFamily γ τ
  have hG : ContDiff ℝ ∞ G := parameterFamily_contDiff hγ.smooth τ
  have hGbase (l : ℝ) : (fun u => G ((0, l), u)) = riTemplate τ 0 :=
    funext (interpolation_zero hγ l τ)
  have hpoint : ∀ z ∈ Λ ×ˢ (K ×ˢ K),
      ∀ᶠ q : ℝ × (ℝ × (ℝ × ℝ)) in 𝓝 (0, z),
        (q.2.2.1 ≠ q.2.2.2 ∧ G ((q.1, q.2.1), q.2.2.1) = G ((q.1, q.2.1), q.2.2.2)) →
          q.2.2 ∈ A := by
    rintro ⟨l, s, t⟩ hmem
    by_cases hst : s = t
    · subst t
      have hreg : Injective (fderiv ℝ (fun u => G ((0, l), u)) s) := by
        rw [hGbase]
        exact fderiv_injective_of_deriv_ne_zero (template_deriv_ne_zero τ hτ s)
      obtain ⟨U, hU, hi, -⟩ := parameterized_local_injective_of_injective_fderiv hG hreg
      have h₁ : Continuous (fun q : ℝ × (ℝ × (ℝ × ℝ)) => ((q.1, q.2.1), q.2.2.1)) := by
        fun_prop
      have h₂ : Continuous (fun q : ℝ × (ℝ × (ℝ × ℝ)) => ((q.1, q.2.1), q.2.2.2)) := by
        fun_prop
      filter_upwards [h₁.continuousAt.preimage_mem_nhds hU,
        h₂.continuousAt.preimage_mem_nhds hU] with q hq₁ hq₂
      intro hq
      exact False.elim (hq.1 (hi (q.1, q.2.1) q.2.2.1 q.2.2.2 hq₁ hq₂ hq.2))
    · by_cases heq : riTemplate τ 0 s = riTemplate τ 0 t
      · have hp : Continuous (fun q : ℝ × (ℝ × (ℝ × ℝ)) => q.2.2) := by fun_prop
        filter_upwards [hp.continuousAt.preimage_mem_nhds (hA.mem_nhds (hbase s t hst heq))]
          with q hq
        exact fun _ => hq
      · have h₁ : Continuous (fun q : ℝ × (ℝ × (ℝ × ℝ)) => G ((q.1, q.2.1), q.2.2.1)) :=
          hG.continuous.comp (by fun_prop)
        have h₂ : Continuous (fun q : ℝ × (ℝ × (ℝ × ℝ)) => G ((q.1, q.2.1), q.2.2.2)) :=
          hG.continuous.comp (by fun_prop)
        have hn : G ((0, l), s) ≠ G ((0, l), t) := by
          change interpolation γ (0, l, τ, s) ≠ interpolation γ (0, l, τ, t)
          rw [interpolation_zero hγ, interpolation_zero hγ]
          exact heq
        filter_upwards [(isClosed_eq h₁ h₂).isOpen_compl.mem_nhds hn] with q hq
        exact fun h => False.elim (hq h.2)
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ z ∈ Λ ×ˢ (K ×ˢ K),
      (z.2.1 ≠ z.2.2 ∧ G ((δ, z.1), z.2.1) = G ((δ, z.1), z.2.2)) → z.2 ∈ A :=
    (hΛ.prod (hK.prod hK)).eventually_forall_of_forall_eventually hpoint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨r, hr, ?_⟩
  intro δ hδ l hl s hs t ht hne heq
  exact hball (by simpa using hδ) (l, s, t) ⟨hl, hs, ht⟩ ⟨hne, heq⟩

/-- The actual negative endpoint interpolation is injective on any specified
compact source interval, uniformly in a compact lambda set and small scale. -/
theorem exists_before_injOn_compact {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ)
    (Λ K : Set ℝ) (hΛ : IsCompact Λ) (hK : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ l ∈ Λ,
      InjOn (fun u => interpolation γ (δ, l, beforeTime, u)) K := by
  obtain ⟨r, hr, hc⟩ := exists_uniform_collision_capture_on_compact hγ beforeTime
    (by norm_num [beforeTime]) Λ K hΛ hK ∅ isOpen_empty
    (fun s t hne heq => False.elim (hne (ri_before_injective heq)))
  refine ⟨r, hr, ?_⟩
  intro δ hδ l hl s hs t ht heq
  by_contra hne
  exact hc δ hδ l hl s hs t ht hne heq

/-- Every actual positive-endpoint collision on the specified compact window
is confined to the untouched core, uniformly throughout the interpolation. -/
theorem exists_after_collisions_in_core_on_compact {γ : ℝ × ℝ → Plane}
    (hγ : NormalizedCusp γ) (Λ K : Set ℝ) (hΛ : IsCompact Λ) (hK : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ l ∈ Λ, ∀ s ∈ K, ∀ t ∈ K,
      s ≠ t → interpolation γ (δ, l, afterTime, s) = interpolation γ (δ, l, afterTime, t) →
        |s| < 1 ∧ |t| < 1 := by
  let A : Set (ℝ × ℝ) := {p | |p.1| < 1 ∧ |p.2| < 1}
  have hA : IsOpen A :=
    (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  have hbase : ∀ s t, s ≠ t → riTemplate afterTime 0 s = riTemplate afterTime 0 t → (s, t) ∈ A := by
    intro s t hne heq
    rcases (ri_after_double_iff s t hne).mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num [A]
  exact exists_uniform_collision_capture_on_compact hγ afterTime
    (by norm_num [afterTime]) Λ K hΛ hK A hA hbase

/-- Actual endpoint source geometry on the entire transition window. The
before endpoint is injective there; all after double pairs lie in the fixed core. -/
theorem exists_ri_annular_collision_control {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ l ∈ Icc (0 : ℝ) 1,
      InjOn (fun u => interpolation γ (δ, l, beforeTime, u)) (Icc (-20 : ℝ) 20) ∧
      (∀ s ∈ Icc (-20 : ℝ) 20, ∀ t ∈ Icc (-20 : ℝ) 20,
        s ≠ t → interpolation γ (δ, l, afterTime, s) = interpolation γ (δ, l, afterTime, t) →
          |s| < 1 ∧ |t| < 1) := by
  obtain ⟨rb, hrb, hb⟩ := exists_before_injOn_compact hγ
    (Icc (0 : ℝ) 1) (Icc (-20 : ℝ) 20) isCompact_Icc isCompact_Icc
  obtain ⟨ra, hra, ha⟩ := exists_after_collisions_in_core_on_compact hγ
    (Icc (0 : ℝ) 1) (Icc (-20 : ℝ) 20) isCompact_Icc isCompact_Icc
  exact ⟨min rb ra, lt_min hrb hra, fun δ hδ l hl =>
    ⟨hb δ (hδ.trans_le (min_le_left _ _)) l hl,
      ha δ (hδ.trans_le (min_le_right _ _)) l hl⟩⟩

/-- The actual annular endpoint interpolation has fixed fibres on its full
compact transition window. The positive pairs remain in the untouched core,
and the negative endpoint is actually injective throughout. -/
theorem exists_ri_annular_fixed_fibres {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ l ∈ Icc (0 : ℝ) 1, ∀ m ∈ Icc (0 : ℝ) 1,
      ∀ s ∈ Icc (-20 : ℝ) 20, ∀ t ∈ Icc (-20 : ℝ) 20,
        (interpolation γ (δ, l, beforeTime, s) = interpolation γ (δ, l, beforeTime, t) ↔
          interpolation γ (δ, m, beforeTime, s) = interpolation γ (δ, m, beforeTime, t)) ∧
        (interpolation γ (δ, l, afterTime, s) = interpolation γ (δ, l, afterTime, t) ↔
          interpolation γ (δ, m, afterTime, s) = interpolation γ (δ, m, afterTime, t)) := by
  obtain ⟨r, hr, hc⟩ := exists_ri_annular_collision_control hγ
  refine ⟨r, hr, ?_⟩
  intro δ hδ l hl m hm s hs t ht
  have hlgeom := hc δ hδ l hl
  have hmgeom := hc δ hδ m hm
  constructor
  · exact ⟨fun he => congrArg (fun u => interpolation γ (δ, m, beforeTime, u))
      (hlgeom.1 hs ht he),
      fun he => congrArg (fun u => interpolation γ (δ, l, beforeTime, u)) (hmgeom.1 hs ht he)⟩
  · by_cases hst : s = t
    · simp only [hst]
    · have hmove : ∀ l' ∈ Icc (0 : ℝ) 1, ∀ m' ∈ Icc (0 : ℝ) 1,
          interpolation γ (δ, l', afterTime, s) = interpolation γ (δ, l', afterTime, t) →
          interpolation γ (δ, m', afterTime, s) = interpolation γ (δ, m', afterTime, t) := by
        intro l' hl' m' hm' he
        obtain ⟨hsc, htc⟩ := (hc δ hδ l' hl').2 s hs t ht hst he
        rw [interpolation_core γ δ l' afterTime s hsc.le,
          interpolation_core γ δ l' afterTime t htc.le] at he
        rw [interpolation_core γ δ m' afterTime s hsc.le,
          interpolation_core γ δ m' afterTime t htc.le]
        exact he
      exact ⟨hmove l hl m hm, hmove m hm l hl⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.CuspTimeLocalization



