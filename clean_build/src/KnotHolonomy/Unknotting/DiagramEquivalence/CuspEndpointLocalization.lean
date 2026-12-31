import KnotHolonomy.Unknotting.DiagramEquivalence.CuspTimeLocalization
import KnotHolonomy.Unknotting.DiagramEquivalence.CollaredCuspPairTracking

/-!
# Actual weighted endpoint to source-time-localized endpoint

The interpolation changes actual movie time by a source-dependent factor.
Its scale-zero family depends on the interpolation parameter. The geometry
of every such base slice is proved explicitly, then finite-dimensional local
inverse charts and compactness transfer it to small actual nonzero scales.
No global Circle attachment, over transport, or exterior freezing is assumed.
-/

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Unknotting.DiagramEquivalence.CuspEndpointLocalization

open Reidemeister CuspBlowup LocalMoveCollars CollaredCuspArcStability CollaredCuspPairTracking

/-- The actual source-dependent interpolation of movie time. -/
def timeFactor (l u : ℝ) : ℝ := 1 - l + l * cutoff u

theorem timeFactor_contDiff : ContDiff ℝ ∞ (fun q : ℝ × ℝ => timeFactor q.1 q.2) :=
  (contDiff_const.sub contDiff_fst).add (contDiff_fst.mul (cutoff_smooth.comp contDiff_snd))

@[simp] theorem timeFactor_zero (u : ℝ) : timeFactor 0 u = 1 := by simp [timeFactor]
@[simp] theorem timeFactor_one (u : ℝ) : timeFactor 1 u = cutoff u := by simp [timeFactor]

theorem timeFactor_core (l u : ℝ) (hu : |u| ≤ 1) : timeFactor l u = 1 := by
  simp [timeFactor, cutoff_one hu]

/-- Convexity bounds without using evenness of the cutoff. -/
theorem timeFactor_bound (l u : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) :
    0 ≤ timeFactor l u ∧ timeFactor l u ≤ 1 := by
  have hn := mul_nonneg hl.1 (cutoff_nonneg u)
  have hm := mul_le_mul_of_nonneg_left (cutoff_le_one u) hl.1
  dsimp [timeFactor]
  constructor <;> nlinarith [hl.2]

abbrev Variables := ℝ × (ℝ × (ℝ × ℝ))

/-- Actual endpoint homotopy, with parameter order (scale, lambda, time, source). -/
def homotopy (γ : ℝ × ℝ → Plane) (q : Variables) : Plane :=
  weightedFamily γ (q.1, q.2.2.1 * timeFactor q.2.1 q.2.2.2, q.2.2.2)

theorem homotopy_contDiff {γ : ℝ × ℝ → Plane} (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ (homotopy γ) :=
  (weightedFamily_contDiff hγ).comp
    (contDiff_fst.prodMk
      ((contDiff_snd.snd.fst.mul
        (timeFactor_contDiff.comp (contDiff_snd.fst.prodMk contDiff_snd.snd.snd))).prodMk
          contDiff_snd.snd.snd))

@[simp] theorem homotopy_lambda_zero (γ : ℝ × ℝ → Plane) (δ τ u : ℝ) :
    homotopy γ (δ, 0, τ, u) = weightedFamily γ (δ, τ, u) := by
  simp only [homotopy, timeFactor_zero, mul_one]

@[simp] theorem homotopy_lambda_one (γ : ℝ × ℝ → Plane) (δ τ u : ℝ) :
    homotopy γ (δ, 1, τ, u) = CuspTimeLocalization.localized γ (δ, τ, u) := by
  simp only [homotopy, timeFactor_one, CuspTimeLocalization.localized]

/-- The actual weighted endpoint is unchanged on its protected core. -/
theorem homotopy_core (γ : ℝ × ℝ → Plane) (δ l τ u : ℝ) (hu : |u| ≤ 1) :
    homotopy γ (δ, l, τ, u) = weightedFamily γ (δ, τ, u) := by
  simp only [homotopy, timeFactor_core l u hu, mul_one]

/-- The same actual core is exactly the collared cusp core. -/
theorem homotopy_core_arc (γ : ℝ × ℝ → Plane) (δ l τ u : ℝ) (hu : |u| ≤ 1) :
    homotopy γ (δ, l, τ, u) = arc γ τ (δ, u) := by
  rw [homotopy_core γ δ l τ u hu, arc, collaredCusp_core γ δ τ u hu]

/-- At nonzero scale the homotopy is an exact actual centered movie quotient. -/
theorem homotopy_division {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ)
    (δ l τ u : ℝ) (hδ : δ ≠ 0) :
    homotopy γ (δ, l, τ, u) =
      ![(γ (δ^2 * (τ*timeFactor l u), δ*u) 0 - γ (δ^2 * (τ*timeFactor l u), 0) 0) / δ^2,
        (γ (δ^2 * (τ*timeFactor l u), δ*u) 1 - γ (δ^2 * (τ*timeFactor l u), 0) 1) / δ^3] :=
  weightedFamily_division hγ δ (τ*timeFactor l u) u hδ

/-- The scale-zero model really depends on lambda; its first coordinate stays u². -/
def model (l τ u : ℝ) : Plane := ![u^2, u^3 - τ * timeFactor l u * u]

@[simp] theorem homotopy_zero {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ)
    (l τ u : ℝ) : homotopy γ (0, l, τ, u) = model l τ u :=
  weightedFamily_zero hγ (τ*timeFactor l u) u

theorem model_contDiff (l τ : ℝ) : ContDiff ℝ ∞ (model l τ) := by
  have hf : ContDiff ℝ ∞ (timeFactor l) := contDiff_const.add (contDiff_const.mul cutoff_smooth)
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_id.pow 2
  · exact (contDiff_id.pow 3).sub ((contDiff_const.mul hf).mul contDiff_id)

theorem model_core (l τ u : ℝ) (hu : |u| ≤ 1) : model l τ u = riTemplate τ 0 u := by
  simp only [model, riTemplate, timeFactor_core l u hu, cutoff_one hu, mul_one]

private theorem deriv_coordinate {f : ℝ → Plane} (hf : ContDiff ℝ ∞ f)
    (u : ℝ) (i : Fin 2) : deriv (fun v => f v i) u = deriv f u i :=
  ((ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u
    ((hf.differentiable (by simp) u).hasDerivAt)).deriv

theorem model_deriv_first (l τ u : ℝ) : deriv (model l τ) u 0 = 2*u := by
  rw [← deriv_coordinate (model_contDiff l τ)]
  simp [model]

theorem model_deriv_zero_second (l τ : ℝ) : deriv (model l τ) 0 1 = -τ := by
  have he : model l τ =ᶠ[𝓝 (0 : ℝ)] riTemplate τ 0 := by
    filter_upwards [continuous_abs.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (by norm_num : |(0 : ℝ)| < 1))] with u hu
    exact model_core l τ u (le_of_lt hu)
  rw [he.deriv_eq]
  exact template_deriv_zero_second τ

/-- Every lambda base slice is actually regular at either noncentral endpoint. -/
theorem model_deriv_ne_zero (l τ : ℝ) (hτ : τ ≠ 0) (u : ℝ) :
    deriv (model l τ) u ≠ 0 := by
  intro hz
  have hx := congrFun hz 0
  rw [model_deriv_first] at hx
  have hu : u = 0 := by simpa using (mul_eq_zero.mp hx).resolve_left (by norm_num)
  subst u
  have hy := congrFun hz 1
  rw [model_deriv_zero_second] at hy
  exact hτ (neg_eq_zero.mp hy)

/-- An actual distinct base double pair obeys an equation using both time
factors separately. No evenness of the cutoff is used. -/
theorem model_double_reduction (l τ s t : ℝ) (hne : s ≠ t)
    (heq : model l τ s = model l τ t) :
    t = -s ∧ s ≠ 0 ∧ 2*s^2 = τ * (timeFactor l s + timeFactor l t) := by
  have hx : s^2 = t^2 := congrFun heq 0
  have hneg := (sq_eq_sq_iff_eq_or_eq_neg.mp hx).resolve_left hne
  have ht : t = -s := by linarith
  have hs : s ≠ 0 := by intro hz; apply hne; rw [hz, ht, hz]; norm_num
  have hy := congrFun heq 1
  change s^3 - τ * timeFactor l s * s = t^3 - τ * timeFactor l t * t at hy
  rw [ht] at hy
  have hf : s * (2*s^2 - τ*(timeFactor l s + timeFactor l (-s))) = 0 := by
    nlinarith [hy]
  have hh := (mul_eq_zero.mp hf).resolve_left hs
  refine ⟨ht, hs, ?_⟩
  rw [ht]
  linarith

/-- The actual negative endpoint model is injective for every lambda in [0,1]. -/
theorem model_before_injective (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1) :
    Injective (model l beforeTime) := by
  intro s t heq
  by_contra hne
  obtain ⟨ht, hs, hh⟩ := model_double_reduction l beforeTime s t hne heq
  have hfs := (timeFactor_bound l s hl).1
  have hft := (timeFactor_bound l t hl).1
  dsimp [beforeTime] at hh
  nlinarith [sq_pos_of_ne_zero hs]

/-- Every positive model double pair lies in the fixed core and is exactly
±1/2. The two scalar time factors are bounded independently. -/
theorem model_after_double_iff (l : ℝ) (hl : l ∈ Icc (0 : ℝ) 1)
    (s t : ℝ) (hne : s ≠ t) :
    model l afterTime s = model l afterTime t ↔
      (s = 1/2 ∧ t = -(1/2)) ∨ (s = -(1/2) ∧ t = 1/2) := by
  constructor
  · intro heq
    obtain ⟨ht, hs, hh⟩ := model_double_reduction l afterTime s t hne heq
    have hfs := (timeFactor_bound l s hl).2
    have hft := (timeFactor_bound l t hl).2
    have hsq : s^2 ≤ (1/2 : ℝ)^2 := by
      dsimp [afterTime] at hh
      nlinarith
    have hsabs : |s| ≤ 1/2 := by
      exact (sq_le_sq₀ (abs_nonneg s) (by norm_num : (0 : ℝ) ≤ 1/2)).mp
        (by simpa only [sq_abs] using hsq)
    have htabs : |t| ≤ 1/2 := by simpa only [ht, abs_neg] using hsabs
    rw [timeFactor_core l s (by linarith), timeFactor_core l t (by linarith)] at hh
    have hroot : s^2 = (1/2 : ℝ)^2 := by
      norm_num [afterTime] at hh
      nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hroot with hp | hm
    · exact Or.inl ⟨hp, by rw [ht, hp]⟩
    · exact Or.inr ⟨hm, by rw [ht, hm]; ring⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp only [model, timeFactor_core l (1/2) (by norm_num),
        timeFactor_core l (-(1/2)) (by norm_num)]
      norm_num [afterTime]
    · simp only [model, timeFactor_core l (1/2) (by norm_num),
        timeFactor_core l (-(1/2)) (by norm_num)]
      norm_num [afterTime]

/-- Actual family with scale and lambda bundled as a finite-dimensional parameter. -/
def endpointCurve (γ : ℝ × ℝ → Plane) (τ : ℝ) (q : (ℝ × ℝ) × ℝ) : Plane :=
  homotopy γ (q.1.1, q.1.2, τ, q.2)

theorem endpointCurve_contDiff {γ : ℝ × ℝ → Plane} (hγ : ContDiff ℝ ∞ γ) (τ : ℝ) :
    ContDiff ℝ ∞ (endpointCurve γ τ) :=
  (homotopy_contDiff hγ).comp
    (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk (contDiff_const.prodMk contDiff_snd)))

/-- Actual source velocity, smooth in both scale and lambda. -/
def endpointVelocity (γ : ℝ × ℝ → Plane) (τ : ℝ) (q : ℝ × (ℝ × ℝ)) : Plane :=
  fderiv ℝ (fun z : ℝ × (ℝ × ℝ) => homotopy γ (z.1, z.2.1, τ, z.2.2)) q (0, 0, 1)

theorem endpointVelocity_contDiff {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) (τ : ℝ) :
    ContDiff ℝ ∞ (endpointVelocity γ τ) := by
  have hF : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => homotopy γ (z.1, z.2.1, τ, z.2.2)) :=
    (homotopy_contDiff hγ.smooth).comp
      (contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_const.prodMk contDiff_snd.snd)))
  exact (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem endpointVelocity_eq_deriv {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ)
    (τ δ l u : ℝ) : endpointVelocity γ τ (δ, l, u) =
      deriv (fun v => homotopy γ (δ, l, τ, v)) u := by
  have hF : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => homotopy γ (z.1, z.2.1, τ, z.2.2)) :=
    (homotopy_contDiff hγ.smooth).comp
      (contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_const.prodMk contDiff_snd.snd)))
  have hd := (hF.differentiable (by simp) (δ, l, u)).hasFDerivAt.comp_hasDerivAt u
    ((hasDerivAt_const u δ).prodMk ((hasDerivAt_const u l).prodMk (hasDerivAt_id u)))
  exact hd.deriv.symm

theorem endpointVelocity_zero {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ)
    (τ l u : ℝ) : endpointVelocity γ τ (0, l, u) = deriv (model l τ) u := by
  rw [endpointVelocity_eq_deriv hγ]
  congr 1
  funext v
  exact homotopy_zero hγ l τ v

/-- Actual derivative regularity is uniform in a compact lambda/source window,
using the separately proved geometry of every lambda-dependent base slice. -/
theorem exists_uniform_regular_on_compact {γ : ℝ × ℝ → Plane}
    (hγ : NormalizedCusp γ) (τ : ℝ) (hτ : τ ≠ 0)
    (Λ K : Set ℝ) (hΛ : IsCompact Λ) (hK : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ l ∈ Λ, ∀ u ∈ K,
      deriv (fun v => homotopy γ (δ, l, τ, v)) u ≠ 0 := by
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ z ∈ Λ ×ˢ K, endpointVelocity γ τ (δ, z) ≠ 0 := by
    apply (hΛ.prod hK).eventually_forall_of_forall_eventually
    rintro ⟨l, u⟩ hmem
    have hn : endpointVelocity γ τ (0, l, u) ≠ 0 := by
      rw [endpointVelocity_zero hγ]
      exact model_deriv_ne_zero l τ hτ u
    exact (endpointVelocity_contDiff hγ τ).continuous.continuousAt.eventually_ne hn
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨r, hr, ?_⟩
  intro δ hδ l hl u hu
  rw [← endpointVelocity_eq_deriv hγ]
  exact hball (by simpa using hδ) (l, u) ⟨hl, hu⟩

/-- Compact collision capture from the actual lambda-dependent base slices.
The base collision condition is checked separately for each lambda. -/
theorem exists_uniform_collision_capture_on_compact {γ : ℝ × ℝ → Plane}
    (hγ : NormalizedCusp γ) (τ : ℝ) (hτ : τ ≠ 0)
    (Λ K : Set ℝ) (hΛ : IsCompact Λ) (hK : IsCompact K)
    (A : Set (ℝ × ℝ)) (hA : IsOpen A)
    (hbase : ∀ l ∈ Λ, ∀ s t, s ≠ t → model l τ s = model l τ t → (s, t) ∈ A) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ l ∈ Λ, ∀ s ∈ K, ∀ t ∈ K,
      s ≠ t → homotopy γ (δ, l, τ, s) = homotopy γ (δ, l, τ, t) → (s, t) ∈ A := by
  let G := endpointCurve γ τ
  have hG : ContDiff ℝ ∞ G := endpointCurve_contDiff hγ.smooth τ
  have hGbase (l : ℝ) : (fun u => G ((0, l), u)) = model l τ :=
    funext (homotopy_zero hγ l τ)
  have hpoint : ∀ z ∈ Λ ×ˢ (K ×ˢ K),
      ∀ᶠ q : ℝ × (ℝ × (ℝ × ℝ)) in 𝓝 (0, z),
        (q.2.2.1 ≠ q.2.2.2 ∧ G ((q.1, q.2.1), q.2.2.1) = G ((q.1, q.2.1), q.2.2.2)) →
          q.2.2 ∈ A := by
    rintro ⟨l, s, t⟩ hmem
    by_cases hst : s = t
    · subst t
      have hreg : Injective (fderiv ℝ (fun u => G ((0, l), u)) s) := by
        rw [hGbase]
        exact fderiv_injective_of_deriv_ne_zero (model_deriv_ne_zero l τ hτ s)
      obtain ⟨U, hU, hi, -⟩ := parameterized_local_injective_of_injective_fderiv hG hreg
      have h₁ : Continuous (fun q : ℝ × (ℝ × (ℝ × ℝ)) => ((q.1, q.2.1), q.2.2.1)) := by
        fun_prop
      have h₂ : Continuous (fun q : ℝ × (ℝ × (ℝ × ℝ)) => ((q.1, q.2.1), q.2.2.2)) := by
        fun_prop
      filter_upwards [h₁.continuousAt.preimage_mem_nhds hU,
        h₂.continuousAt.preimage_mem_nhds hU] with q hq₁ hq₂
      intro hq
      exact False.elim (hq.1 (hi (q.1, q.2.1) q.2.2.1 q.2.2.2 hq₁ hq₂ hq.2))
    · by_cases heq : model l τ s = model l τ t
      · have hp : Continuous (fun q : ℝ × (ℝ × (ℝ × ℝ)) => q.2.2) := by fun_prop
        filter_upwards [hp.continuousAt.preimage_mem_nhds
          (hA.mem_nhds (hbase l hmem.1 s t hst heq))] with q hq
        exact fun _ => hq
      · have h₁ : Continuous (fun q : ℝ × (ℝ × (ℝ × ℝ)) => G ((q.1, q.2.1), q.2.2.1)) :=
          hG.continuous.comp (by fun_prop)
        have h₂ : Continuous (fun q : ℝ × (ℝ × (ℝ × ℝ)) => G ((q.1, q.2.1), q.2.2.2)) :=
          hG.continuous.comp (by fun_prop)
        have hn : G ((0, l), s) ≠ G ((0, l), t) := by
          change homotopy γ (0, l, τ, s) ≠ homotopy γ (0, l, τ, t)
          rw [homotopy_zero hγ, homotopy_zero hγ]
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

/-- The actual before homotopy is injective on the specified compact source
window, uniformly for lambda in [0,1] and sufficiently small scale. -/
theorem exists_before_injOn_compact {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ)
    (K : Set ℝ) (hK : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ l ∈ Icc (0 : ℝ) 1,
      InjOn (fun u => homotopy γ (δ, l, beforeTime, u)) K := by
  obtain ⟨r, hr, hc⟩ := exists_uniform_collision_capture_on_compact hγ beforeTime
    (by norm_num [beforeTime]) (Icc (0 : ℝ) 1) K isCompact_Icc hK ∅ isOpen_empty
    (fun l hl s t hne heq => False.elim (hne (model_before_injective l hl heq)))
  refine ⟨r, hr, ?_⟩
  intro δ hδ l hl s hs t ht heq
  by_contra hne
  exact hc δ hδ l hl s hs t ht hne heq

/-- Every actual after double pair within a compact source window remains
inside the protected core, uniformly throughout lambda in [0,1]. -/
theorem exists_after_collisions_in_core_on_compact {γ : ℝ × ℝ → Plane}
    (hγ : NormalizedCusp γ) (K : Set ℝ) (hK : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ l ∈ Icc (0 : ℝ) 1, ∀ s ∈ K, ∀ t ∈ K,
      s ≠ t → homotopy γ (δ, l, afterTime, s) = homotopy γ (δ, l, afterTime, t) →
        |s| < 1 ∧ |t| < 1 := by
  let A : Set (ℝ × ℝ) := {p | |p.1| < 1 ∧ |p.2| < 1}
  have hA : IsOpen A :=
    (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  have hbase : ∀ l ∈ Icc (0 : ℝ) 1, ∀ s t,
      s ≠ t → model l afterTime s = model l afterTime t → (s, t) ∈ A := by
    intro l hl s t hne heq
    rcases (model_after_double_iff l hl s t hne).mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num [A]
  exact exists_uniform_collision_capture_on_compact hγ afterTime
    (by norm_num [afterTime]) (Icc (0 : ℝ) 1) K isCompact_Icc hK A hA hbase

/-- One common small-scale radius gives the actual regularity of both
endpoint homotopies on the full compact transition window. -/
theorem exists_ri_endpoint_regular {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ l ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (-20 : ℝ) 20,
      deriv (fun v => homotopy γ (δ, l, beforeTime, v)) u ≠ 0 ∧
      deriv (fun v => homotopy γ (δ, l, afterTime, v)) u ≠ 0 := by
  obtain ⟨rb, hrb, hb⟩ := exists_uniform_regular_on_compact hγ beforeTime
    (by norm_num [beforeTime]) (Icc (0 : ℝ) 1) (Icc (-20 : ℝ) 20) isCompact_Icc isCompact_Icc
  obtain ⟨ra, hra, ha⟩ := exists_uniform_regular_on_compact hγ afterTime
    (by norm_num [afterTime]) (Icc (0 : ℝ) 1) (Icc (-20 : ℝ) 20) isCompact_Icc isCompact_Icc
  exact ⟨min rb ra, lt_min hrb hra, fun δ hδ l hl u hu =>
    ⟨hb δ (hδ.trans_le (min_le_left _ _)) l hl u hu,
      ha δ (hδ.trans_le (min_le_right _ _)) l hl u hu⟩⟩

/-- Actual before injectivity and after protected-core collision confinement
hold with one common small-scale radius on the entire transition window. -/
theorem exists_ri_endpoint_collision_control {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ l ∈ Icc (0 : ℝ) 1,
      InjOn (fun u => homotopy γ (δ, l, beforeTime, u)) (Icc (-20 : ℝ) 20) ∧
      (∀ s ∈ Icc (-20 : ℝ) 20, ∀ t ∈ Icc (-20 : ℝ) 20,
        s ≠ t → homotopy γ (δ, l, afterTime, s) = homotopy γ (δ, l, afterTime, t) →
          |s| < 1 ∧ |t| < 1) := by
  obtain ⟨rb, hrb, hb⟩ := exists_before_injOn_compact hγ (Icc (-20 : ℝ) 20) isCompact_Icc
  obtain ⟨ra, hra, ha⟩ := exists_after_collisions_in_core_on_compact hγ (Icc (-20 : ℝ) 20) isCompact_Icc
  exact ⟨min rb ra, lt_min hrb hra, fun δ hδ l hl =>
    ⟨hb δ (hδ.trans_le (min_le_left _ _)) l hl,
      ha δ (hδ.trans_le (min_le_right _ _)) l hl⟩⟩

/-- One radius simultaneously controls all requested actual endpoint geometry. -/
theorem exists_ri_endpoint_geometry {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ l ∈ Icc (0 : ℝ) 1,
      (∀ u ∈ Icc (-20 : ℝ) 20,
        deriv (fun v => homotopy γ (δ, l, beforeTime, v)) u ≠ 0 ∧
        deriv (fun v => homotopy γ (δ, l, afterTime, v)) u ≠ 0) ∧
      InjOn (fun u => homotopy γ (δ, l, beforeTime, u)) (Icc (-20 : ℝ) 20) ∧
      (∀ s ∈ Icc (-20 : ℝ) 20, ∀ t ∈ Icc (-20 : ℝ) 20,
        s ≠ t → homotopy γ (δ, l, afterTime, s) = homotopy γ (δ, l, afterTime, t) →
          |s| < 1 ∧ |t| < 1) := by
  obtain ⟨rr, hrr, hreg⟩ := exists_ri_endpoint_regular hγ
  obtain ⟨rc, hrc, hcol⟩ := exists_ri_endpoint_collision_control hγ
  exact ⟨min rr rc, lt_min hrr hrc, fun δ hδ l hl =>
    ⟨hreg δ (hδ.trans_le (min_le_left _ _)) l hl,
      hcol δ (hδ.trans_le (min_le_right _ _)) l hl⟩⟩

/-- The before and after actual source fibres are fixed throughout the
endpoint localization homotopy on the full compact transition window. -/
theorem exists_ri_endpoint_fixed_fibres {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ l ∈ Icc (0 : ℝ) 1, ∀ m ∈ Icc (0 : ℝ) 1,
      ∀ s ∈ Icc (-20 : ℝ) 20, ∀ t ∈ Icc (-20 : ℝ) 20,
        (homotopy γ (δ, l, beforeTime, s) = homotopy γ (δ, l, beforeTime, t) ↔
          homotopy γ (δ, m, beforeTime, s) = homotopy γ (δ, m, beforeTime, t)) ∧
        (homotopy γ (δ, l, afterTime, s) = homotopy γ (δ, l, afterTime, t) ↔
          homotopy γ (δ, m, afterTime, s) = homotopy γ (δ, m, afterTime, t)) := by
  obtain ⟨r, hr, hc⟩ := exists_ri_endpoint_collision_control hγ
  refine ⟨r, hr, ?_⟩
  intro δ hδ l hl m hm s hs t ht
  have hlgeom := hc δ hδ l hl
  have hmgeom := hc δ hδ m hm
  constructor
  · exact ⟨fun he => congrArg (fun u => homotopy γ (δ, m, beforeTime, u)) (hlgeom.1 hs ht he),
      fun he => congrArg (fun u => homotopy γ (δ, l, beforeTime, u)) (hmgeom.1 hs ht he)⟩
  · by_cases hst : s = t
    · simp only [hst]
    · have hmove : ∀ l' ∈ Icc (0 : ℝ) 1, ∀ m' ∈ Icc (0 : ℝ) 1,
          homotopy γ (δ, l', afterTime, s) = homotopy γ (δ, l', afterTime, t) →
          homotopy γ (δ, m', afterTime, s) = homotopy γ (δ, m', afterTime, t) := by
        intro l' hl' m' hm' he
        obtain ⟨hsc, htc⟩ := (hc δ hδ l' hl').2 s hs t ht hst he
        rw [homotopy_core γ δ l' afterTime s hsc.le, homotopy_core γ δ l' afterTime t htc.le] at he
        rw [homotopy_core γ δ m' afterTime s hsc.le, homotopy_core γ δ m' afterTime t htc.le]
        exact he
      exact ⟨hmove l hl m hm, hmove m hm l hl⟩

/-- Exact source derivative equality on the open protected core. -/
theorem homotopy_deriv_core (γ : ℝ × ℝ → Plane) (δ l τ u : ℝ) (hu : |u| < 1) :
    deriv (fun v => homotopy γ (δ, l, τ, v)) u = deriv (fun v => arc γ τ (δ, v)) u := by
  have he : (fun v => homotopy γ (δ, l, τ, v)) =ᶠ[𝓝 u] (fun v => arc γ τ (δ, v)) := by
    filter_upwards [continuous_abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds hu)] with v hv
    exact homotopy_core_arc γ δ l τ v (le_of_lt hv)
  exact he.deriv_eq

/-- The actually constructed positive crossing pair stays fixed in lambda
because its entire source neighborhood is unchanged. -/
theorem AfterTracking.homotopy_pair_eq {γ : ℝ × ℝ → Plane} (T : AfterTracking γ)
    (δ : ℝ) (hδ : δ ∈ T.domain) (l : ℝ) :
    homotopy γ (δ, l, afterTime, T.first δ) = homotopy γ (δ, l, afterTime, T.second δ) := by
  rw [homotopy_core_arc γ δ l afterTime (T.first δ) (T.first_core δ hδ).le,
    homotopy_core_arc γ δ l afterTime (T.second δ) (T.second_core δ hδ).le]
  exact T.pair_eq δ hδ

/-- Actual transversality of the two protected positive branches throughout
lambda, derived from the actual tracking construction and core derivative equality. -/
theorem AfterTracking.homotopy_transverse {γ : ℝ × ℝ → Plane} (T : AfterTracking γ)
    (δ : ℝ) (hδ : δ ∈ T.domain) (l : ℝ) :
    LinearIndependent ℝ ![deriv (fun v => homotopy γ (δ, l, afterTime, v)) (T.first δ),
      deriv (fun v => homotopy γ (δ, l, afterTime, v)) (T.second δ)] := by
  rw [homotopy_deriv_core γ δ l afterTime (T.first δ) (T.first_core δ hδ),
    homotopy_deriv_core γ δ l afterTime (T.second δ) (T.second_core δ hδ)]
  exact T.transverse δ hδ

/-- Actual after pairs are exactly the constructed smooth tracked pair on
the full transition window, uniformly in lambda; their tangents stay transverse. -/
theorem exists_after_fixed_pairs {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) :
    ∃ T : AfterTracking γ, ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r →
      δ ∈ T.domain ∧ ∀ l ∈ Icc (0 : ℝ) 1,
        (∀ s ∈ Icc (-20 : ℝ) 20, ∀ t ∈ Icc (-20 : ℝ) 20,
          (s ≠ t ∧ homotopy γ (δ, l, afterTime, s) = homotopy γ (δ, l, afterTime, t)) ↔
            (s = T.first δ ∧ t = T.second δ) ∨ (s = T.second δ ∧ t = T.first δ)) ∧
        LinearIndependent ℝ ![deriv (fun v => homotopy γ (δ, l, afterTime, v)) (T.first δ),
          deriv (fun v => homotopy γ (δ, l, afterTime, v)) (T.second δ)] := by
  obtain ⟨T⟩ := exists_afterTracking hγ
  obtain ⟨rt, hrt, ht⟩ := T.exists_radius
  obtain ⟨rc, hrc, hc⟩ := exists_after_collisions_in_core_on_compact hγ (Icc (-20 : ℝ) 20) isCompact_Icc
  refine ⟨T, min rt rc, lt_min hrt hrc, ?_⟩
  intro δ hδ
  have hdomain := ht δ (hδ.trans_le (min_le_left _ _))
  refine ⟨hdomain, ?_⟩
  intro l hl
  refine ⟨?_, AfterTracking.homotopy_transverse T δ hdomain l⟩
  intro s hs t ht
  constructor
  · rintro ⟨hne, heq⟩
    obtain ⟨hsc, htc⟩ := hc δ (hδ.trans_le (min_le_right _ _)) l hl s hs t ht hne heq
    rw [homotopy_core_arc γ δ l afterTime s hsc.le,
      homotopy_core_arc γ δ l afterTime t htc.le] at heq
    exact (T.exact_pairs δ hdomain s t).mp ⟨hne, heq⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨T.distinct δ hdomain, AfterTracking.homotopy_pair_eq T δ hdomain l⟩
    · exact ⟨(T.distinct δ hdomain).symm, (AfterTracking.homotopy_pair_eq T δ hdomain l).symm⟩

/-- A jointly smooth actual real-time version, stationary before zero and
after one. Every real time is sent to lambda in [0,1]. -/
def stationary (γ : ℝ × ℝ → Plane) (q : Variables) : Plane :=
  homotopy γ (q.1, Real.smoothTransition q.2.1, q.2.2.1, q.2.2.2)

theorem stationary_contDiff {γ : ℝ × ℝ → Plane} (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ (stationary γ) :=
  (homotopy_contDiff hγ).comp
    (contDiff_fst.prodMk ((Real.smoothTransition.contDiff.comp contDiff_snd.fst).prodMk
      (contDiff_snd.snd.fst.prodMk contDiff_snd.snd.snd)))

theorem stationary_left (γ : ℝ × ℝ → Plane) (δ t τ u : ℝ) (ht : t ≤ 0) :
    stationary γ (δ, t, τ, u) = weightedFamily γ (δ, τ, u) := by
  rw [stationary, Real.smoothTransition.zero_of_nonpos ht, homotopy_lambda_zero]

theorem stationary_right (γ : ℝ × ℝ → Plane) (δ t τ u : ℝ) (ht : 1 ≤ t) :
    stationary γ (δ, t, τ, u) = CuspTimeLocalization.localized γ (δ, τ, u) := by
  rw [stationary, Real.smoothTransition.one_of_one_le ht, homotopy_lambda_one]

theorem stationary_core (γ : ℝ × ℝ → Plane) (δ t τ u : ℝ) (hu : |u| ≤ 1) :
    stationary γ (δ, t, τ, u) = weightedFamily γ (δ, τ, u) :=
  homotopy_core γ δ (Real.smoothTransition t) τ u hu

/-- One scale radius controls actual geometry for every real stationary time
on the specified compact source window. No global source claim is made. -/
theorem exists_stationary_endpoint_geometry {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ t : ℝ,
      (∀ u ∈ Icc (-20 : ℝ) 20,
        deriv (fun v => stationary γ (δ, t, beforeTime, v)) u ≠ 0 ∧
        deriv (fun v => stationary γ (δ, t, afterTime, v)) u ≠ 0) ∧
      InjOn (fun u => stationary γ (δ, t, beforeTime, u)) (Icc (-20 : ℝ) 20) ∧
      (∀ s ∈ Icc (-20 : ℝ) 20, ∀ u ∈ Icc (-20 : ℝ) 20,
        s ≠ u → stationary γ (δ, t, afterTime, s) = stationary γ (δ, t, afterTime, u) →
          |s| < 1 ∧ |u| < 1) := by
  obtain ⟨r, hr, hc⟩ := exists_ri_endpoint_geometry hγ
  refine ⟨r, hr, ?_⟩
  intro δ hδ t
  exact hc δ hδ (Real.smoothTransition t)
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.CuspEndpointLocalization



