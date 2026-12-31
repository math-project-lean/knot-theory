import KnotHolonomy.Unknotting.DiagramEquivalence.LocalMoveCollars

/-!
# Actual endpoint geometry of the collared normalized cusp

The input is a normalized actual smooth cusp. No global Diagram or already
valid RI attachment is assumed. The constructed collared arcs are smooth and
have exact fixed polynomial ends. Compactness makes endpoint regularity
uniform in the blow-up scale, and polynomial growth prevents new collisions
from escaping to infinity. These are the local geometric inputs for a later
relative open-arc isotopy, not a completed arbitrary RI classification.
-/

noncomputable section
open Set Filter Topology Function Manifold
open scoped Manifold ContDiff
set_option maxHeartbeats 800000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.CollaredCuspArcStability

open Reidemeister LocalMoveCollars CuspBlowup

/-- The actual two-parameter endpoint arc family. -/
def arc (γ : ℝ × ℝ → Plane) (τ : ℝ) (q : ℝ × ℝ) : Plane :=
  collaredCusp γ (q.1, τ, q.2)

theorem arc_contDiff {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) (τ : ℝ) :
    ContDiff ℝ ∞ (arc γ τ) :=
  (collaredCusp_contDiff hγ.smooth).comp
    (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))

theorem arc_slice_contDiff {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) (τ δ : ℝ) :
    ContDiff ℝ ∞ (fun s => arc γ τ (δ, s)) :=
  (arc_contDiff hγ τ).comp (contDiff_const.prodMk contDiff_id)

@[simp] theorem arc_zero {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) (τ s : ℝ) :
    arc γ τ (0, s) = riTemplate τ 0 s := collaredCusp_zero hγ τ s

/-- Every scale has exactly the same proper polynomial ends. -/
theorem arc_collar (γ : ℝ × ℝ → Plane) (δ τ s : ℝ) (hs : 3 / 2 ≤ |s|) :
    arc γ τ (δ, s) = ![s^2, s^3] := by
  rw [arc, collaredCusp_collar γ δ τ s hs]
  simp only [riTemplate, cutoff_zero hs, mul_zero, zero_mul, sub_zero]

theorem template_slice_contDiff (τ : ℝ) : ContDiff ℝ ∞ (riTemplate τ 0) :=
  (riTemplate_smooth 0).comp (contDiff_const.prodMk contDiff_id)

private theorem deriv_coordinate {f : ℝ → Plane} (hf : ContDiff ℝ ∞ f)
    (s : ℝ) (i : Fin 2) : deriv (fun u => f u i) s = deriv f s i := by
  exact ((ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
    ((hf.differentiable (by simp) s).hasDerivAt)).deriv

/-- The first actual template derivative is 2s at every point. -/
theorem template_deriv_first (τ s : ℝ) : deriv (riTemplate τ 0) s 0 = 2*s := by
  rw [← deriv_coordinate (template_slice_contDiff τ)]
  simp [riTemplate]

/-- At the central source point the second derivative coordinate is -τ. -/
theorem template_deriv_zero_second (τ : ℝ) : deriv (riTemplate τ 0) 0 1 = -τ := by
  rw [← deriv_coordinate (template_slice_contDiff τ)]
  have hc := (cutoff_smooth.differentiable (by simp) (0 : ℝ)).hasDerivAt
  have hd := ((hasDerivAt_id (0 : ℝ)).pow 3).sub
    (((hasDerivAt_const (0 : ℝ) τ).mul hc).mul (hasDerivAt_id (0 : ℝ)))
  have h := hd.deriv
  change deriv (fun u : ℝ => u^3 - τ * cutoff u * u) 0 = _ at h
  simpa [riTemplate, cutoff_one (by norm_num : |(0 : ℝ)| ≤ 1)] using h

/-- Every noncentral-time template is an actual immersed open arc. -/
theorem template_deriv_ne_zero (τ : ℝ) (hτ : τ ≠ 0) (s : ℝ) :
    deriv (riTemplate τ 0) s ≠ 0 := by
  intro hz
  have hx := congrFun hz 0
  rw [template_deriv_first] at hx
  have hs : s = 0 := by simpa using (mul_eq_zero.mp hx).resolve_left (by norm_num)
  subst s
  have hy := congrFun hz 1
  rw [template_deriv_zero_second] at hy
  exact hτ (neg_eq_zero.mp hy)

/-- The actual source velocity, smooth in scale and source parameter. -/
def velocity (γ : ℝ × ℝ → Plane) (τ : ℝ) (q : ℝ × ℝ) : Plane :=
  fderiv ℝ (arc γ τ) q (0, 1)

theorem velocity_contDiff {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) (τ : ℝ) :
    ContDiff ℝ ∞ (velocity γ τ) :=
  ((arc_contDiff hγ τ).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem velocity_eq_deriv {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) (τ δ s : ℝ) :
    velocity γ τ (δ, s) = deriv (fun u => arc γ τ (δ, u)) s := by
  have hd := ((arc_contDiff hγ τ).differentiable (by simp) (δ, s)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s δ).prodMk (hasDerivAt_id s))
  exact hd.deriv.symm

theorem velocity_zero {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) (τ s : ℝ) :
    velocity γ τ (0, s) = deriv (riTemplate τ 0) s := by
  rw [velocity_eq_deriv hγ]
  congr 1
  funext u
  exact arc_zero hγ τ u

/-- All derivatives on a fixed compact source interval remain nonzero
uniformly for sufficiently small scale. No endpoint Diagram is assumed. -/
theorem exists_uniform_regular_on_compact {γ : ℝ × ℝ → Plane}
    (hγ : NormalizedCusp γ) (τ : ℝ) (hτ : τ ≠ 0)
    (K : Set ℝ) (hK : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ s ∈ K,
      deriv (fun u => arc γ τ (δ, u)) s ≠ 0 := by
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ s ∈ K, velocity γ τ (δ, s) ≠ 0 := by
    apply hK.eventually_forall_of_forall_eventually
    intro s hs
    have hn : velocity γ τ (0, s) ≠ 0 := by
      rw [velocity_zero hγ]
      exact template_deriv_ne_zero τ hτ s
    exact (velocity_contDiff hγ τ).continuous.continuousAt.eventually_ne hn
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨r, hr, ?_⟩
  intro δ hδ s hs
  rw [← velocity_eq_deriv hγ]
  exact hball (by simpa using hδ) s hs

/-- Exact fixed ends upgrade compact derivative stability to the entire real
source line. -/
theorem exists_global_regular {γ : ℝ × ℝ → Plane}
    (hγ : NormalizedCusp γ) (τ : ℝ) (hτ : τ ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ s,
      deriv (fun u => arc γ τ (δ, u)) s ≠ 0 := by
  obtain ⟨r, hr, hreg⟩ := exists_uniform_regular_on_compact hγ τ hτ
    (Icc (-2 : ℝ) 2) isCompact_Icc
  refine ⟨r, hr, ?_⟩
  intro δ hδ s
  by_cases hs : |s| ≤ 2
  · exact hreg δ hδ s (abs_le.mp hs)
  · have hs' : 3 / 2 < |s| := by linarith [lt_of_not_ge hs]
    have he : (fun u => arc γ τ (δ, u)) =ᶠ[𝓝 s] riTemplate τ 0 := by
      filter_upwards [continuous_abs.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hs')] with u hu
      exact collaredCusp_collar γ δ τ u (le_of_lt hu)
    rw [he.deriv_eq]
    exact template_deriv_ne_zero τ hτ s

/-- Uniform closeness of the actual first coordinate on the compact active
window follows from the proved smooth weighted extension at scale zero. -/
theorem exists_first_coordinate_bound {γ : ℝ × ℝ → Plane}
    (hγ : NormalizedCusp γ) (τ : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ s ∈ Icc (-2 : ℝ) 2,
      |arc γ τ (δ, s) 0 - s^2| < 1 := by
  have hc : Continuous (fun q : ℝ × ℝ => |arc γ τ q 0 - q.2^2|) :=
    (((continuous_apply 0).comp (arc_contDiff hγ τ).continuous).sub (continuous_snd.pow 2)).abs
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ s ∈ Icc (-2 : ℝ) 2,
      |arc γ τ (δ, s) 0 - s^2| < 1 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    apply hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds ?_)
    simp only [arc_zero hγ, riTemplate, Matrix.cons_val_zero, sub_self, abs_zero]
    norm_num
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp he
  exact ⟨r, hr, fun δ hδ s hs => hball (by simpa using hδ) s hs⟩

/-- Fixed polynomial ends and the actual coordinate bound exclude every
collision involving a source point outside the compact interval [-2,2]. -/
theorem no_double_outside (γ : ℝ × ℝ → Plane) (τ δ : ℝ)
    (hbound : ∀ s ∈ Icc (-2 : ℝ) 2, |arc γ τ (δ, s) 0 - s^2| < 1)
    (s t : ℝ) (hs : 2 ≤ |s|) (hne : s ≠ t) :
    arc γ τ (δ, s) ≠ arc γ τ (δ, t) := by
  intro heq
  have hscol : 3 / 2 ≤ |s| := by linarith
  by_cases ht : 3 / 2 ≤ |t|
  · rw [arc_collar γ δ τ s hscol, arc_collar γ δ τ t ht] at heq
    have hcube : s^3 = t^3 := congrFun heq 1
    exact hne ((by decide : Odd 3).pow_injective hcube)
  · have ht' : |t| < 3 / 2 := lt_of_not_ge ht
    have htK : t ∈ Icc (-2 : ℝ) 2 := by
      have ht2 : |t| ≤ 2 := by linarith
      exact abs_le.mp ht2
    have hb := (abs_lt.mp (hbound t htK)).2
    have htsq : t^2 < (3 / 2 : ℝ)^2 := by
      have hh := (sq_lt_sq₀ (abs_nonneg t) (by norm_num : (0 : ℝ) ≤ 3 / 2)).mpr ht'
      simpa only [sq_abs] using hh
    have hssq : (2 : ℝ)^2 ≤ s^2 := by
      have hh := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg s)).mpr hs
      simpa only [sq_abs] using hh
    have hx := congrFun heq 0
    rw [arc_collar γ δ τ s hscol] at hx
    change s^2 = arc γ τ (δ, t) 0 at hx
    nlinarith

/-- A common compact source square contains all actual double pairs of every
sufficiently small collared cusp endpoint. -/
theorem exists_uniform_double_pair_bound {γ : ℝ × ℝ → Plane}
    (hγ : NormalizedCusp γ) (τ : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → ∀ s t, s ≠ t →
      arc γ τ (δ, s) = arc γ τ (δ, t) → |s| < 2 ∧ |t| < 2 := by
  obtain ⟨r, hr, hbound⟩ := exists_first_coordinate_bound hγ τ
  refine ⟨r, hr, ?_⟩
  intro δ hδ s t hne heq
  constructor
  · by_contra hs
    exact no_double_outside γ τ δ (hbound δ hδ) s t (le_of_not_gt hs) hne heq
  · by_contra ht
    exact no_double_outside γ τ δ (hbound δ hδ) t s (le_of_not_gt ht) hne.symm heq.symm


theorem fderiv_injective_of_deriv_ne_zero {f : ℝ → Plane} {s : ℝ}
    (h : deriv f s ≠ 0) : Injective (fderiv ℝ f s) := by
  intro a b hab
  have hz : (a - b) • deriv f s = 0 := by
    rw [sub_smul, ← fderiv_eq_smul_deriv, ← fderiv_eq_smul_deriv, hab, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right h)

/-- Uniform injectivity on an actual compact real source interval, proved
from local inverse charts and compactness. -/
theorem eventually_injOn_compact
    {F : ℝ × ℝ → Plane} (hF : ContDiff ℝ ∞ F) {K : Set ℝ} (hK : IsCompact K)
    (hinj : InjOn (fun s => F (0, s)) K)
    (hreg : ∀ s ∈ K, Injective (fderiv ℝ (fun u => F (0, u)) s)) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), InjOn (fun s => F (δ, s)) K := by
  have hpoint : ∀ z ∈ K ×ˢ K, ∀ᶠ q : ℝ × (ℝ × ℝ) in 𝓝 (0, z),
      F (q.1, q.2.1) = F (q.1, q.2.2) → q.2.1 = q.2.2 := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    by_cases hab : a = b
    · subst b
      obtain ⟨U, hU, hlocal, -⟩ := parameterized_local_injective_of_injective_fderiv
        hF (hreg a ha)
      have h₁ : Continuous (fun q : ℝ × (ℝ × ℝ) => (q.1, q.2.1)) := by fun_prop
      have h₂ : Continuous (fun q : ℝ × (ℝ × ℝ) => (q.1, q.2.2)) := by fun_prop
      filter_upwards [h₁.continuousAt.preimage_mem_nhds hU,
        h₂.continuousAt.preimage_mem_nhds hU] with q hq₁ hq₂
      exact hlocal q.1 q.2.1 q.2.2 hq₁ hq₂
    · have hn : F (0, a) ≠ F (0, b) := fun h => hab (hinj ha hb h)
      have h₁ : Continuous (fun q : ℝ × (ℝ × ℝ) => F (q.1, q.2.1)) := by fun_prop
      have h₂ : Continuous (fun q : ℝ × (ℝ × ℝ) => F (q.1, q.2.2)) := by fun_prop
      filter_upwards [(isClosed_eq h₁ h₂).isOpen_compl.mem_nhds hn] with q hq
      exact fun h => False.elim (hq h)
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ z ∈ K ×ˢ K,
      F (δ, z.1) = F (δ, z.2) → z.1 = z.2 :=
    (hK.prod hK).eventually_forall_of_forall_eventually hpoint
  filter_upwards [he] with δ hδ
  intro a ha b hb heq
  exact hδ (a, b) ⟨ha, hb⟩ heq

/-- The actual negative-time collared cusp has no self-crossing at any source
point when the scale is sufficiently small. -/
theorem exists_before_injective {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r → Injective (fun s => arc γ beforeTime (δ, s)) := by
  have hbase : (fun s => arc γ beforeTime (0, s)) = riTemplate beforeTime 0 :=
    funext (arc_zero hγ beforeTime)
  have hτ : beforeTime ≠ 0 := by norm_num [beforeTime]
  have hinj : InjOn (fun s => arc γ beforeTime (0, s)) (Icc (-2 : ℝ) 2) := by
    rw [hbase]
    exact ri_before_injective.injOn
  have hreg : ∀ s ∈ Icc (-2 : ℝ) 2,
      Injective (fderiv ℝ (fun u => arc γ beforeTime (0, u)) s) := by
    intro s hs
    rw [hbase]
    exact fderiv_injective_of_deriv_ne_zero (template_deriv_ne_zero beforeTime hτ s)
  have hi := eventually_injOn_compact (arc_contDiff hγ beforeTime) isCompact_Icc hinj hreg
  obtain ⟨r₁, hr₁, hi₁⟩ := Metric.mem_nhds_iff.mp hi
  obtain ⟨r₂, hr₂, hbound⟩ := exists_uniform_double_pair_bound hγ beforeTime
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  intro δ hδ s t heq
  by_contra hne
  obtain ⟨hs, ht⟩ := hbound δ (lt_of_lt_of_le hδ (min_le_right _ _)) s t hne heq
  have hrδ : δ ∈ Metric.ball (0 : ℝ) r₁ := by
    simpa using lt_of_lt_of_le hδ (min_le_left r₁ r₂)
  exact hne (hi₁ hrδ (abs_le.mp hs.le) (abs_le.mp ht.le) heq)

end KnotHolonomy.Unknotting.DiagramEquivalence.CollaredCuspArcStability


