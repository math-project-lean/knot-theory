import KnotHolonomy.Unknotting.DiagramEquivalence.CuspPhysicalGluing
import KnotHolonomy.Unknotting.DiagramEquivalence.CuspEndpointLocalization
import KnotHolonomy.Unknotting.DiagramEquivalence.EmbeddingStability
import KnotHolonomy.Unknotting.DiagramEquivalence.PlanarLift

/-!
# Actual global original-to-localized cusp endpoint curves

The source-time interpolation and its center use exactly the same movie
time. The construction gives actual jointly smooth Circle curves, their
literal endpoint translations, exact normalized local charts, and a common
centered-time exterior slice. It does not declare a global Diagram.

A separate actual spatial construction freezes the central height while
moving the centered plane slice. Its central slice is the original spatial
embedding, so actual smooth embedding stability gives a small-time radius.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Unknotting.DiagramEquivalence.CuspEndpointPhysical

open Reidemeister CuspNormalization CuspPhysicalGluing CuspBlowup

/-- An actual plane movie slice centered at the same time, in the fixed
central frame. The parameter is the offset from the critical movie time. -/
def centeredCurve (F : ℝ × Circle → Plane) (t₀ : ℝ) (x₀ : Circle) (q : ℝ × Circle) : Plane :=
  F (t₀ + q.1, q.2) - F (t₀ + q.1, x₀) + F (t₀, x₀)

theorem centeredCurve_contMDiff {F : ℝ × Circle → Plane} (t₀ : ℝ) (x₀ : Circle)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ (centeredCurve F t₀ x₀) := by
  have ht : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × Circle => t₀ + q.1) := contMDiff_const.add contMDiff_fst
  exact ((hF.comp (ht.prodMk contMDiff_snd)).sub
    (hF.comp (ht.prodMk contMDiff_const))).add contMDiff_const

@[simp] theorem centeredCurve_zero (F : ℝ × Circle → Plane) (t₀ : ℝ) (x₀ x : Circle) :
    centeredCurve F t₀ x₀ (0, x) = F (t₀, x) := by
  simp [centeredCurve]

variable {F : ℝ × Circle → Plane} {t₀ : ℝ} {x₀ : Circle}

/-- Actual global source-time interpolation. Parameters are (lambda, event time). -/
def endpointTime (h : OrdinaryCusp (angularMovie F t₀ x₀)) (δ : ℝ)
    (w : SourceWindow) (q : (ℝ × ℝ) × Circle) : ℝ :=
  t₀ + timeScale h * (δ^2 * (q.1.2 * (1 - q.1.1 + q.1.1 * timeCutoff w q.2)))

/-- Actual global Circle curve, with precisely the SAME time in both terms. -/
def curve (h : OrdinaryCusp (angularMovie F t₀ x₀)) (δ : ℝ)
    (w : SourceWindow) (q : (ℝ × ℝ) × Circle) : Plane :=
  F (endpointTime h δ w q, q.2) - F (endpointTime h δ w q, x₀) + F (t₀, x₀)

theorem endpointTime_contMDiff (h : OrdinaryCusp (angularMovie F t₀ x₀)) (δ : ℝ)
    (w : SourceWindow) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ (endpointTime h δ w) := by
  have hl : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × ℝ) × Circle => q.1.1) :=
    contDiff_fst.contMDiff.comp contMDiff_fst
  have ht : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × ℝ) × Circle => q.1.2) :=
    contDiff_snd.contMDiff.comp contMDiff_fst
  have hθ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × ℝ) × Circle => timeCutoff w q.2) :=
    (timeCutoff_contMDiff w).comp contMDiff_snd
  exact contMDiff_const.add (contMDiff_const.mul
    (contMDiff_const.mul (ht.mul ((contMDiff_const.sub hl).add (hl.mul hθ)))))

theorem curve_contMDiff (h : OrdinaryCusp (angularMovie F t₀ x₀)) (δ : ℝ)
    (w : SourceWindow)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ (curve h δ w) :=
  ((hF.comp ((endpointTime_contMDiff h δ w).prodMk contMDiff_snd)).sub
    (hF.comp ((endpointTime_contMDiff h δ w).prodMk contMDiff_const))).add contMDiff_const

/-- Lambda zero is the actual original endpoint with one uniform plane translation. -/
theorem curve_lambda_zero (h : OrdinaryCusp (angularMovie F t₀ x₀)) (δ τ : ℝ)
    (w : SourceWindow) (x : Circle) :
    curve h δ w ((0, τ), x) = centeredCurve F t₀ x₀ (timeScale h * (δ^2 * τ), x) := by
  simp only [curve, endpointTime, sub_zero, zero_mul, add_zero, mul_one, centeredCurve]

theorem curve_lambda_zero_translation (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ τ : ℝ) (w : SourceWindow) (x : Circle) :
    curve h δ w ((0, τ), x) = F (t₀ + timeScale h * (δ^2 * τ), x) +
      (F (t₀, x₀) - F (t₀ + timeScale h * (δ^2 * τ), x₀)) := by
  rw [curve_lambda_zero, centeredCurve]
  abel

/-- Lambda one is exactly the previously constructed actual localized movie. -/
theorem curve_lambda_one (h : OrdinaryCusp (angularMovie F t₀ x₀)) (δ τ : ℝ)
    (w : SourceWindow) (x : Circle) :
    curve h δ w ((1, τ), x) = CuspPhysicalGluing.localizedCurve h δ w (τ, x) := by
  simp only [curve, endpointTime, CuspPhysicalGluing.localizedCurve,
    localizedTime, sub_self, zero_add, one_mul]

/-- Exact normalized chart expression at every point in the actual window. -/
theorem curve_chart (h : OrdinaryCusp (angularMovie F t₀ x₀)) (δ : ℝ)
    (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u))
    (l τ u : ℝ) (hu : u ∈ w.chart.source) :
    curve h δ w ((l, τ), w.chart u) =
      planeChart h δ hδ (CuspEndpointLocalization.homotopy (normalizedFamily h) (δ, l, τ, u)) := by
  simp only [curve, endpointTime]
  rw [timeCutoff_chart w u hu, he u]
  simpa only [CuspEndpointLocalization.homotopy, CuspEndpointLocalization.timeFactor,
    normalizedWeightedFamily] using
    (planeChart_weighted h δ (τ * (1-l+l*cutoff u)) u hδ).symm

/-- The actual weighted core is unchanged throughout the endpoint homotopy. -/
theorem curve_core (h : OrdinaryCusp (angularMovie F t₀ x₀)) (δ : ℝ)
    (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u))
    (l τ u : ℝ) (hu : |u| ≤ 1) :
    curve h δ w ((l, τ), w.chart u) = centeredCurve F t₀ x₀
      (timeScale h * (δ^2 * τ), w.chart u) := by
  have hs : u ∈ w.chart.source := by
    rw [w.source_eq]
    exact ⟨by linarith [(abs_le.mp hu).1], by linarith [(abs_le.mp hu).2]⟩
  rw [curve_chart h δ hδ w he l τ u hs, CuspEndpointLocalization.homotopy_core _ _ _ _ _ hu]
  change planeChart h δ hδ (normalizedWeightedFamily h (δ, τ, u)) = _
  rw [planeChart_weighted h δ τ u hδ, he u]
  rfl

/-- Explicit compact source set supporting the actual time cutoff. -/
def thetaCore (w : SourceWindow) : Set Circle := w.chart '' Icc (-(3/2) : ℝ) (3/2)

theorem thetaCore_isCompact (w : SourceWindow) : IsCompact (thetaCore w) := by
  apply isCompact_Icc.image_of_continuousOn
  exact w.chart.continuousOn.mono (by
    intro u hu
    rw [w.source_eq]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)

theorem timeCutoff_off_thetaCore (w : SourceWindow) (x : Circle) (hx : x ∉ thetaCore w) :
    timeCutoff w x = 0 := by
  by_cases ht : x ∈ w.chart.target
  · have hu : 3/2 ≤ |w.chart.symm x| := by
      by_contra hn
      exact hx ⟨w.chart.symm x, abs_le.mp (le_of_lt (lt_of_not_ge hn)), w.chart.right_inv ht⟩
    simp only [timeCutoff, windowExtend, ite_eq_left ht, cutoff_zero hu]
  · simp only [timeCutoff, windowExtend, ite_eq_right ht]

/-- The ONE common centered-time exterior offset. -/
def outsideTime (h : OrdinaryCusp (angularMovie F t₀ x₀)) (δ l τ : ℝ) : ℝ :=
  timeScale h * (δ^2 * (τ * (1-l)))

/-- Globally outside cutoff support the source-dependent movie is exactly
one common centered-time slice, with no point-dependent exterior time. -/
theorem curve_off_thetaCore (h : OrdinaryCusp (angularMovie F t₀ x₀)) (δ : ℝ)
    (w : SourceWindow) (l τ : ℝ) (x : Circle) (hx : x ∉ thetaCore w) :
    curve h δ w ((l, τ), x) = centeredCurve F t₀ x₀ (outsideTime h δ l τ, x) := by
  simp only [curve, endpointTime, timeCutoff_off_thetaCore w x hx,
    mul_zero, add_zero, centeredCurve, outsideTime]

theorem curve_outer_chart (h : OrdinaryCusp (angularMovie F t₀ x₀)) (δ : ℝ)
    (w : SourceWindow) (l τ u : ℝ) (hu : u ∈ w.chart.source) (hb : 3/2 ≤ |u|) :
    curve h δ w ((l, τ), w.chart u) =
      centeredCurve F t₀ x₀ (outsideTime h δ l τ, w.chart u) := by
  simp only [curve, endpointTime, timeCutoff_chart w u hu, cutoff_zero hb,
    mul_zero, add_zero, centeredCurve, outsideTime]

/-- The actual event center is fixed throughout the global endpoint homotopy. -/
theorem curve_event_center (h : OrdinaryCusp (angularMovie F t₀ x₀)) (δ : ℝ)
    (w : SourceWindow) (l τ : ℝ) : curve h δ w ((l, τ), x₀) = F (t₀, x₀) := by
  simp only [curve, sub_self, zero_add]

/-- Actual real-time stationary endpoint bridge, retaining event time as a
separate parameter. Its endpoints are the original translated and localized curves. -/
def stationaryCurve (h : OrdinaryCusp (angularMovie F t₀ x₀)) (δ : ℝ)
    (w : SourceWindow) (q : (ℝ × ℝ) × Circle) : Plane :=
  curve h δ w ((Real.smoothTransition q.1.1, q.1.2), q.2)

theorem stationaryCurve_contMDiff (h : OrdinaryCusp (angularMovie F t₀ x₀)) (δ : ℝ)
    (w : SourceWindow)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ (stationaryCurve h δ w) := by
  have ht : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × ℝ) × Circle => q.1.1) :=
    contDiff_fst.contMDiff.comp contMDiff_fst
  have hτ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × ℝ) × Circle => q.1.2) :=
    contDiff_snd.contMDiff.comp contMDiff_fst
  exact (curve_contMDiff h δ w hF).comp
    (((Real.smoothTransition.contDiff.contMDiff.comp ht).prodMk_space hτ).prodMk contMDiff_snd)

theorem stationaryCurve_left (h : OrdinaryCusp (angularMovie F t₀ x₀)) (δ : ℝ)
    (w : SourceWindow) (t τ : ℝ) (x : Circle) (ht : t ≤ 0) :
    stationaryCurve h δ w ((t, τ), x) =
      centeredCurve F t₀ x₀ (timeScale h * (δ^2 * τ), x) := by
  rw [stationaryCurve, Real.smoothTransition.zero_of_nonpos ht, curve_lambda_zero]

theorem stationaryCurve_right (h : OrdinaryCusp (angularMovie F t₀ x₀)) (δ : ℝ)
    (w : SourceWindow) (t τ : ℝ) (x : Circle) (ht : 1 ≤ t) :
    stationaryCurve h δ w ((t, τ), x) = CuspPhysicalGluing.localizedCurve h δ w (τ, x) := by
  rw [stationaryCurve, Real.smoothTransition.one_of_one_le ht, curve_lambda_one]

theorem stationaryCurve_chart (h : OrdinaryCusp (angularMovie F t₀ x₀)) (δ : ℝ)
    (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u))
    (t τ u : ℝ) (hu : u ∈ w.chart.source) :
    stationaryCurve h δ w ((t, τ), w.chart u) =
      planeChart h δ hδ (CuspEndpointLocalization.stationary (normalizedFamily h) (δ, t, τ, u)) := by
  rw [stationaryCurve, curve_chart h δ hδ w he (Real.smoothTransition t) τ u hu]
  rfl

section FrozenHeight

/-- Actual spatial movie with the central height kept literally fixed while
the centered planar slice moves in one common actual time. -/
def frozenHeightMovie (H : ℝ × Circle → PlanarLift.Space) (t₀ : ℝ) (x₀ : Circle)
    (q : ℝ × Circle) : PlanarLift.Space :=
  PlanarLift.lift
    (fun x => centeredCurve (fun p => PlanarLift.projection (H p)) t₀ x₀ (q.1, x))
    (fun x => H (t₀, x) 2) q.2

@[simp] theorem frozenHeightMovie_projection (H : ℝ × Circle → PlanarLift.Space)
    (t₀ : ℝ) (x₀ : Circle) (q : ℝ × Circle) :
    PlanarLift.projection (frozenHeightMovie H t₀ x₀ q) =
      centeredCurve (fun p => PlanarLift.projection (H p)) t₀ x₀ q :=
  PlanarLift.projection_lift _ _ _

@[simp] theorem frozenHeightMovie_height (H : ℝ × Circle → PlanarLift.Space)
    (t₀ : ℝ) (x₀ : Circle) (q : ℝ × Circle) :
    frozenHeightMovie H t₀ x₀ q 2 = H (t₀, q.2) 2 := rfl

theorem frozenHeightMovie_contMDiff (H : ℝ × Circle → PlanarLift.Space) (t₀ : ℝ) (x₀ : Circle)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, PlanarLift.Space) ∞ H) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, PlanarLift.Space) ∞ (frozenHeightMovie H t₀ x₀) := by
  have hplane := centeredCurve_contMDiff t₀ x₀ (PlanarLift.projection.contMDiff.comp hH)
  have hheight : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × Circle => H (t₀, q.2) 2) :=
    ((contMDiff_pi_space.mp hH) 2).comp (contMDiff_const.prodMk contMDiff_snd)
  apply contMDiff_pi_space.mpr
  intro i
  fin_cases i
  · exact (contMDiff_pi_space.mp hplane) 0
  · exact (contMDiff_pi_space.mp hplane) 1
  · exact hheight

/-- The central spatial slice is exactly the original central movie slice. -/
@[simp] theorem frozenHeightMovie_zero (H : ℝ × Circle → PlanarLift.Space)
    (t₀ : ℝ) (x₀ x : Circle) : frozenHeightMovie H t₀ x₀ (0, x) = H (t₀, x) := by
  simp only [frozenHeightMovie, centeredCurve_zero]
  ext i
  fin_cases i <;> rfl

/-- Genuine central smooth embedding and actual joint smoothness alone imply
that the explicitly constructed frozen-height movie is embedded at all small times. -/
theorem exists_frozenHeight_embedding_radius (H : ℝ × Circle → PlanarLift.Space)
    (t₀ : ℝ) (x₀ : Circle)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, PlanarLift.Space) ∞ H)
    (hbase : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, PlanarLift.Space) ∞ (fun x => H (t₀, x))) :
    ∃ r : ℝ, 0 < r ∧ ∀ t, |t| < r →
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, PlanarLift.Space) ∞
        (fun x => frozenHeightMovie H t₀ x₀ (t, x)) := by
  have hb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, PlanarLift.Space) ∞
      (fun x => frozenHeightMovie H t₀ x₀ (0, x)) := by
    simpa only [frozenHeightMovie_zero] using hbase
  obtain ⟨r, hr, he⟩ := exists_pos_radius_isSmoothEmbedding_circle
    (frozenHeightMovie_contMDiff H t₀ x₀ hH) hb
  exact ⟨r, hr, fun t ht => he t (by simpa using ht)⟩

/-- The literal fixed central height separates every actual double pair of
all small centered planar slices. This avoids assumed finite-label transport. -/
theorem exists_centered_fixed_height_separation (H : ℝ × Circle → PlanarLift.Space)
    (t₀ : ℝ) (x₀ : Circle)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, PlanarLift.Space) ∞ H)
    (hbase : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, PlanarLift.Space) ∞ (fun x => H (t₀, x))) :
    ∃ r : ℝ, 0 < r ∧ ∀ t, |t| < r → ∀ x y : Circle,
      x ≠ y → centeredCurve (fun p => PlanarLift.projection (H p)) t₀ x₀ (t, x) =
        centeredCurve (fun p => PlanarLift.projection (H p)) t₀ x₀ (t, y) →
          H (t₀, x) 2 ≠ H (t₀, y) 2 := by
  obtain ⟨r, hr, he⟩ := exists_frozenHeight_embedding_radius H t₀ x₀ hH hbase
  refine ⟨r, hr, ?_⟩
  intro t ht x y hne hp hh
  apply hne
  apply (he t ht).isEmbedding.injective
  change frozenHeightMovie H t₀ x₀ (t, x) = frozenHeightMovie H t₀ x₀ (t, y)
  ext i
  fin_cases i
  · exact congrFun hp 0
  · exact congrFun hp 1
  · exact hh

end FrozenHeight

end KnotHolonomy.Unknotting.DiagramEquivalence.CuspEndpointPhysical

