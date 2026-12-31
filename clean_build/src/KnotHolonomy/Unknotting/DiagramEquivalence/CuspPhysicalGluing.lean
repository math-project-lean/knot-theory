import KnotHolonomy.Unknotting.DiagramEquivalence.CuspNormalization
import KnotHolonomy.Unknotting.DiagramEquivalence.CuspTimeLocalization
import KnotHolonomy.Unknotting.DiagramEquivalence.TripleSourceArcs

/-!
# Actual physical gluing of the localized cusp interpolation

The construction starts with an actual smooth Circle movie and actual ordinary
cusp jets. It produces curves, coordinates and smoothness, without assuming
that the resulting curves are Diagrams or already equivalent.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.CuspPhysicalGluing

open Reidemeister CuspNormalization CuspBlowup LocalMoveCollars CuspTimeLocalization
attribute [local instance] Classical.propDecidable

/-- A larger actual source window leaves room for the annular transition. -/
structure SourceWindow where
  chart : OpenPartialHomeomorph ℝ Circle
  source_eq : chart.source = Ioo (-30 : ℝ) 30
  smooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ chart chart.source
  inverse_smooth : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ chart.symm chart.target

/-- The literal inner source arc required by the fixed move generator. -/
def SourceWindow.innerArc (w : SourceWindow) : SourceArc where
  chart := w.chart.restrOpen (Ioo (-10 : ℝ) 10) isOpen_Ioo
  source_eq := by
    ext u
    change (u ∈ w.chart.source ∧ u ∈ Ioo (-10 : ℝ) 10) ↔ u ∈ Ioo (-10 : ℝ) 10
    rw [w.source_eq]
    constructor
    · exact And.right
    · intro hu
      exact ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, hu⟩
  smooth := w.smooth.mono inter_subset_left
  inverse_smooth := w.inverse_smooth.mono inter_subset_left

@[simp] theorem SourceWindow.innerArc_apply (w : SourceWindow) (u : ℝ) :
    w.innerArc.chart u = w.chart u := rfl

/-- Scale and restrict a genuine angular chart to the larger literal window. -/
def scaledWindow (c : OpenPartialHomeomorph ℝ Circle)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ c c.source)
    (hci : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ c.symm c.target)
    (δ : ℝ) (hδ : 0 < δ)
    (hin : ∀ u ∈ Ioo (-30 : ℝ) 30, δ * u ∈ c.source) : SourceWindow := by
  let d := (TripleSourceArcs.sourceDilation δ (ne_of_gt hδ)).toHomeomorph.toOpenPartialHomeomorph.trans c
  let a := d.restrOpen (Ioo (-30 : ℝ) 30) isOpen_Ioo
  have hs : a.source = Ioo (-30 : ℝ) 30 := by
    ext u
    change (u ∈ d.source ∧ u ∈ Ioo (-30 : ℝ) 30) ↔ u ∈ Ioo (-30 : ℝ) 30
    exact ⟨And.right, fun hu => ⟨⟨mem_univ _, hin u hu⟩, hu⟩⟩
  have hd : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ d d.source :=
    hc.comp ((contDiff_const.mul contDiff_id).contMDiff.contMDiffOn.mono inter_subset_left)
      inter_subset_right
  have hdi : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ d.symm d.target :=
    (contDiff_id.div_const δ).contMDiff.comp_contMDiffOn (hci.mono inter_subset_left)
  exact ⟨a, hs, hd.mono inter_subset_left, hdi.mono inter_subset_left⟩

/-- Actual large angular windows exist uniformly for all sufficiently small
positive physical scales. No source chart is an existence hypothesis. -/
theorem exists_angular_windows (x₀ : Circle) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, 0 < δ → δ < r →
      ∃ w : SourceWindow, ∀ u, w.chart u = x₀ * Circle.exp (δ * u) := by
  obtain ⟨c, hc0, _, he, hc, hci⟩ := TripleSourceArcs.exists_angular_chart x₀
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (c.open_source.mem_nhds hc0)
  refine ⟨ε / 40, by positivity, ?_⟩
  intro δ hδ hsmall
  have hin : ∀ u ∈ Ioo (-30 : ℝ) 30, δ * u ∈ c.source := by
    intro u hu
    apply hb
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hδ]
    have hu' : |u| < 30 := abs_lt.mpr hu
    have hh := mul_lt_mul_of_pos_left hu' hδ
    linarith
  refine ⟨scaledWindow c hc hci δ hδ hin, ?_⟩
  intro u
  change c (δ * u) = _
  exact he _

/-- Fixed compact source collar, strictly inside the actual window. -/
def windowCore (w : SourceWindow) : Set Circle := w.chart '' Icc (-20 : ℝ) 20

theorem windowCore_isCompact (w : SourceWindow) : IsCompact (windowCore w) := by
  apply isCompact_Icc.image_of_continuousOn
  exact w.chart.continuousOn.mono (by
    intro u hu
    rw [w.source_eq]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)

theorem windowCore_subset_target (w : SourceWindow) : windowCore w ⊆ w.chart.target := by
  rintro x ⟨u, hu, rfl⟩
  apply w.chart.map_source
  rw [w.source_eq]
  exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

section Extension
variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Literal zero extension of a local source correction. -/
def windowExtend (w : SourceWindow) (f : P × ℝ → E) (q : P × Circle) : E :=
  if q.2 ∈ w.chart.target then f (q.1, w.chart.symm q.2) else 0

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℝ E] in
theorem windowExtend_chart (w : SourceWindow) (f : P × ℝ → E)
    (p : P) (u : ℝ) (hu : u ∈ w.chart.source) :
    windowExtend w f (p, w.chart u) = f (p, u) := by
  simp only [windowExtend, ite_eq_left (w.chart.map_source hu), w.chart.left_inv hu]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℝ E] in
theorem windowExtend_off_core (w : SourceWindow) (f : P × ℝ → E)
    (hz : ∀ p u, 20 ≤ |u| → f (p, u) = 0)
    (p : P) (x : Circle) (hx : x ∉ windowCore w) : windowExtend w f (p, x) = 0 := by
  by_cases ht : x ∈ w.chart.target
  · have hu : 20 ≤ |w.chart.symm x| := by
      by_contra hn
      exact hx ⟨w.chart.symm x, abs_le.mp (le_of_lt (lt_of_not_ge hn)), w.chart.right_inv ht⟩
    simp only [windowExtend, ite_eq_left ht, hz _ _ hu]
  · simp only [windowExtend, ite_eq_right ht]

/-- Boundary smoothness is proved from the compact source collar and local
identity with zero on its open complement. -/
theorem windowExtend_contMDiff (w : SourceWindow) (f : P × ℝ → E)
    (hf : ContDiff ℝ ∞ f) (hz : ∀ p u, 20 ≤ |u| → f (p, u) = 0) :
    ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, E) ∞ (windowExtend w f) := by
  intro q
  by_cases ht : q.2 ∈ w.chart.target
  · have hi : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ w.chart.symm q.2 :=
      (w.inverse_smooth q.2 ht).contMDiffAt (w.chart.open_target.mem_nhds ht)
    have hp : ContMDiffAt (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, P × ℝ) ∞
        (fun p : P × Circle => (p.1, w.chart.symm p.2)) q :=
      contMDiffAt_fst.prodMk_space (hi.comp q contMDiffAt_snd)
    apply (hf.contMDiff.contMDiffAt.comp q hp).congr_of_eventuallyEq
    filter_upwards [(w.chart.open_target.preimage continuous_snd).mem_nhds ht] with p hp
    exact ite_eq_left hp
  · have hc : q.2 ∉ windowCore w := fun hx => ht (windowCore_subset_target w hx)
    apply contMDiffAt_const.congr_of_eventuallyEq
    filter_upwards [((windowCore_isCompact w).isClosed.isOpen_compl.preimage
      continuous_snd).mem_nhds hc] with p hp
    exact windowExtend_off_core w f hz p.1 p.2 hp
end Extension

/-- Actual ordinary-cusp source family derived from the given Circle movie. -/
def angularMovie (F : ℝ × Circle → Plane) (t₀ : ℝ) (x₀ : Circle) (p : ℝ × ℝ) : Plane :=
  F (t₀ + p.1, x₀ * Circle.exp p.2)

theorem angularMovie_contDiff (F : ℝ × Circle → Plane) (t₀ : ℝ) (x₀ : Circle)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F) :
    ContDiff ℝ ∞ (angularMovie F t₀ x₀) :=
  by
    have ht : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × ℝ => t₀ + p.1) :=
      (contDiff_const.add contDiff_fst).contMDiff
    have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 1) ∞
        (fun p : ℝ × ℝ => x₀ * Circle.exp p.2) :=
      contMDiff_const.mul (contMDiff_circleExp.comp contDiff_snd.contMDiff)
    exact (hF.comp (ht.prodMk hs)).contDiff

/-- Actual anisotropic physical coordinate scaling. -/
def planeScale (δ : ℝ) (y : Plane) : Plane := ![δ^2 * y 0, δ^3 * y 1]

def planeUnscale (δ : ℝ) (y : Plane) : Plane := ![y 0 / δ^2, y 1 / δ^3]

theorem planeScale_contDiff (δ : ℝ) : ContDiff ℝ ∞ (planeScale δ) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_const.mul (contDiff_apply ℝ ℝ 0)
  · exact contDiff_const.mul (contDiff_apply ℝ ℝ 1)

theorem planeUnscale_contDiff (δ : ℝ) : ContDiff ℝ ∞ (planeUnscale δ) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (contDiff_apply ℝ ℝ 0).div_const _
  · exact (contDiff_apply ℝ ℝ 1).div_const _

variable {F : ℝ × Circle → Plane} {t₀ : ℝ} {x₀ : Circle}

/-- A global actual smooth physical plane coordinate equivalence. -/
def planeChart (h : OrdinaryCusp (angularMovie F t₀ x₀)) (δ : ℝ) (hδ : δ ≠ 0) :
    Plane ≃ₘ[ℝ] Plane where
  toFun y := F (t₀, x₀) + (spaceChange h).symm (planeScale δ y)
  invFun y := planeUnscale δ (spaceChange h (y - F (t₀, x₀)))
  left_inv y := by
    simp only [add_sub_cancel_left, ContinuousLinearEquiv.apply_symm_apply]
    funext i
    fin_cases i <;> simp [planeScale, planeUnscale, hδ]
  right_inv y := by
    have hh : planeScale δ (planeUnscale δ (spaceChange h (y - F (t₀, x₀)))) =
        spaceChange h (y - F (t₀, x₀)) := by
      funext i
      fin_cases i <;> simp [planeScale, planeUnscale] <;>
        exact mul_div_cancel₀ _ (pow_ne_zero _ hδ)
    change F (t₀, x₀) + (spaceChange h).symm (planeScale δ (planeUnscale δ
      (spaceChange h (y - F (t₀, x₀))))) = y
    rw [hh, ContinuousLinearEquiv.symm_apply_apply]
    abel
  contMDiff_toFun := (contDiff_const.add ((spaceChange h).symm.contDiff.comp
    (planeScale_contDiff δ))).contMDiff
  contMDiff_invFun := ((planeUnscale_contDiff δ).comp ((spaceChange h).contDiff.comp
    (contDiff_id.sub contDiff_const))).contMDiff

/-- Undoing the actual weighted quotient gives the centered physical movie,
with the center evaluated at precisely the same movie time. -/
theorem planeChart_weighted (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ τ u : ℝ) (hδ : δ ≠ 0) :
    planeChart h δ hδ (normalizedWeightedFamily h (δ, τ, u)) =
      F (t₀ + timeScale h * (δ^2 * τ), x₀ * Circle.exp (δ*u)) -
        F (t₀ + timeScale h * (δ^2 * τ), x₀) + F (t₀, x₀) := by
  rw [normalizedWeightedFamily_division h δ τ u hδ]
  change F (t₀, x₀) + (spaceChange h).symm (planeScale δ _) = _
  have he : planeScale δ
      ![(spaceChange h (angularMovie F t₀ x₀ (timeScale h * (δ^2 * τ), δ*u)) 0 -
          spaceChange h (angularMovie F t₀ x₀ (timeScale h * (δ^2 * τ), 0)) 0) / δ^2,
        (spaceChange h (angularMovie F t₀ x₀ (timeScale h * (δ^2 * τ), δ*u)) 1 -
          spaceChange h (angularMovie F t₀ x₀ (timeScale h * (δ^2 * τ), 0)) 1) / δ^3] =
      spaceChange h (angularMovie F t₀ x₀ (timeScale h * (δ^2 * τ), δ*u) -
        angularMovie F t₀ x₀ (timeScale h * (δ^2 * τ), 0)) := by
    rw [map_sub]
    funext i
    fin_cases i <;> simp [planeScale] <;> exact mul_div_cancel₀ _ (pow_ne_zero _ hδ)
  rw [he, ContinuousLinearEquiv.symm_apply_apply]
  simp only [angularMovie, Circle.exp_zero, mul_one]
  abel

/-- The physical affine chart respects the actual annular interpolation. -/
theorem planeChart_affine (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (y z : Plane) (a : ℝ) :
    planeChart h δ hδ (y + a • (z - y)) =
      planeChart h δ hδ y + a • (planeChart h δ hδ z - planeChart h δ hδ y) := by
  have hs : planeScale δ (y + a • (z - y)) =
      planeScale δ y + a • (planeScale δ z - planeScale δ y) := by
    funext i
    fin_cases i <;> simp [planeScale, Pi.smul_apply, smul_eq_mul] <;> ring
  change F (t₀, x₀) + (spaceChange h).symm (planeScale δ (y + a • (z - y))) =
    (F (t₀, x₀) + (spaceChange h).symm (planeScale δ y)) +
      a • ((F (t₀, x₀) + (spaceChange h).symm (planeScale δ z)) -
        (F (t₀, x₀) + (spaceChange h).symm (planeScale δ y)))
  rw [hs, map_add, map_smul, map_sub]
  have hc : (F (t₀, x₀) + (spaceChange h).symm (planeScale δ z)) -
      (F (t₀, x₀) + (spaceChange h).symm (planeScale δ y)) =
      (spaceChange h).symm (planeScale δ z) - (spaceChange h).symm (planeScale δ y) := by abel
  rw [hc]
  abel

/-- Actual globally defined source-time cutoff. -/
def timeCutoff (w : SourceWindow) (x : Circle) : ℝ :=
  windowExtend w (fun q : ℝ × ℝ => cutoff q.2) (0, x)

theorem timeCutoff_contMDiff (w : SourceWindow) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (timeCutoff w) := by
  have hz : ∀ p u : ℝ, 20 ≤ |u| → cutoff u = 0 :=
    fun _ _ hu => cutoff_zero (by linarith)
  exact (windowExtend_contMDiff w _ (cutoff_smooth.comp contDiff_snd) hz).comp
    (contMDiff_const.prodMk contMDiff_id)

theorem timeCutoff_chart (w : SourceWindow) (u : ℝ) (hu : u ∈ w.chart.source) :
    timeCutoff w (w.chart u) = cutoff u := windowExtend_chart w _ 0 u hu

/-- The actual localized time, used identically in the movie and its center. -/
def localizedTime (h : OrdinaryCusp (angularMovie F t₀ x₀)) (δ : ℝ)
    (w : SourceWindow) (q : ℝ × Circle) : ℝ :=
  t₀ + timeScale h * (δ^2 * (q.1 * timeCutoff w q.2))

/-- Actual globally defined localized Circle movie, without a curve hypothesis. -/
def localizedCurve (h : OrdinaryCusp (angularMovie F t₀ x₀)) (δ : ℝ)
    (w : SourceWindow) (q : ℝ × Circle) : Plane :=
  F (localizedTime h δ w q, q.2) - F (localizedTime h δ w q, x₀) + F (t₀, x₀)

theorem localizedTime_contMDiff (h : OrdinaryCusp (angularMovie F t₀ x₀)) (δ : ℝ)
    (w : SourceWindow) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ (localizedTime h δ w) :=
  contMDiff_const.add (contMDiff_const.mul (contMDiff_const.mul
    (contMDiff_fst.mul ((timeCutoff_contMDiff w).comp contMDiff_snd))))

theorem localizedCurve_contMDiff (h : OrdinaryCusp (angularMovie F t₀ x₀)) (δ : ℝ)
    (w : SourceWindow) (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ (localizedCurve h δ w) :=
  ((hF.comp ((localizedTime_contMDiff h δ w).prodMk contMDiff_snd)).sub
    (hF.comp ((localizedTime_contMDiff h δ w).prodMk contMDiff_const))).add contMDiff_const

/-- Exact agreement with the localized weighted coordinates at actual source points. -/
theorem localizedCurve_chart (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u))
    (τ u : ℝ) (hu : u ∈ w.chart.source) :
    localizedCurve h δ w (τ, w.chart u) =
      planeChart h δ hδ (localized (normalizedFamily h) (δ, τ, u)) := by
  simp only [localizedCurve, localizedTime]
  rw [timeCutoff_chart w u hu, he u]
  simpa only [localized, normalizedWeightedFamily] using
    (planeChart_weighted h δ (τ * cutoff u) u hδ).symm

/-- Actual annular correction, with support radius fifteen in source coordinates. -/
def annularCorrection (h : OrdinaryCusp (angularMovie F t₀ x₀)) (δ : ℝ) (hδ : δ ≠ 0)
    (q : ℝ × ℝ) : Plane :=
  cutoff (q.2/10) •
    (planeChart h δ hδ (collaredCusp (normalizedFamily h) (δ, q.1, q.2)) -
      planeChart h δ hδ (localized (normalizedFamily h) (δ, q.1, q.2)))

theorem annularCorrection_contDiff (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) : ContDiff ℝ ∞ (annularCorrection h δ hδ) := by
  have hq : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (δ, q.1, q.2)) :=
    contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)
  exact (cutoff_smooth.comp (contDiff_snd.div_const 10)).smul
    (((planeChart h δ hδ).contMDiff.contDiff.comp
      ((collaredCusp_contDiff (normalizedFamily_contDiff h)).comp hq)).sub
      ((planeChart h δ hδ).contMDiff.contDiff.comp
        ((localized_contDiff (normalizedFamily_contDiff h)).comp hq)))

theorem annularCorrection_zero (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (τ u : ℝ) (hu : 15 ≤ |u|) :
    annularCorrection h δ hδ (τ, u) = 0 := by
  have hz : cutoff (u/10) = 0 := cutoff_zero (by
    rw [abs_div]
    norm_num
    linarith)
  simp only [annularCorrection, hz, zero_smul]

/-- Explicit global physical interpolation. Parameters are (lambda, event time). -/
def curve (h : OrdinaryCusp (angularMovie F t₀ x₀)) (δ : ℝ) (hδ : δ ≠ 0)
    (w : SourceWindow) (q : (ℝ × ℝ) × Circle) : Plane :=
  localizedCurve h δ w (q.1.2, q.2) +
    q.1.1 • windowExtend w (annularCorrection h δ hδ) (q.1.2, q.2)

/-- Actual joint smoothness in lambda, event time and the whole source circle. -/
theorem curve_contMDiff (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ (curve h δ hδ w) := by
  have ht : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × ℝ) × Circle => q.1.2) :=
    contDiff_snd.contMDiff.comp contMDiff_fst
  have hl : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × ℝ) × Circle => q.1.1) :=
    contDiff_fst.contMDiff.comp contMDiff_fst
  have hp := ht.prodMk (contMDiff_snd (I := 𝓘(ℝ, ℝ × ℝ)))
  exact ((localizedCurve_contMDiff h δ w hF).comp hp).add
    (hl.smul ((windowExtend_contMDiff w _ (annularCorrection_contDiff h δ hδ)
      (fun τ u hu => annularCorrection_zero h δ hδ τ u (by linarith))).comp hp))

/-- Exact coordinate identity on the entire actual source window. -/
theorem curve_chart (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u))
    (l τ u : ℝ) (hu : u ∈ w.chart.source) :
    curve h δ hδ w ((l, τ), w.chart u) =
      planeChart h δ hδ (interpolation (normalizedFamily h) (δ, l, τ, u)) := by
  rw [curve, windowExtend_chart w _ τ u hu, localizedCurve_chart h δ hδ w he τ u hu]
  unfold annularCorrection interpolation
  rw [smul_smul]
  exact (planeChart_affine h δ hδ _ _ _).symm

/-- Lambda zero is the constructed actual source-time localized movie. -/
theorem curve_lambda_zero (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow) (τ : ℝ) (x : Circle) :
    curve h δ hδ w ((0, τ), x) = localizedCurve h δ w (τ, x) := by
  simp only [curve, zero_smul, add_zero]

/-- Lambda one gives the exact collared cusp on the literal inner SourceArc. -/
theorem curve_innerArc (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u))
    (τ u : ℝ) (hu : u ∈ Ioo (-10 : ℝ) 10) :
    curve h δ hδ w ((1, τ), w.innerArc.chart u) =
      planeChart h δ hδ (collaredCusp (normalizedFamily h) (δ, τ, u)) := by
  have hs : u ∈ w.chart.source := by
    rw [w.source_eq]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [w.innerArc_apply, curve_chart h δ hδ w he 1 τ u hs,
    interpolation_lambda_one _ _ _ _ (abs_le.mpr ⟨hu.1.le, hu.2.le⟩)]

/-- The actual cusp core is unchanged throughout annular interpolation. -/
theorem curve_core (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u))
    (l τ u : ℝ) (hu : |u| ≤ 1) :
    curve h δ hδ w ((l, τ), w.chart u) =
      F (t₀ + timeScale h * (δ^2 * τ), x₀ * Circle.exp (δ*u)) -
        F (t₀ + timeScale h * (δ^2 * τ), x₀) + F (t₀, x₀) := by
  have hs : u ∈ w.chart.source := by
    rw [w.source_eq]
    exact ⟨by linarith [(abs_le.mp hu).1], by linarith [(abs_le.mp hu).2]⟩
  rw [curve_chart h δ hδ w he l τ u hs, interpolation_core _ _ _ _ _ hu]
  exact planeChart_weighted h δ τ u hδ

/-- The whole actual exterior of the large chart remains the critical movie. -/
theorem curve_off_target (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow) (l τ : ℝ) (x : Circle)
    (hx : x ∉ w.chart.target) : curve h δ hδ w ((l, τ), x) = F (t₀, x) := by
  simp [curve, localizedCurve, localizedTime, timeCutoff, windowExtend, hx]

/-- On the actual chart the exterior |u|≥15 is the unchanged critical movie. -/
theorem curve_frozen_chart (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u))
    (l τ u : ℝ) (hu : u ∈ w.chart.source) (hb : 15 ≤ |u|) :
    curve h δ hδ w ((l, τ), w.chart u) = F (t₀, w.chart u) := by
  rw [curve_chart h δ hδ w he l τ u hu, interpolation_frozen_outer _ _ _ _ _ hb]
  change planeChart h δ hδ (normalizedWeightedFamily h (δ, 0, u)) = _
  rw [planeChart_weighted h δ 0 u hδ]
  simp only [mul_zero, add_zero, he u]
  abel

/-- The physical source collar is common to all event times. -/
theorem curve_common_chart_collar (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u))
    (l τ σ u : ℝ) (hu : u ∈ w.chart.source) (hb : 3/2 ≤ |u|) :
    curve h δ hδ w ((l, τ), w.chart u) = curve h δ hδ w ((l, σ), w.chart u) := by
  rw [curve_chart h δ hδ w he l τ u hu, curve_chart h δ hδ w he l σ u hu,
    interpolation_common_collar _ _ _ _ _ _ hb]

@[simp] theorem planeChart_apply (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (y : Plane) :
    planeChart h δ hδ y = F (t₀, x₀) + (spaceChange h).symm (planeScale δ y) := rfl

/-- Explicit compact source set containing every modified point. -/
def physicalCore (w : SourceWindow) : Set Circle := w.chart '' Icc (-15 : ℝ) 15

theorem physicalCore_isCompact (w : SourceWindow) : IsCompact (physicalCore w) := by
  apply isCompact_Icc.image_of_continuousOn
  exact w.chart.continuousOn.mono (by
    intro u hu
    rw [w.source_eq]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)

/-- Globally, every point outside the explicit compact physical source core
is unchanged from the critical movie, for all lambda and event times. -/
theorem curve_off_physicalCore (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u))
    (l τ : ℝ) (x : Circle) (hx : x ∉ physicalCore w) :
    curve h δ hδ w ((l, τ), x) = F (t₀, x) := by
  by_cases ht : x ∈ w.chart.target
  · let u := w.chart.symm x
    have hu : u ∈ w.chart.source := w.chart.map_target ht
    have hxu : w.chart u = x := w.chart.right_inv ht
    have hb : 15 ≤ |u| := by
      by_contra hn
      exact hx ⟨u, abs_le.mp (le_of_lt (lt_of_not_ge hn)), hxu⟩
    rw [← hxu]
    exact curve_frozen_chart h δ hδ w he l τ u hu hb
  · exact curve_off_target h δ hδ w l τ x ht

/-- The actual two event times have a common exterior outside the literal
inner SourceArc, even on the annular transition between radii ten and fifteen. -/
theorem curve_common_off_innerArc (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u))
    (l τ σ : ℝ) (x : Circle) (hx : x ∉ w.innerArc.chart.target) :
    curve h δ hδ w ((l, τ), x) = curve h δ hδ w ((l, σ), x) := by
  by_cases ht : x ∈ w.chart.target
  · let u := w.chart.symm x
    have hu : u ∈ w.chart.source := w.chart.map_target ht
    have hxu : w.chart u = x := w.chart.right_inv ht
    have hb : 10 ≤ |u| := by
      by_contra hn
      have hu10 : u ∈ w.innerArc.chart.source := by
        rw [w.innerArc.source_eq]
        exact abs_lt.mp (lt_of_not_ge hn)
      apply hx
      have hi := w.innerArc.chart.map_source hu10
      simpa only [w.innerArc_apply, hxu] using hi
    rw [← hxu]
    exact curve_common_chart_collar h δ hδ w he l τ σ u hu (by linarith)
  · rw [curve_off_target h δ hδ w l τ x ht, curve_off_target h δ hδ w l σ x ht]

/-- The physical center is fixed by the same-time center subtraction. -/
theorem curve_event_center (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (w : SourceWindow)
    (he : ∀ u, w.chart u = x₀ * Circle.exp (δ*u)) (l τ : ℝ) :
    curve h δ hδ w ((l, τ), x₀) = F (t₀, x₀) := by
  have hc := curve_core h δ hδ w he l τ 0 (by norm_num)
  simpa only [he 0, mul_zero, Circle.exp_zero, mul_one, sub_self, zero_add] using hc

/-- Actual smooth physical gluing exists at every sufficiently small positive
scale, starting only from the actual Circle movie and its ordinary cusp jets.
The conclusion constructs curves and exact coordinates; no Diagram geometry,
separation, over assignment, or free equivalence is an input. -/
theorem exists_physical_gluing (F : ℝ × Circle → Plane) (t₀ : ℝ) (x₀ : Circle)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (h : OrdinaryCusp (angularMovie F t₀ x₀)) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, ∀ hδ : 0 < δ, δ < r → ∃ w : SourceWindow,
      (∀ u, w.chart u = x₀ * Circle.exp (δ*u)) ∧
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞
        (curve h δ (ne_of_gt hδ) w) ∧
      (∀ τ u, u ∈ Ioo (-10 : ℝ) 10 →
        curve h δ (ne_of_gt hδ) w ((1, τ), w.innerArc.chart u) =
          planeChart h δ (ne_of_gt hδ) (collaredCusp (normalizedFamily h) (δ, τ, u))) ∧
      (∀ l τ x, x ∉ physicalCore w →
        curve h δ (ne_of_gt hδ) w ((l, τ), x) = F (t₀, x)) ∧
      (∀ l τ σ x, x ∉ w.innerArc.chart.target →
        curve h δ (ne_of_gt hδ) w ((l, τ), x) =
          curve h δ (ne_of_gt hδ) w ((l, σ), x)) := by
  obtain ⟨r, hr, hw⟩ := exists_angular_windows x₀
  refine ⟨r, hr, ?_⟩
  intro δ hδ hs
  obtain ⟨w, he⟩ := hw δ hδ hs
  exact ⟨w, he, curve_contMDiff h δ (ne_of_gt hδ) w hF,
    curve_innerArc h δ (ne_of_gt hδ) w he,
    curve_off_physicalCore h δ (ne_of_gt hδ) w he,
    curve_common_off_innerArc h δ (ne_of_gt hδ) w he⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.CuspPhysicalGluing





