import KnotHolonomy.Unknotting.DiagramEquivalence.CuspEndpointPhysical
import KnotHolonomy.Unknotting.DiagramEquivalence.CuspCollisionCapture

/-!
# Actual global collision capture for the original-to-localized RI bridge

The exterior is one moving centered slice, not the fixed critical slice.
Uniform actual fibre isolation in its normalized time parameter and the
nonzero-time radial bound capture every collision involving the physical
fifteen-radius source core inside the actual twenty-radius window.
No capture, global Diagram, or template attachment is assumed.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.CuspEndpointCapture
open Reidemeister CuspNormalization CuspBlowup CuspPhysicalGluing
open CuspCollisionCapture CuspRadialSeparation

variable {F : ℝ × Circle → Plane} {t₀ : ℝ} {x₀ : Circle}

/-- The actual physical endpoint formula extends smoothly to collapsed scale
zero, without asserting a scale-zero coordinate diffeomorphism. -/
def physicalHomotopy (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (q : ℝ × (ℝ × (ℝ × ℝ))) : Plane :=
  F (t₀, x₀) + (spaceChange h).symm
    ![q.1^2 * CuspEndpointLocalization.homotopy (normalizedFamily h) q 0,
      q.1^3 * CuspEndpointLocalization.homotopy (normalizedFamily h) q 1]

theorem physicalHomotopy_contDiff (h : OrdinaryCusp (angularMovie F t₀ x₀)) :
    ContDiff ℝ ∞ (physicalHomotopy h) := by
  apply contDiff_const.add
  apply (spaceChange h).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (contDiff_fst.pow 2).mul ((contDiff_apply ℝ ℝ 0).comp
      (CuspEndpointLocalization.homotopy_contDiff (normalizedFamily_contDiff h)))
  · exact (contDiff_fst.pow 3).mul ((contDiff_apply ℝ ℝ 1).comp
      (CuspEndpointLocalization.homotopy_contDiff (normalizedFamily_contDiff h)))

@[simp] theorem physicalHomotopy_zero (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (l τ u : ℝ) : physicalHomotopy h (0, l, τ, u) = F (t₀, x₀) := by
  simp [physicalHomotopy]

theorem physicalHomotopy_eq_planeChart (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ l τ u : ℝ) (hδ : δ ≠ 0) :
    physicalHomotopy h (δ, l, τ, u) = planeChart h δ hδ
      (CuspEndpointLocalization.homotopy (normalizedFamily h) (δ, l, τ, u)) := rfl

/-- Uniform collapse of the actual physical core for all bridge parameters
and all normalized event times in the closed endpoint interval. -/
theorem exists_physicalHomotopy_bound (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, ∀ δ, |δ| < r → ∀ l ∈ Icc (0 : ℝ) 1,
      ∀ τ, |τ| ≤ 1/4 → ∀ u, |u| ≤ 15 →
        dist (physicalHomotopy h (δ, l, τ, u)) (F (t₀, x₀)) < ε := by
  have hc : Continuous (fun q : ℝ × (ℝ × (ℝ × ℝ)) =>
      dist (physicalHomotopy h q) (F (t₀, x₀))) :=
    (physicalHomotopy_contDiff h).continuous.dist continuous_const
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ),
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (-(1/4) : ℝ) (1/4) ×ˢ Icc (-15 : ℝ) 15),
        dist (physicalHomotopy h (δ, z)) (F (t₀, x₀)) < ε := by
    apply (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually
    intro z hz
    have hzero : dist (physicalHomotopy h (0, z)) (F (t₀, x₀)) < ε := by
      rcases z with ⟨l, τ, u⟩
      simpa using hε
    exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds hzero)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨r, hr, ?_⟩
  intro δ hδ l hl τ hτ u hu
  exact hb (by simpa using hδ) (l, τ, u) ⟨hl, abs_le.mp hτ, abs_le.mp hu⟩

/-- The actual cutoff core is contained in the larger physical source core. -/
theorem thetaCore_subset_physicalCore (w : SourceWindow) :
    CuspEndpointPhysical.thetaCore w ⊆ physicalCore w := by
  rintro x ⟨u, hu, rfl⟩
  exact ⟨u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, rfl⟩

/-- Compactness captures fibres of the moving centered movie uniformly in its
normalized time, using only the exact critical singleton fibre. -/
theorem exists_uniform_centered_fibre_capture
    (F : ℝ × Circle → Plane) (t₀ : ℝ) (x₀ : Circle) (κ : ℝ)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (hfibre : ∀ y, F (t₀, y) = F (t₀, x₀) → y = x₀)
    (U : Set Circle) (hU : IsOpen U) (hx₀ : x₀ ∈ U) :
    ∃ ε > 0, ∀ t, |t| < ε → ∀ y,
      dist (CuspEndpointPhysical.centeredCurve F t₀ x₀ (κ*t, y)) (F (t₀, x₀)) < ε → y ∈ U := by
  let G : ℝ × Circle → Plane := fun q =>
    CuspEndpointPhysical.centeredCurve F t₀ x₀ (κ*q.1, q.2)
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ G :=
    (CuspEndpointPhysical.centeredCurve_contMDiff t₀ x₀ hF).comp
      ((contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd)
  have hzero : ∀ y, G (0, y) = F (t₀, y) := by
    intro y
    simp [G, CuspEndpointPhysical.centeredCurve]
  obtain ⟨ε, hε, hcapture⟩ := LocalMoveCollars.exists_uniform_no_other_strands G hG.continuous
    0 (F (t₀, x₀)) U hU (fun y hy => by
      rw [hzero] at hy
      rw [hfibre y hy]
      exact hx₀)
  exact ⟨ε, hε, fun t ht y hy => hcapture t (by simpa only [Real.dist_eq, sub_zero] using ht) y hy⟩

/-- The common exterior normalized time stays in the actual radial time slab. -/
theorem outside_normalized_time_bound (δ l τ : ℝ) (hl : l ∈ Icc (0 : ℝ) 1)
    (hτ : |τ| ≤ 1/4) : |δ^2 * (τ * (1-l))| ≤ δ^2/4 := by
  have hfactor0 : 0 ≤ 1-l := sub_nonneg.mpr hl.2
  have hfactor1 : 1-l ≤ 1 := by linarith [hl.1]
  have hp : |τ| * (1-l) ≤ 1/4 := by
    calc |τ| * (1-l) ≤ (1/4) * (1-l) := mul_le_mul_of_nonneg_right hτ hfactor0
         _ ≤ (1/4) * 1 := mul_le_mul_of_nonneg_left hfactor1 (by norm_num)
         _ = 1/4 := by ring
  rw [abs_mul, abs_of_nonneg (sq_nonneg δ), abs_mul, abs_of_nonneg hfactor0]
  calc δ^2 * (|τ| * (1-l)) ≤ δ^2 * (1/4) := mul_le_mul_of_nonneg_left hp (sq_nonneg δ)
       _ = δ^2/4 := by ring

/-- The centered moving exterior is expressed in the same actual normalized
frame as the physical inner homotopy, at its actual nonzero time. -/
theorem spaceChange_centeredCurve (h : OrdinaryCusp (angularMovie F t₀ x₀)) (t s : ℝ) :
    spaceChange h (CuspEndpointPhysical.centeredCurve F t₀ x₀
      (timeScale h * t, x₀ * Circle.exp s)) =
      normalizedFamily h (t, s) - normalizedFamily h (t, 0) + normalizedFamily h (0, 0) := by
  simp [CuspEndpointPhysical.centeredCurve, normalizedFamily, transform, angularMovie, map_sub, map_add]

/-- Shifting both centers in the actual equality produces the physical point
at the moving exterior time; no time-zero radial bound is substituted. -/
theorem physicalPoint_shift_center {γ : ℝ × ℝ → Plane} {δ t s : ℝ} {p : Plane}
    (he : physicalPoint γ δ 0 p = γ (t, s) - γ (t, 0) + γ (0, 0)) :
    physicalPoint γ δ t p = γ (t, s) := by
  funext i
  fin_cases i
  · have hx := congrFun he 0
    change γ (0, 0) 0 + δ^2 * p 0 = γ (t, s) 0 - γ (t, 0) 0 + γ (0, 0) 0 at hx
    change γ (t, 0) 0 + δ^2 * p 0 = γ (t, s) 0
    linarith
  · have hx := congrFun he 1
    change γ (0, 0) 1 + δ^3 * p 1 = γ (t, s) 1 - γ (t, 0) 1 + γ (0, 0) 1 at hx
    change γ (t, 0) 1 + δ^3 * p 1 = γ (t, s) 1
    linarith

/-- Actual collisions involving the physical core of the global endpoint
bridge are captured in the larger actual window, including its moving exterior. -/
theorem exists_endpoint_collision_capture_on_time_interval
    (F : ℝ × Circle → Plane) (t₀ : ℝ) (x₀ : Circle)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (hfibre : ∀ y, F (t₀, y) = F (t₀, x₀) → y = x₀) :
    ∃ r > 0, ∀ δ (_hδ : 0 < δ), δ < r → ∀ w : SourceWindow,
      (∀ u, w.chart u = x₀ * Circle.exp (δ*u)) →
      ∀ τ, |τ| ≤ 1/4 → ∀ l ∈ Icc (0 : ℝ) 1, ∀ x ∈ physicalCore w, ∀ y,
        CuspEndpointPhysical.curve h δ w ((l, τ), x) =
          CuspEndpointPhysical.curve h δ w ((l, τ), y) → y ∈ windowCore w := by
  classical
  obtain ⟨ρ, hρ, hseparate⟩ := exists_inner_fifteen_outer_twenty_separation (normalizedFamily_normalized h)
  obtain ⟨c, hc0, hcz, hc, hcs, hci⟩ := TripleSourceArcs.exists_angular_chart x₀
  let c' := c.restrOpen (Ioo (-ρ) ρ) isOpen_Ioo
  have hc'0 : (0 : ℝ) ∈ c'.source := ⟨hc0, by constructor <;> linarith⟩
  have hxU : x₀ ∈ c'.target := hcz ▸ c'.map_source hc'0
  obtain ⟨ε, hε, hcapture⟩ := exists_uniform_centered_fibre_capture F t₀ x₀ (timeScale h)
    hF hfibre c'.target c'.open_target hxU
  obtain ⟨ri, hri, hinner⟩ := exists_physicalHomotopy_bound h ε hε
  refine ⟨min ρ (min ri (min 1 ε)), lt_min hρ (lt_min hri (lt_min (by norm_num) hε)), ?_⟩
  intro δ hδ hδr w he τ hτ l hl x hx y hcollision
  have hδρ : δ < ρ := hδr.trans_le (min_le_left _ _)
  have hδri : δ < ri := hδr.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδone : δ < 1 := hδr.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδε : δ < ε := hδr.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδsq : δ^2 ≤ δ := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hδone.le hδ.le
  have hδtime : δ^2/4 < ε := by nlinarith [sq_nonneg δ]
  let σ : ℝ := δ^2 * (τ * (1-l))
  have hσbound : |σ| ≤ δ^2/4 := outside_normalized_time_bound δ l τ hl hτ
  have hσsmall : |σ| < ε := hσbound.trans_lt hδtime
  by_cases hycore : y ∈ physicalCore w
  · exact physicalCore_subset_windowCore w hycore
  have hytheta : y ∉ CuspEndpointPhysical.thetaCore w :=
    fun hy => hycore (thetaCore_subset_physicalCore w hy)
  obtain ⟨u, hu, hxu⟩ := hx
  have huabs : |u| ≤ 15 := abs_le.mpr hu
  have husource : u ∈ w.chart.source := by
    rw [w.source_eq]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hcurveX : CuspEndpointPhysical.curve h δ w ((l, τ), x) = physicalHomotopy h (δ, l, τ, u) := by
    rw [← hxu, CuspEndpointPhysical.curve_chart h δ (ne_of_gt hδ) w he l τ u husource]
    exact (physicalHomotopy_eq_planeChart h δ l τ u (ne_of_gt hδ)).symm
  have hcurveY : CuspEndpointPhysical.curve h δ w ((l, τ), y) =
      CuspEndpointPhysical.centeredCurve F t₀ x₀ (timeScale h * σ, y) := by
    simpa only [CuspEndpointPhysical.outsideTime, σ] using
      CuspEndpointPhysical.curve_off_thetaCore h δ w l τ y hytheta
  have hphysical : physicalHomotopy h (δ, l, τ, u) =
      CuspEndpointPhysical.centeredCurve F t₀ x₀ (timeScale h * σ, y) :=
    hcurveX.symm.trans (hcollision.trans hcurveY)
  have hdist : dist (CuspEndpointPhysical.centeredCurve F t₀ x₀ (timeScale h * σ, y))
      (F (t₀, x₀)) < ε := by
    rw [← hphysical]
    apply hinner δ (by simpa only [abs_of_pos hδ] using hδri) l hl τ hτ u huabs
  have hyU : y ∈ c'.target := hcapture σ hσsmall y hdist
  let s : ℝ := c'.symm y
  have hs : |s| < ρ := abs_lt.mpr (c'.map_target hyU).2
  have hys : y = x₀ * Circle.exp s := by
    calc y = c' s := (c'.right_inv hyU).symm
         _ = x₀ * Circle.exp s := hc s
  have hs20 : |s| < 20*δ := by
    by_contra hn
    have houter : 20*δ ≤ |s| := le_of_not_gt hn
    have hne := (hseparate δ hδ hδρ σ hσbound l hl τ hτ u huabs s houter hs).1
    apply hne
    have hpoint : planeChart h δ (ne_of_gt hδ)
        (CuspEndpointLocalization.homotopy (normalizedFamily h) (δ, l, τ, u)) =
        CuspEndpointPhysical.centeredCurve F t₀ x₀ (timeScale h * σ, y) :=
      (physicalHomotopy_eq_planeChart h δ l τ u (ne_of_gt hδ)).symm.trans hphysical
    have hn := congrArg (spaceChange h) hpoint
    rw [spaceChange_planeChart, hys, spaceChange_centeredCurve h σ s] at hn
    exact physicalPoint_shift_center hn
  have hu20 : |s/δ| < 20 := by
    rw [abs_div, abs_of_pos hδ]
    exact (div_lt_iff₀ hδ).mpr hs20
  refine ⟨s/δ, abs_le.mp hu20.le, ?_⟩
  calc w.chart (s/δ) = x₀ * Circle.exp (δ*(s/δ)) := he _
       _ = x₀ * Circle.exp s := by rw [mul_div_cancel₀ s (ne_of_gt hδ)]
       _ = y := hys.symm

/-- Exact two-endpoint capture for the global original-to-localized RI family. -/
theorem exists_endpoint_collision_capture
    (F : ℝ × Circle → Plane) (t₀ : ℝ) (x₀ : Circle)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (hfibre : ∀ y, F (t₀, y) = F (t₀, x₀) → y = x₀) :
    ∃ r > 0, ∀ δ (_hδ : 0 < δ), δ < r → ∀ w : SourceWindow,
      (∀ u, w.chart u = x₀ * Circle.exp (δ*u)) →
      ∀ τ, (τ = beforeTime ∨ τ = afterTime) → ∀ l ∈ Icc (0 : ℝ) 1,
      ∀ x ∈ physicalCore w, ∀ y,
        CuspEndpointPhysical.curve h δ w ((l, τ), x) =
          CuspEndpointPhysical.curve h δ w ((l, τ), y) → y ∈ windowCore w := by
  obtain ⟨r, hr, hcapture⟩ := exists_endpoint_collision_capture_on_time_interval F t₀ x₀ hF h hfibre
  refine ⟨r, hr, ?_⟩
  intro δ hδ hδr w he τ hτ
  apply hcapture δ hδ hδr w he τ
  rcases hτ with rfl | rfl <;> norm_num [beforeTime, afterTime]

/-- Every actual J collision is either local in the actual twenty-radius
window or has both source points in the common moving exterior. -/
theorem exists_endpoint_collision_classification
    (F : ℝ × Circle → Plane) (t₀ : ℝ) (x₀ : Circle)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (hfibre : ∀ y, F (t₀, y) = F (t₀, x₀) → y = x₀) :
    ∃ r > 0, ∀ δ (_hδ : 0 < δ), δ < r → ∀ w : SourceWindow,
      (∀ u, w.chart u = x₀ * Circle.exp (δ*u)) →
      ∀ τ, (τ = beforeTime ∨ τ = afterTime) → ∀ l ∈ Icc (0 : ℝ) 1, ∀ x y,
        CuspEndpointPhysical.curve h δ w ((l, τ), x) =
          CuspEndpointPhysical.curve h δ w ((l, τ), y) →
          (x ∈ windowCore w ∧ y ∈ windowCore w) ∨
            (x ∉ physicalCore w ∧ y ∉ physicalCore w) := by
  obtain ⟨r, hr, hcapture⟩ := exists_endpoint_collision_capture F t₀ x₀ hF h hfibre
  refine ⟨r, hr, ?_⟩
  intro δ hδ hδr w he τ hτ l hl x y hxy
  by_cases hx : x ∈ physicalCore w
  · exact Or.inl ⟨physicalCore_subset_windowCore w hx, hcapture δ hδ hδr w he τ hτ l hl x hx y hxy⟩
  by_cases hy : y ∈ physicalCore w
  · exact Or.inl ⟨hcapture δ hδ hδr w he τ hτ l hl y hy x hxy.symm, physicalCore_subset_windowCore w hy⟩
  exact Or.inr ⟨hx, hy⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.CuspEndpointCapture
