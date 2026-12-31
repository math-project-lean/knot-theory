import KnotHolonomy.Unknotting.DiagramEquivalence.CuspPhysicalGluing
import KnotHolonomy.Unknotting.DiagramEquivalence.CuspRadialSeparation

/-!
# Actual collision capture for the physically glued cusp

Compact critical-fibre isolation and the actual shrinking radial estimates
capture every collision with the modified fifteen-radius source core inside
the twenty-radius source window. The gluing and the critical exterior use the
same actual critical center and the same actual linear coordinate change.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.CuspCollisionCapture
open Reidemeister CuspNormalization CuspBlowup CuspTimeLocalization CuspPhysicalGluing

/-- A singleton actual critical fibre has uniform inverse-image isolation
inside any fixed open source neighborhood, by compactness of the source Circle. -/
theorem exists_critical_fibre_capture (f : Circle → Plane) (hf : Continuous f)
    (x₀ : Circle) (hfibre : ∀ y, f y = f x₀ → y = x₀)
    (U : Set Circle) (hU : IsOpen U) (hx₀ : x₀ ∈ U) :
    ∃ ε > 0, ∀ y, dist (f y) (f x₀) < ε → y ∈ U := by
  classical
  have hK : IsCompact (f '' Uᶜ) := hU.isClosed_compl.isCompact.image hf
  have hcenter : f x₀ ∉ f '' Uᶜ := by
    rintro ⟨y, hy, heq⟩
    apply hy
    rw [hfibre y heq]
    exact hx₀
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (hK.isClosed.isOpen_compl.mem_nhds hcenter)
  refine ⟨ε, hε, ?_⟩
  intro y hy
  by_contra hnot
  have hball : f y ∈ Metric.ball (f x₀) ε := Metric.mem_ball.mpr hy
  exact hb hball ⟨y, hnot, rfl⟩

variable {F : ℝ × Circle → Plane} {t₀ : ℝ} {x₀ : Circle}

/-- The physical interpolation formula extends smoothly to delta zero,
without trying to define the delta-dependent diffeomorphism at zero scale. -/
def physicalInterpolation (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (q : ℝ × (ℝ × (ℝ × ℝ))) : Plane :=
  F (t₀, x₀) + (spaceChange h).symm
    ![q.1^2 * interpolation (normalizedFamily h) q 0,
      q.1^3 * interpolation (normalizedFamily h) q 1]

theorem physicalInterpolation_contDiff (h : OrdinaryCusp (angularMovie F t₀ x₀)) :
    ContDiff ℝ ∞ (physicalInterpolation h) := by
  apply contDiff_const.add
  apply (spaceChange h).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (contDiff_fst.pow 2).mul
      ((contDiff_apply ℝ ℝ 0).comp (interpolation_contDiff (normalizedFamily_contDiff h)))
  · exact (contDiff_fst.pow 3).mul
      ((contDiff_apply ℝ ℝ 1).comp (interpolation_contDiff (normalizedFamily_contDiff h)))

@[simp] theorem physicalInterpolation_zero (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (l τ u : ℝ) : physicalInterpolation h (0, l, τ, u) = F (t₀, x₀) := by
  simp [physicalInterpolation]

/-- Uniform collapse of the entire actual compact fifteen-radius physical
interpolation, for all homotopy parameters and normalized endpoint times. -/
theorem exists_physicalInterpolation_bound (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, ∀ δ, |δ| < r → ∀ l ∈ Icc (0 : ℝ) 1,
      ∀ τ, |τ| ≤ 1/4 → ∀ u, |u| ≤ 15 →
        dist (physicalInterpolation h (δ,l,τ,u)) (F (t₀,x₀)) < ε := by
  have hc : Continuous (fun q : ℝ × (ℝ × (ℝ × ℝ)) =>
      dist (physicalInterpolation h q) (F (t₀,x₀))) :=
    (physicalInterpolation_contDiff h).continuous.dist continuous_const
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ),
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (-(1/4) : ℝ) (1/4) ×ˢ Icc (-15 : ℝ) 15),
        dist (physicalInterpolation h (δ,z)) (F (t₀,x₀)) < ε := by
    apply (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually
    intro z hz
    have hzero : dist (physicalInterpolation h (0,z)) (F (t₀,x₀)) < ε := by
      rcases z with ⟨l,τ,u⟩
      simpa using hε
    exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds hzero)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨r, hr, ?_⟩
  intro δ hδ l hl τ hτ u hu
  exact hb (by simpa using hδ) (l,τ,u) ⟨hl,abs_le.mp hτ,abs_le.mp hu⟩

/-- The extended polynomial formula is exactly the actual physical plane
chart on every nonzero scale. -/
theorem physicalInterpolation_eq_planeChart (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ l τ u : ℝ) (hδ : δ ≠ 0) :
    physicalInterpolation h (δ,l,τ,u) =
      planeChart h δ hδ (interpolation (normalizedFamily h) (δ,l,τ,u)) := rfl

/-- The inner physical chart and the frozen critical exterior share exactly
one actual normalized critical frame. -/
theorem spaceChange_planeChart (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (p : Plane) :
    spaceChange h (planeChart h δ hδ p) =
      CuspRadialSeparation.physicalPoint (normalizedFamily h) δ 0 p := by
  rw [planeChart_apply, map_add, ContinuousLinearEquiv.apply_symm_apply]
  have hcenter : normalizedFamily h (0, 0) = spaceChange h (F (t₀,x₀)) := by
    simp [normalizedFamily, transform, angularMovie]
  funext i
  fin_cases i <;> simp [CuspRadialSeparation.physicalPoint, planeScale, hcenter]

/-- The radial actual exterior is the actual critical Circle movie in the
same normalized frame used for the physical interpolation. -/
theorem normalizedFamily_critical (h : OrdinaryCusp (angularMovie F t₀ x₀)) (s : ℝ) :
    normalizedFamily h (0,s) = spaceChange h (F (t₀,x₀ * Circle.exp s)) := by
  simp [normalizedFamily, transform, angularMovie]

/-- The smaller physical support is contained in the larger actual source window. -/
theorem physicalCore_subset_windowCore (w : SourceWindow) : physicalCore w ⊆ windowCore w := by
  rintro x ⟨u,hu,rfl⟩
  exact ⟨u,⟨by linarith [hu.1],by linarith [hu.2]⟩,rfl⟩


/-- Every actual collision involving the compact physical correction core
is captured by the larger actual source window, uniformly throughout lambda
and the full normalized event-time interval. The sole fibre premise is the
actual singleton critical fibre of the original movie. -/
theorem exists_physical_collision_capture_on_time_interval
    (F : ℝ × Circle → Plane) (t₀ : ℝ) (x₀ : Circle)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (hfibre : ∀ y, F (t₀,y) = F (t₀,x₀) → y = x₀) :
    ∃ r > 0, ∀ δ (hδ : 0 < δ), δ < r → ∀ w : SourceWindow,
      (∀ u, w.chart u = x₀ * Circle.exp (δ*u)) →
      ∀ τ, |τ| ≤ 1/4 → ∀ l ∈ Icc (0 : ℝ) 1, ∀ x ∈ physicalCore w, ∀ y,
        curve h δ (ne_of_gt hδ) w ((l,τ),x) =
          curve h δ (ne_of_gt hδ) w ((l,τ),y) → y ∈ windowCore w := by
  classical
  obtain ⟨ρ,hρ,hseparate⟩ := CuspRadialSeparation.exists_inner_fifteen_outer_twenty_separation_zero
    (normalizedFamily_normalized h)
  obtain ⟨c,hc0,hcz,hc,hcs,hci⟩ := TripleSourceArcs.exists_angular_chart x₀
  let c' := c.restrOpen (Ioo (-ρ) ρ) isOpen_Ioo
  have hc'0 : (0 : ℝ) ∈ c'.source := ⟨hc0,by constructor <;> linarith⟩
  have hxU : x₀ ∈ c'.target := hcz ▸ c'.map_source hc'0
  have hf : Continuous (fun y : Circle => F (t₀,y)) :=
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨ε,hε,hcapture⟩ := exists_critical_fibre_capture (fun y => F (t₀,y)) hf
    x₀ hfibre c'.target c'.open_target hxU
  obtain ⟨ri,hri,hinner⟩ := exists_physicalInterpolation_bound h ε hε
  refine ⟨min ρ ri,lt_min hρ hri,?_⟩
  intro δ hδ hδr w he τ hτ l hl x hx y hcollision
  by_cases hycore : y ∈ physicalCore w
  · exact physicalCore_subset_windowCore w hycore
  obtain ⟨u,hu,hxu⟩ := hx
  have huabs : |u| ≤ 15 := abs_le.mpr hu
  have husource : u ∈ w.chart.source := by
    rw [w.source_eq]
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hcurveX : curve h δ (ne_of_gt hδ) w ((l,τ),x) =
      physicalInterpolation h (δ,l,τ,u) := by
    rw [← hxu,curve_chart h δ (ne_of_gt hδ) w he l τ u husource]
    exact (physicalInterpolation_eq_planeChart h δ l τ u (ne_of_gt hδ)).symm
  have hcurveY : curve h δ (ne_of_gt hδ) w ((l,τ),y) = F (t₀,y) :=
    curve_off_physicalCore h δ (ne_of_gt hδ) w he l τ y hycore
  have hphysical : physicalInterpolation h (δ,l,τ,u) = F (t₀,y) :=
    hcurveX.symm.trans (hcollision.trans hcurveY)
  have hdist : dist (F (t₀,y)) (F (t₀,x₀)) < ε := by
    rw [← hphysical]
    exact hinner δ (by simpa only [abs_of_pos hδ] using hδr.trans_le (min_le_right _ _))
      l hl τ hτ u huabs
  have hyU : y ∈ c'.target := hcapture y hdist
  let s : ℝ := c'.symm y
  have hs : |s| < ρ := abs_lt.mpr (c'.map_target hyU).2
  have hys : y = x₀ * Circle.exp s := by
    calc y = c' s := (c'.right_inv hyU).symm
         _ = x₀ * Circle.exp s := hc s
  have hs20 : |s| < 20*δ := by
    by_contra hnot
    have houter : 20*δ ≤ |s| := le_of_not_gt hnot
    have hne := (hseparate δ hδ (hδr.trans_le (min_le_left _ _)) l hl τ hτ u huabs s houter hs).2
    apply hne
    have hpoint : planeChart h δ (ne_of_gt hδ)
        (interpolation (normalizedFamily h) (δ,l,τ,u)) = F (t₀,y) :=
      (physicalInterpolation_eq_planeChart h δ l τ u (ne_of_gt hδ)).symm.trans hphysical
    have hn := congrArg (spaceChange h) hpoint
    rw [spaceChange_planeChart,hys,← normalizedFamily_critical h s] at hn
    exact hn
  have hu20 : |s/δ| < 20 := by
    rw [abs_div,abs_of_pos hδ]
    exact (div_lt_iff₀ hδ).mpr hs20
  refine ⟨s/δ,abs_le.mp hu20.le,?_⟩
  calc w.chart (s/δ) = x₀ * Circle.exp (δ*(s/δ)) := he _
       _ = x₀ * Circle.exp s := by rw [mul_div_cancel₀ s (ne_of_gt hδ)]
       _ = y := hys.symm

/-- The exact two endpoint-time capture theorem used by actual global RI
assembly. All SourceWindows with the actual angular formula are covered. -/
theorem exists_physical_collision_capture
    (F : ℝ × Circle → Plane) (t₀ : ℝ) (x₀ : Circle)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (hfibre : ∀ y, F (t₀,y) = F (t₀,x₀) → y = x₀) :
    ∃ r > 0, ∀ δ (hδ : 0 < δ), δ < r → ∀ w : SourceWindow,
      (∀ u, w.chart u = x₀ * Circle.exp (δ*u)) →
      ∀ τ, (τ = beforeTime ∨ τ = afterTime) →
      ∀ l ∈ Icc (0 : ℝ) 1, ∀ x ∈ physicalCore w, ∀ y,
        curve h δ (ne_of_gt hδ) w ((l,τ),x) =
          curve h δ (ne_of_gt hδ) w ((l,τ),y) → y ∈ windowCore w := by
  obtain ⟨r,hr,hcapture⟩ := exists_physical_collision_capture_on_time_interval F t₀ x₀ hF h hfibre
  refine ⟨r,hr,?_⟩
  intro δ hδ hδr w he τ hτ
  apply hcapture δ hδ hδr w he τ
  rcases hτ with rfl | rfl <;> norm_num [beforeTime,afterTime]
end KnotHolonomy.Unknotting.DiagramEquivalence.CuspCollisionCapture

