import KnotHolonomy.Unknotting.DiagramEquivalence.CuspCollisionCapture

/-!
# Actual no-other-strands for the physical cusp model disk

The literal model disk has a uniformly shrinking affine physical image.
Actual singleton critical-fibre isolation and the proved radial exclusions
then put every source entering that image in the literal inner SourceArc.
No global Diagram, pre-existing disk isolation, or template attachment is
assumed.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.CuspDiskIsolation
open Reidemeister CuspNormalization CuspBlowup CuspPhysicalGluing
open CuspTimeLocalization CuspCollisionCapture CuspRadialSeparation

/-- A compact coordinate box containing the actual Euclidean model disk. -/
def modelBoundingBox : Set Plane := {p | ∀ i, p i ∈ Icc (-5 : ℝ) 5}

theorem modelBoundingBox_isCompact : IsCompact modelBoundingBox :=
  isCompact_pi_infinite (fun _ : Fin 2 => isCompact_Icc)

/-- The actual disk inequality implies both coordinate bounds; no change of
norm or identification with a sup-norm disk is made. -/
theorem modelDisk_subset_modelBoundingBox : modelDisk ⊆ modelBoundingBox := by
  intro p hp i
  apply abs_le.mp
  apply (sq_le_sq₀ (abs_nonneg (p i)) (by norm_num : (0 : ℝ) ≤ 5)).mp
  simp only [sq_abs]
  change p 0 ^ 2 + p 1 ^ 2 < 25 at hp
  fin_cases i
  · change p 0 ^ 2 ≤ (5 : ℝ)^2
    nlinarith [sq_nonneg (p 1)]
  · change p 1 ^ 2 ≤ (5 : ℝ)^2
    nlinarith [sq_nonneg (p 0)]

variable {F : ℝ × Circle → Plane} {t₀ : ℝ} {x₀ : Circle}

/-- The polynomial physical affine formula, including its collapsed scale-zero
value. At zero this is a formula, not an invertible coordinate chart. -/
def physicalDiskPoint (h : OrdinaryCusp (angularMovie F t₀ x₀)) (q : ℝ × Plane) : Plane :=
  F (t₀, x₀) + (spaceChange h).symm ![q.1^2 * q.2 0, q.1^3 * q.2 1]

theorem physicalDiskPoint_contDiff (h : OrdinaryCusp (angularMovie F t₀ x₀)) :
    ContDiff ℝ ∞ (physicalDiskPoint h) := by
  apply contDiff_const.add
  apply (spaceChange h).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (contDiff_fst.pow 2).mul ((contDiff_apply ℝ ℝ 0).comp contDiff_snd)
  · exact (contDiff_fst.pow 3).mul ((contDiff_apply ℝ ℝ 1).comp contDiff_snd)

@[simp] theorem physicalDiskPoint_zero (h : OrdinaryCusp (angularMovie F t₀ x₀)) (p : Plane) :
    physicalDiskPoint h (0, p) = F (t₀, x₀) := by
  simp [physicalDiskPoint]

theorem physicalDiskPoint_eq_planeChart (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (δ : ℝ) (hδ : δ ≠ 0) (p : Plane) :
    physicalDiskPoint h (δ, p) = planeChart h δ hδ p := rfl

/-- The entire actual model-disk image collapses uniformly to the fixed
critical image, using compactness of a proved bounding box. -/
theorem exists_modelDisk_image_bound (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ r > 0, ∀ δ, |δ| < r → ∀ p ∈ modelDisk,
      dist (physicalDiskPoint h (δ, p)) (F (t₀, x₀)) < ε := by
  have hc : Continuous (fun q : ℝ × Plane =>
      dist (physicalDiskPoint h q) (F (t₀, x₀))) :=
    (physicalDiskPoint_contDiff h).continuous.dist continuous_const
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ p ∈ modelBoundingBox,
      dist (physicalDiskPoint h (δ, p)) (F (t₀, x₀)) < ε := by
    apply modelBoundingBox_isCompact.eventually_forall_of_forall_eventually
    intro p hp
    have hzero : dist (physicalDiskPoint h (0, p)) (F (t₀, x₀)) < ε := by
      simpa using hε
    exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds hzero)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨r, hr, ?_⟩
  intro δ hδ p hp
  exact hb (by simpa using hδ) p (modelDisk_subset_modelBoundingBox hp)

/-- The literal normalized point is recovered from an equality in the same
actual critical physical frame. -/
theorem normalizedPoint_eq_of_physicalPoint_eq {γ : ℝ × ℝ → Plane}
    {δ t s : ℝ} {p : Plane} (hδ : δ ≠ 0)
    (he : physicalPoint γ δ t p = γ (t, s)) : normalizedPoint γ δ t s = p := by
  funext i
  fin_cases i
  · change (γ (t, s) 0 - γ (t, 0) 0) / δ^2 = p 0
    apply (div_eq_iff (pow_ne_zero 2 hδ)).mpr
    have hx := congrFun he 0
    change γ (t, 0) 0 + δ^2 * p 0 = γ (t, s) 0 at hx
    nlinarith only [hx]
  · change (γ (t, s) 1 - γ (t, 0) 1) / δ^3 = p 1
    apply (div_eq_iff (pow_ne_zero 3 hδ)).mpr
    have hx := congrFun he 1
    change γ (t, 0) 1 + δ^3 * p 1 = γ (t, s) 1 at hx
    nlinarith only [hx]

/-- Any actual physical annular curve entering the model-disk image lies in
its literal inner SourceArc, uniformly over lambda and the event-time interval.
The only fibre hypothesis is the exact actual singleton critical fibre. -/
theorem exists_physical_disk_isolation_on_time_interval
    (F : ℝ × Circle → Plane) (t₀ : ℝ) (x₀ : Circle)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (hfibre : ∀ y, F (t₀, y) = F (t₀, x₀) → y = x₀) :
    ∃ r > 0, ∀ δ (hδ : 0 < δ), δ < r → ∀ w : SourceWindow,
      (∀ u, w.chart u = x₀ * Circle.exp (δ*u)) →
      ∀ τ, |τ| ≤ 1/4 → ∀ l ∈ Icc (0 : ℝ) 1, ∀ x,
        curve h δ (ne_of_gt hδ) w ((l, τ), x) ∈
          planeChart h δ (ne_of_gt hδ) '' modelDisk → x ∈ w.innerArc.chart.target := by
  classical
  obtain ⟨ρ, hρ, hraw⟩ := exists_outer_ten_disk_exclusion (normalizedFamily_normalized h)
  obtain ⟨rm, hrm, hannulus⟩ := exists_modified_annulus_disk_exclusion (normalizedFamily_normalized h)
  obtain ⟨c, hc0, hcz, hc, hcs, hci⟩ := TripleSourceArcs.exists_angular_chart x₀
  let c' := c.restrOpen (Ioo (-ρ) ρ) isOpen_Ioo
  have hc'0 : (0 : ℝ) ∈ c'.source := ⟨hc0, by constructor <;> linarith⟩
  have hxU : x₀ ∈ c'.target := hcz ▸ c'.map_source hc'0
  have hf : Continuous (fun y : Circle => F (t₀, y)) :=
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨ε, hε, hcapture⟩ := exists_critical_fibre_capture (fun y => F (t₀, y)) hf
    x₀ hfibre c'.target c'.open_target hxU
  obtain ⟨rd, hrd, hcollapse⟩ := exists_modelDisk_image_bound h ε hε
  refine ⟨min rm rd, lt_min hrm hrd, ?_⟩
  intro δ hδ hδr w he τ hτ l hl x hxDisk
  have hδrm : |δ| < rm := by
    rw [abs_of_pos hδ]
    exact hδr.trans_le (min_le_left _ _)
  have hδrd : |δ| < rd := by
    rw [abs_of_pos hδ]
    exact hδr.trans_le (min_le_right _ _)
  obtain ⟨p, hpDisk, hpPoint⟩ := hxDisk
  by_cases hxCore : x ∈ windowCore w
  · obtain ⟨u, hu, hxu⟩ := hxCore
    have hu20 : |u| ≤ 20 := abs_le.mpr hu
    have husource : u ∈ w.chart.source := by
      rw [w.source_eq]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hcurve : curve h δ (ne_of_gt hδ) w ((l, τ), x) =
        planeChart h δ (ne_of_gt hδ) (interpolation (normalizedFamily h) (δ, l, τ, u)) := by
      rw [← hxu]
      exact curve_chart h δ (ne_of_gt hδ) w he l τ u husource
    have hpEq : p = interpolation (normalizedFamily h) (δ, l, τ, u) :=
      (planeChart h δ (ne_of_gt hδ)).injective (hpPoint.trans hcurve)
    have hmem : interpolation (normalizedFamily h) (δ, l, τ, u) ∈ modelDisk := by
      rw [← hpEq]
      exact hpDisk
    have hu10 : |u| < 10 := by
      by_contra hn
      exact (hannulus δ hδrm l hl τ hτ u (le_of_not_gt hn) hu20).2 hmem
    have hi := w.innerArc.chart.map_source (by
      rw [w.innerArc.source_eq]
      exact abs_lt.mp hu10)
    simpa only [SourceWindow.innerArc_apply, hxu] using hi
  · have hxPhysical : x ∉ physicalCore w := fun hx => hxCore (physicalCore_subset_windowCore w hx)
    have hcurve : curve h δ (ne_of_gt hδ) w ((l, τ), x) = F (t₀, x) :=
      curve_off_physicalCore h δ (ne_of_gt hδ) w he l τ x hxPhysical
    have hpoint : planeChart h δ (ne_of_gt hδ) p = F (t₀, x) := hpPoint.trans hcurve
    have hdist : dist (F (t₀, x)) (F (t₀, x₀)) < ε := by
      rw [← hpoint, ← physicalDiskPoint_eq_planeChart h δ (ne_of_gt hδ) p]
      exact hcollapse δ hδrd p hpDisk
    have hxU : x ∈ c'.target := hcapture x hdist
    let s : ℝ := c'.symm x
    have hs : |s| < ρ := abs_lt.mpr (c'.map_target hxU).2
    have hxs : x = x₀ * Circle.exp s := by
      calc x = c' s := (c'.right_inv hxU).symm
           _ = x₀ * Circle.exp s := hc s
    have hs20 : 20*δ < |s| := by
      by_contra hn
      have hu20 : |s/δ| ≤ 20 := by
        rw [abs_div, abs_of_pos hδ]
        exact (div_le_iff₀ hδ).mpr (le_of_not_gt hn)
      apply hxCore
      refine ⟨s/δ, abs_le.mp hu20, ?_⟩
      calc w.chart (s/δ) = x₀ * Circle.exp (δ*(s/δ)) := he _
           _ = x₀ * Circle.exp s := by rw [mul_div_cancel₀ s (ne_of_gt hδ)]
           _ = x := hxs.symm
    have houter : 10*δ ≤ |s| := by linarith
    have hneq := hraw δ hδ 0 (by simpa only [abs_zero] using (div_nonneg (sq_nonneg δ) (by norm_num : (0 : ℝ) ≤ 4))) s houter hs
    apply False.elim
    apply hneq
    have hn := congrArg (spaceChange h) hpoint
    rw [spaceChange_planeChart, hxs, ← normalizedFamily_critical h s] at hn
    have hpEq := normalizedPoint_eq_of_physicalPoint_eq (ne_of_gt hδ) hn
    rw [hpEq]
    exact hpDisk

/-- Exact endpoint-time no-other-strands API for actual collared RI attachments. -/
theorem exists_physical_disk_isolation
    (F : ℝ × Circle → Plane) (t₀ : ℝ) (x₀ : Circle)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞ F)
    (h : OrdinaryCusp (angularMovie F t₀ x₀))
    (hfibre : ∀ y, F (t₀, y) = F (t₀, x₀) → y = x₀) :
    ∃ r > 0, ∀ δ (hδ : 0 < δ), δ < r → ∀ w : SourceWindow,
      (∀ u, w.chart u = x₀ * Circle.exp (δ*u)) →
      ∀ τ, (τ = beforeTime ∨ τ = afterTime) → ∀ l ∈ Icc (0 : ℝ) 1, ∀ x,
        curve h δ (ne_of_gt hδ) w ((l, τ), x) ∈
          planeChart h δ (ne_of_gt hδ) '' modelDisk → x ∈ w.innerArc.chart.target := by
  obtain ⟨r, hr, hisolate⟩ := exists_physical_disk_isolation_on_time_interval F t₀ x₀ hF h hfibre
  refine ⟨r, hr, ?_⟩
  intro δ hδ hδr w he τ hτ
  apply hisolate δ hδ hδr w he τ
  rcases hτ with rfl | rfl <;> norm_num [beforeTime, afterTime]

end KnotHolonomy.Unknotting.DiagramEquivalence.CuspDiskIsolation
