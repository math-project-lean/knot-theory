import KnotHolonomy.Geometry.CollaredCrossingAttachment
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic

/-!
# Actual zero-crossing annulus attachment under a sphere diffeotopy

An actual disk is rescaled into radius one-half. A literal polar annulus follows
an actual sphere diffeotopy through embedded knots; its time cutoff is genuinely
smooth into the actual unit interval. All old double images and their signs are
preserved in the inner disk, and the outer annulus has no double image.
-/

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff EuclideanSpace InnerProductSpace
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace KnotHolonomy.Geometry.CollaredIsotopyAttachment
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.CollaredCrossingAttachment

abbrev cylinderModel := KnotHolonomy.Geometry.CrossingTrace.cylinderModel
abbrev SphereFamily := ℝ × Circle → S3

/-- Actual unit-interval time of the annulus isotopy. -/
def isotopyTime (ρ : ℝ) : unitInterval :=
  ⟨Real.smoothTransition (4 * ρ - 5 / 2),
    Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The flat scalar cutoff is actually smooth as a map into the interval with boundary. -/
theorem isotopyTime_smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ isotopyTime := by
  have hr : ContDiff ℝ ∞ (fun ρ : ℝ => Real.smoothTransition (4 * ρ - 5 / 2)) := by
    fun_prop
  apply contMDiff_iff_comp_subtypeVal_Icc.mpr
  constructor
  · exact hr.continuous.subtype_mk _
  · exact hr.contMDiff

theorem isotopyTime_source {ρ : ℝ} (hρ : ρ ≤ 5 / 8) : isotopyTime ρ = 0 := by
  apply Subtype.ext
  change Real.smoothTransition (4 * ρ - 5 / 2) = 0
  apply Real.smoothTransition.zero_of_nonpos
  linarith

theorem isotopyTime_target {ρ : ℝ} (hρ : 7 / 8 ≤ ρ) : isotopyTime ρ = 1 := by
  apply Subtype.ext
  change Real.smoothTransition (4 * ρ - 5 / 2) = 1
  apply Real.smoothTransition.one_of_one_le
  linarith

/-- The literal ambient realization of an actual sphere family. -/
def sphereAmbient (F : SphereFamily) (p : ℝ × Circle) : E4 := F p

/-- The actual radial cylinder for an arbitrary actual smooth sphere family. -/
def sphereCylinder (F : SphereFamily) (p : ℝ × Circle) : E4 := p.1 • sphereAmbient F p

/-- The actual Euclidean polar annulus for that sphere family. -/
def sphereAnnulus (F : SphereFamily) (p : E2) : E4 := sphereCylinder F (polarData p)

theorem sphereAmbient_smooth {F : SphereFamily}
    (hF : ContMDiff cylinderModel (𝓡 3) ∞ F) :
    ContMDiff cylinderModel 𝓘(ℝ, E4) ∞ (sphereAmbient F) := contMDiff_coe_sphere.comp hF

theorem sphereCylinder_smooth {F : SphereFamily}
    (hF : ContMDiff cylinderModel (𝓡 3) ∞ F) :
    ContMDiff cylinderModel 𝓘(ℝ, E4) ∞ (sphereCylinder F) :=
  contMDiff_fst.smul (sphereAmbient_smooth hF)

theorem sphereAmbient_deriv_orthogonal {F : SphereFamily}
    (hF : ContMDiff cylinderModel (𝓡 3) ∞ F) (p : ℝ × Circle)
    (v : TangentSpace cylinderModel p) :
    ⟪sphereAmbient F p, mvfderiv cylinderModel (sphereAmbient F) p v⟫_ℝ = 0 := by
  have hf := (hF p).mdifferentiableAt (by simp)
  have hc := (contMDiff_coe_sphere (n := 3) (m := ∞) (F p)).mdifferentiableAt (by simp)
  have he : mvfderiv cylinderModel (sphereAmbient F) p =
      (mvfderiv (𝓡 3) (Subtype.val : S3 → E4) (F p)).comp (mfderiv cylinderModel (𝓡 3) F p) :=
    mvfderiv_comp p hc hf
  rw [he]
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
  dsimp only [sphereAmbient]
  rw [← range_mvfderiv_subtypeVal (n := 3) (F p)]
  exact ⟨_, rfl⟩

theorem sphereCylinder_mvfderiv_apply {F : SphereFamily}
    (hF : ContMDiff cylinderModel (𝓡 3) ∞ F) (p : ℝ × Circle)
    (v : TangentSpace cylinderModel p) :
    mvfderiv cylinderModel (sphereCylinder F) p v =
      p.1 • mvfderiv cylinderModel (sphereAmbient F) p v + v.1 • sphereAmbient F p := by
  have hf := (sphereAmbient_smooth hF p).mdifferentiableAt (by simp)
  change mvfderiv cylinderModel (fun q : ℝ × Circle => q.1 • sphereAmbient F q) p v = _
  rw [mvfderiv_fun_smul mdifferentiableAt_fst hf]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  unfold mvfderiv
  rw [mfderiv_fst]
  rfl

theorem sphereCylinder_radial_pairing {F : SphereFamily}
    (hF : ContMDiff cylinderModel (𝓡 3) ∞ F) (p : ℝ × Circle)
    (v : TangentSpace cylinderModel p) :
    ⟪sphereAmbient F p, mvfderiv cylinderModel (sphereCylinder F) p v⟫_ℝ = v.1 := by
  have hn : ‖sphereAmbient F p‖ = 1 := mem_sphere_zero_iff_norm.mp (F p).property
  rw [sphereCylinder_mvfderiv_apply hF, inner_add_right, real_inner_smul_right,
    sphereAmbient_deriv_orthogonal hF, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
  ring

theorem sphereAmbient_mvfderiv_zero_time {F : SphereFamily}
    (hF : ContMDiff cylinderModel (𝓡 3) ∞ F) (p : ℝ × Circle)
    (v : TangentSpace cylinderModel p) (ht : v.1 = 0) :
    mvfderiv cylinderModel (sphereAmbient F) p v =
      mvfderiv (𝓡 1) (fun z : Circle => (F (p.1, z) : E4)) p.2 v.2 := by
  have hf := (sphereAmbient_smooth hF p).mdifferentiableAt (by simp)
  unfold mvfderiv
  simp only [ContinuousLinearMap.comp_apply]
  rw [mfderiv_prod_eq_add_apply hf, ht, map_zero, zero_add]
  rfl

theorem sphereCylinder_mvfderiv_injective {F : SphereFamily}
    (hF : ContMDiff cylinderModel (𝓡 3) ∞ F)
    (hSpatial : ∀ ρ z, Injective (mvfderiv (𝓡 1) (fun w : Circle => (F (ρ, w) : E4)) z))
    (p : ℝ × Circle) (hρ : 0 < p.1) :
    Injective (mvfderiv cylinderModel (sphereCylinder F) p) := by
  have hker : ∀ v : TangentSpace cylinderModel p,
      mvfderiv cylinderModel (sphereCylinder F) p v = 0 → v = 0 := by
    intro v hv
    have ht := sphereCylinder_radial_pairing hF p v
    rw [hv, inner_zero_right] at ht
    have htime : v.1 = 0 := ht.symm
    rw [sphereCylinder_mvfderiv_apply hF, htime, zero_smul, add_zero,
      sphereAmbient_mvfderiv_zero_time hF p v htime] at hv
    have hspace : v.2 = 0 := hSpatial p.1 p.2
      (by simpa only [map_zero] using (smul_eq_zero_iff_right hρ.ne').mp hv)
    exact Prod.ext htime hspace
  intro u v huv
  have hz : mvfderiv cylinderModel (sphereCylinder F) p (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  exact sub_eq_zero.mp (hker (u - v) hz)

theorem sphereAnnulus_contDiffAt {F : SphereFamily}
    (hF : ContMDiff cylinderModel (𝓡 3) ∞ F) {p : E2} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (sphereAnnulus F) p :=
  ((sphereCylinder_smooth hF (polarData p)).comp p (polarData_contMDiffAt hp)).contDiffAt

theorem sphereAnnulus_fderiv_injective {F : SphereFamily}
    (hF : ContMDiff cylinderModel (𝓡 3) ∞ F)
    (hSpatial : ∀ ρ z, Injective (mvfderiv (𝓡 1) (fun w : Circle => (F (ρ, w) : E4)) z))
    {p : E2} (hp : p ≠ 0) : Injective (fderiv ℝ (sphereAnnulus F) p) := by
  have hR := (sphereCylinder_smooth hF (polarData p)).mdifferentiableAt (by simp)
  have hP := (polarData_contMDiffAt hp).mdifferentiableAt (by simp)
  have hinj : Injective (mvfderiv 𝓘(ℝ, E2) (sphereAnnulus F) p) := by
    change Injective (mvfderiv 𝓘(ℝ, E2) (sphereCylinder F ∘ polarData) p)
    rw [mvfderiv_comp p hR hP]
    exact (sphereCylinder_mvfderiv_injective hF hSpatial (polarData p) (norm_pos_iff.mpr hp)).comp
      (polarData_mfderiv_injective hp)
  rw [mvfderiv_eq_fderiv] at hinj
  intro u v heq
  have ht := hinj (a₁ := (NormedSpace.fromTangentSpace p).symm u)
    (a₂ := (NormedSpace.fromTangentSpace p).symm v) (by simpa using heq)
  exact (NormedSpace.fromTangentSpace p).symm.injective ht

theorem sphereAnnulus_norm (F : SphereFamily) (p : E2) : ‖sphereAnnulus F p‖ = ‖p‖ := by
  simp [sphereAnnulus, sphereCylinder, sphereAmbient, polarData, norm_smul]

theorem sphereAnnulus_radial (F : SphereFamily) {ρ : ℝ} (hρ : 0 < ρ) (z : Circle) :
    sphereAnnulus F (ρ • circlePoint z) = ρ • (F (ρ, z) : E4) := by
  simp [sphereAnnulus, sphereCylinder, sphereAmbient, polarData, norm_smul, Real.norm_eq_abs,
    abs_of_pos hρ, polarCircle_radial hρ]

theorem sphereAnnulus_injective {F : SphereFamily}
    (hSlices : ∀ ρ, Injective (fun z : Circle => F (ρ, z))) : Injective (sphereAnnulus F) := by
  intro p q heq
  have hn : ‖p‖ = ‖q‖ := by simpa only [sphereAnnulus_norm] using congrArg norm heq
  by_cases hp : p = 0
  · have hq : q = 0 := by apply norm_eq_zero.mp; rw [← hn, hp, norm_zero]
    exact hp.trans hq.symm
  have hq : q ≠ 0 := by intro h; rw [h, norm_zero] at hn; exact hp (norm_eq_zero.mp hn)
  have hf : F (‖p‖, polarCircle p) = F (‖p‖, polarCircle q) := by
    apply Subtype.ext
    exact smul_right_injective E4 (norm_ne_zero_iff.mpr hp)
      (by simpa only [sphereAnnulus, sphereCylinder, sphereAmbient, polarData, ← hn] using heq)
  have hz := hSlices ‖p‖ hf
  calc
    p = ‖p‖ • circlePoint (polarCircle p) := (norm_smul_circlePoint_polarCircle hp).symm
    _ = ‖q‖ • circlePoint (polarCircle q) := by rw [hn, hz]
    _ = q := norm_smul_circlePoint_polarCircle hq

variable (K : Representative) (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3)

/-- The actual smoothly cut off isotopy of embedded knot representatives. -/
def isotopyFamily : SphereFamily := fun p => Φ (isotopyTime p.1, K p.2)

theorem isotopyFamily_smooth : ContMDiff cylinderModel (𝓡 3) ∞ (isotopyFamily K Φ) :=
  Φ.contMDiff.comp ((isotopyTime_smooth.comp contMDiff_fst).prodMk (K.contMDiff.comp contMDiff_snd))

theorem isotopyFamily_slices_injective (ρ : ℝ) : Injective (fun z : Circle => isotopyFamily K Φ (ρ, z)) :=
  (Φ.timeSlice (isotopyTime ρ)).injective.comp K.isEmbedding.injective

theorem ambientRepresentative_mvfderiv_injective (J : Representative) (z : Circle) :
    Injective (mvfderiv (𝓡 1) (fun w : Circle => (J w : E4)) z) := by
  have hJ := (J.contMDiff z).mdifferentiableAt (by simp)
  have hc := (contMDiff_coe_sphere (n := 3) (m := ∞) (J z)).mdifferentiableAt (by simp)
  change Injective (mvfderiv (𝓡 1) ((Subtype.val : S3 → E4) ∘ J) z)
  rw [mvfderiv_comp z hc hJ]
  exact (injective_mvfderiv_subtypeVal_sphere (n := 3) (J z)).comp
    (J.isImmersion.mfderiv_injective (by simp) z)

theorem isotopyFamily_spatial_deriv_injective (ρ : ℝ) (z : Circle) :
    Injective (mvfderiv (𝓡 1) (fun w : Circle => (isotopyFamily K Φ (ρ, w) : E4)) z) := by
  convert! ambientRepresentative_mvfderiv_injective
    (K.transDiffeomorph (Φ.timeSlice (isotopyTime ρ))) z using 1

/-- The actual isotopy annulus in the literal Euclidean source plane. -/
def isotopyAnnulusMap : E2 → E4 := sphereAnnulus (isotopyFamily K Φ)

theorem isotopyAnnulusMap_contDiffAt {p : E2} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (isotopyAnnulusMap K Φ) p := sphereAnnulus_contDiffAt (isotopyFamily_smooth K Φ) hp

theorem isotopyAnnulusMap_fderiv_injective {p : E2} (hp : p ≠ 0) :
    Injective (fderiv ℝ (isotopyAnnulusMap K Φ) p) :=
  sphereAnnulus_fderiv_injective (isotopyFamily_smooth K Φ) (isotopyFamily_spatial_deriv_injective K Φ) hp

theorem isotopyAnnulusMap_injective : Injective (isotopyAnnulusMap K Φ) :=
  sphereAnnulus_injective (isotopyFamily_slices_injective K Φ)

@[simp] theorem isotopyAnnulusMap_norm (p : E2) : ‖isotopyAnnulusMap K Φ p‖ = ‖p‖ :=
  sphereAnnulus_norm _ p

theorem isotopyAnnulusMap_source {p : E2} (hp : ‖p‖ ≤ (5 / 8 : ℝ)) :
    isotopyAnnulusMap K Φ p = ‖p‖ • ambientKnot K (polarCircle p) := by
  simp only [isotopyAnnulusMap, sphereAnnulus, sphereCylinder, sphereAmbient, polarData,
    isotopyFamily, isotopyTime_source hp, TauCeti.Diffeotopy.apply_zero, ambientKnot]

theorem isotopyAnnulusMap_target {p : E2} (hp : (7 / 8 : ℝ) ≤ ‖p‖) :
    isotopyAnnulusMap K Φ p = ‖p‖ • ambientKnot (K.transDiffeomorph Φ.final) (polarCircle p) := by
  simp only [isotopyAnnulusMap, sphereAnnulus, sphereCylinder, sphereAmbient, polarData,
    isotopyFamily, isotopyTime_target hp, ambientKnot,
    TauCeti.SmoothEmbedding.transDiffeomorph_apply, TauCeti.Diffeotopy.final_apply]

/-- Literal radial knot map used as the proved comparison map at the seam. -/
def radialKnotMap (J : Representative) (p : E2) : E4 := ‖p‖ • ambientKnot J (polarCircle p)

theorem radialKnotMap_contDiffAt (J : Representative) {p : E2} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (radialKnotMap J) p := by
  change ContDiffAt ℝ ∞ (sphereAnnulus (fun q : ℝ × Circle => J q.2)) p
  exact sphereAnnulus_contDiffAt (J.contMDiff.comp contMDiff_snd) hp

theorem radialKnotMap_fderiv_injective (J : Representative) {p : E2} (hp : p ≠ 0) :
    Injective (fderiv ℝ (radialKnotMap J) p) := by
  change Injective (fderiv ℝ (sphereAnnulus (fun q : ℝ × Circle => J q.2)) p)
  exact sphereAnnulus_fderiv_injective (J.contMDiff.comp contMDiff_snd)
    (fun _ z => ambientRepresentative_mvfderiv_injective J z) hp

variable {K : Representative}

/-- Literal zero-crossing extension of the supplied actual disk. -/
def isotopyAttachedMap (D : ImmersedDisk K) (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3) (p : E2) : E4 :=
  if ‖p‖ ≤ (1 / 2 : ℝ) then rescaledDiskMap D (1 / 2) p else isotopyAnnulusMap K Φ p

theorem isotopyAttachedMap_eventually_rescaled_of_lt (D : ImmersedDisk K)
    (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3) {p : E2} (hp : ‖p‖ < (1 / 2 : ℝ)) :
    isotopyAttachedMap D Φ =ᶠ[𝓝 p] rescaledDiskMap D (1 / 2) := by
  have hn : {x : E2 | ‖x‖ < (1 / 2 : ℝ)} ∈ 𝓝 p :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hp
  filter_upwards [hn] with x hx
  simp only [isotopyAttachedMap, ite_eq_left hx.le]

theorem isotopyAttachedMap_eventually_annulus_of_gt (D : ImmersedDisk K)
    (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3) {p : E2} (hp : (1 / 2 : ℝ) < ‖p‖) :
    isotopyAttachedMap D Φ =ᶠ[𝓝 p] isotopyAnnulusMap K Φ := by
  have hn : {x : E2 | (1 / 2 : ℝ) < ‖x‖} ∈ 𝓝 p :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hp
  filter_upwards [hn] with x hx
  simp only [isotopyAttachedMap, ite_eq_right (not_le.mpr hx)]

/-- Actual selected-map equality on a whole seam neighborhood uses only the inward disk collar. -/
theorem isotopyAttachedMap_eventually_radial_at_seam (D : ImmersedDisk K)
    (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3) {p : E2} (hp : ‖p‖ = 1 / 2) :
    isotopyAttachedMap D Φ =ᶠ[𝓝 p] radialKnotMap K := by
  have hlo : (1 / 2 : ℝ) * (1 - D.collarWidth) < ‖p‖ := by
    rw [hp]
    nlinarith [D.collarWidth_pos]
  have hhi : ‖p‖ < (5 / 8 : ℝ) := by rw [hp]; norm_num
  have hn : {x : E2 | (1 / 2 : ℝ) * (1 - D.collarWidth) < ‖x‖ ∧ ‖x‖ < 5 / 8} ∈ 𝓝 p :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hlo, hhi⟩
  filter_upwards [hn] with x hx
  have hx0 : x ≠ 0 := by
    have hb : 0 < (1 / 2 : ℝ) * (1 - D.collarWidth) := by nlinarith [D.collarWidth_lt_one]
    exact norm_pos_iff.mp (hb.trans hx.1)
  unfold isotopyAttachedMap
  split_ifs with hi
  · exact rescaledDiskMap_eq_radial D (by norm_num) hx0 ⟨hx.1.le, hi⟩
  · exact isotopyAnnulusMap_source K Φ hx.2.le

/-- The zero-crossing attachment is a genuine globally C∞ Euclidean map. -/
theorem isotopyAttachedMap_smooth (D : ImmersedDisk K) (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3) :
    ContDiff ℝ ∞ (isotopyAttachedMap D Φ) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  rcases lt_trichotomy ‖p‖ (1 / 2 : ℝ) with hp | hp | hp
  · exact (rescaledDiskMap_smooth D (1 / 2)).contDiffAt.congr_of_eventuallyEq
      (isotopyAttachedMap_eventually_rescaled_of_lt D Φ hp)
  · have hp0 : p ≠ 0 := by apply norm_pos_iff.mp; rw [hp]; norm_num
    exact (radialKnotMap_contDiffAt K hp0).congr_of_eventuallyEq
      (isotopyAttachedMap_eventually_radial_at_seam D Φ hp)
  · have hp0 : p ≠ 0 := norm_pos_iff.mp (by linarith)
    exact (isotopyAnnulusMap_contDiffAt K Φ hp0).congr_of_eventuallyEq
      (isotopyAttachedMap_eventually_annulus_of_gt D Φ hp)

theorem isotopyAttachedMap_fderiv_injective (D : ImmersedDisk K)
    (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3) (p : E2) :
    Injective (fderiv ℝ (isotopyAttachedMap D Φ) p) := by
  rcases lt_trichotomy ‖p‖ (1 / 2 : ℝ) with hp | hp | hp
  · rw [(isotopyAttachedMap_eventually_rescaled_of_lt D Φ hp).fderiv_eq]
    exact rescaledDiskMap_regular D (by norm_num) p
      (by simpa [smallClosedDisk, Metric.mem_closedBall, dist_zero_right] using hp.le)
  · rw [(isotopyAttachedMap_eventually_radial_at_seam D Φ hp).fderiv_eq]
    have hp0 : p ≠ 0 := by apply norm_pos_iff.mp; rw [hp]; norm_num
    exact radialKnotMap_fderiv_injective K hp0
  · rw [(isotopyAttachedMap_eventually_annulus_of_gt D Φ hp).fderiv_eq]
    have hp0 : p ≠ 0 := norm_pos_iff.mp (by linarith)
    exact isotopyAnnulusMap_fderiv_injective K Φ hp0

theorem isotopyAttachedMap_interior_norm_lt_one (D : ImmersedDisk K)
    (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3) (p : E2) (hp : p ∈ interiorD2) :
    ‖isotopyAttachedMap D Φ p‖ < 1 := by
  have hn : ‖p‖ < 1 := by simpa [interiorD2, Metric.mem_ball, dist_zero_right] using hp
  unfold isotopyAttachedMap
  split_ifs with hi
  · have hs := rescaledDiskMap_closed_norm_le D (by norm_num : (0 : ℝ) < 1 / 2) p
      (by simpa [smallClosedDisk, Metric.mem_closedBall, dist_zero_right] using hi)
    linarith
  · simpa only [isotopyAnnulusMap_norm] using hn

theorem isotopyAttachedMap_outer_collar (D : ImmersedDisk K)
    (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3) (ρ : ℝ) (hρ : ρ ∈ Icc (7 / 8 : ℝ) 1) (z : Circle) :
    isotopyAttachedMap D Φ (ρ • circlePoint z) = ρ • ambientKnot (K.transDiffeomorph Φ.final) z := by
  have hρpos : 0 < ρ := by linarith [hρ.1]
  have hn : ‖ρ • circlePoint z‖ = ρ := by
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos hρpos]
  rw [isotopyAttachedMap, ite_eq_right (by rw [hn]; linarith [hρ.1]),
    isotopyAnnulusMap_target K Φ (by rw [hn]; exact hρ.1), hn, polarCircle_radial hρpos]

theorem isotopyAttachedMap_eq_rescaled (D : ImmersedDisk K)
    (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3) {p : E2} (hp : ‖p‖ ≤ (1 / 2 : ℝ)) :
    isotopyAttachedMap D Φ p = rescaledDiskMap D (1 / 2) p := by
  simp only [isotopyAttachedMap, ite_eq_left hp]

theorem isotopyAttachedMap_eq_annulus (D : ImmersedDisk K)
    (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3) {p : E2} (hp : (1 / 2 : ℝ) ≤ ‖p‖) :
    isotopyAttachedMap D Φ p = isotopyAnnulusMap K Φ p := by
  by_cases hi : ‖p‖ ≤ (1 / 2 : ℝ)
  · have he : ‖p‖ = (1 / 2 : ℝ) := le_antisymm hi hp
    have hp0 : p ≠ 0 := by apply norm_pos_iff.mp; rw [he]; norm_num
    rw [isotopyAttachedMap_eq_rescaled D Φ hi,
      rescaledDiskMap_eq_radial D (by norm_num) hp0,
      isotopyAnnulusMap_source K Φ (by rw [he]; norm_num)]
    constructor
    · rw [he]
      nlinarith [D.collarWidth_pos]
    · exact hi
  · simp only [isotopyAttachedMap, ite_eq_right hi]

/-- Actual norm separation excludes all mixed old-disk/annulus pairs. -/
theorem rescaledDiskMap_ne_isotopyAnnulusMap (D : ImmersedDisk K)
    (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3) (p q : E2)
    (hp : ‖p‖ < (1 / 2 : ℝ)) (hq : (1 / 2 : ℝ) ≤ ‖q‖) :
    rescaledDiskMap D (1 / 2) p ≠ isotopyAnnulusMap K Φ q := by
  intro heq
  have hlt := rescaledDiskMap_interior_norm_lt D (by norm_num : (0 : ℝ) < 1 / 2) p
    (by simpa [smallInteriorDisk, Metric.mem_ball, dist_zero_right] using hp)
  rw [heq, isotopyAnnulusMap_norm] at hlt
  exact (not_lt_of_ge hq) hlt

theorem isotopyAttachedMap_same_region (D : ImmersedDisk K)
    (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3) (p q : E2)
    (heq : isotopyAttachedMap D Φ p = isotopyAttachedMap D Φ q) :
    ‖p‖ < (1 / 2 : ℝ) ↔ ‖q‖ < (1 / 2 : ℝ) := by
  have implication : ∀ x y : E2, isotopyAttachedMap D Φ x = isotopyAttachedMap D Φ y →
      ‖x‖ < (1 / 2 : ℝ) → ‖y‖ < (1 / 2 : ℝ) := by
    intro x y he hx
    by_contra hy
    rw [isotopyAttachedMap_eq_rescaled D Φ hx.le, isotopyAttachedMap_eq_annulus D Φ (not_lt.mp hy)] at he
    exact rescaledDiskMap_ne_isotopyAnnulusMap D Φ x y hx (not_lt.mp hy) he
  exact ⟨implication p q heq, implication q p heq.symm⟩

/-- Every actual distinct coincident pair remains in the rescaled old disk. -/
theorem isotopyAttachedMap_distinct_pair_inner (D : ImmersedDisk K)
    (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3) (p q : E2) (hpq : p ≠ q)
    (heq : isotopyAttachedMap D Φ p = isotopyAttachedMap D Φ q) :
    ‖p‖ < (1 / 2 : ℝ) ∧ ‖q‖ < (1 / 2 : ℝ) := by
  by_cases hi : ‖p‖ < (1 / 2 : ℝ)
  · exact ⟨hi, (isotopyAttachedMap_same_region D Φ p q heq).mp hi⟩
  · have hqi : (1 / 2 : ℝ) ≤ ‖q‖ := not_lt.mp
      (fun h => hi ((isotopyAttachedMap_same_region D Φ p q heq).mpr h))
    rw [isotopyAttachedMap_eq_annulus D Φ (not_lt.mp hi), isotopyAttachedMap_eq_annulus D Φ hqi] at heq
    exact (hpq (isotopyAnnulusMap_injective K Φ heq)).elim

/-- No actual triple preimages are introduced by the isotopy annulus. -/
theorem isotopyAttachedMap_noTriple (D : ImmersedDisk K) (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3)
    (p q r : E2) (hpq : isotopyAttachedMap D Φ p = isotopyAttachedMap D Φ q)
    (hpr : isotopyAttachedMap D Φ p = isotopyAttachedMap D Φ r) : p = q ∨ p = r ∨ q = r := by
  by_cases hpeq : p = q
  · exact Or.inl hpeq
  by_cases hpreq : p = r
  · exact Or.inr (Or.inl hpreq)
  have hi := isotopyAttachedMap_distinct_pair_inner D Φ p q hpeq hpq
  have hri := (isotopyAttachedMap_distinct_pair_inner D Φ p r hpreq hpr).2
  rw [isotopyAttachedMap_eq_rescaled D Φ hi.1.le, isotopyAttachedMap_eq_rescaled D Φ hi.2.le] at hpq
  rw [isotopyAttachedMap_eq_rescaled D Φ hi.1.le, isotopyAttachedMap_eq_rescaled D Φ hri.le] at hpr
  exact rescaledDiskMap_noTriple D (by norm_num) p q r
    (by simpa [smallInteriorDisk, Metric.mem_ball, dist_zero_right] using hi.1)
    (by simpa [smallInteriorDisk, Metric.mem_ball, dist_zero_right] using hi.2)
    (by simpa [smallInteriorDisk, Metric.mem_ball, dist_zero_right] using hri) hpq hpr

/-- Actual derivative determinants at every double pair are exactly the old rescaled ones. -/
theorem isotopyAttachedMap_doublePointDeterminant_eq (D : ImmersedDisk K)
    (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3) (p q : E2) (hpq : p ≠ q)
    (heq : isotopyAttachedMap D Φ p = isotopyAttachedMap D Φ q) :
    doublePointDeterminant (isotopyAttachedMap D Φ) p q =
      doublePointDeterminant (rescaledDiskMap D (1 / 2)) p q := by
  have hi := isotopyAttachedMap_distinct_pair_inner D Φ p q hpq heq
  exact doublePointDeterminant_eq_of_fderiv_eq p q
    (isotopyAttachedMap_eventually_rescaled_of_lt D Φ hi.1).fderiv_eq
    (isotopyAttachedMap_eventually_rescaled_of_lt D Φ hi.2).fderiv_eq

theorem isotopyAttachedMap_transverse (D : ImmersedDisk K)
    (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3) (p q : E2) (hpq : p ≠ q)
    (heq : isotopyAttachedMap D Φ p = isotopyAttachedMap D Φ q) :
    doublePointDeterminant (isotopyAttachedMap D Φ) p q ≠ 0 := by
  have hi := isotopyAttachedMap_distinct_pair_inner D Φ p q hpq heq
  rw [isotopyAttachedMap_doublePointDeterminant_eq D Φ p q hpq heq]
  rw [isotopyAttachedMap_eq_rescaled D Φ hi.1.le, isotopyAttachedMap_eq_rescaled D Φ hi.2.le] at heq
  exact rescaledDiskMap_transverse D (by norm_num) p q
    (by simpa [smallInteriorDisk, Metric.mem_ball, dist_zero_right] using hi.1)
    (by simpa [smallInteriorDisk, Metric.mem_ball, dist_zero_right] using hi.2) hpq heq

/-- The actual isotopy attachment has precisely the old rescaled double image set. -/
theorem isotopyAttachedMap_doubleImages (D : ImmersedDisk K)
    (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3) :
    doubleImages (isotopyAttachedMap D Φ) = smallDoubleImages D (1 / 2) := by
  ext x
  constructor
  · rintro ⟨p, hp, q, hq, hpq, hpx, hqx⟩
    have hi := isotopyAttachedMap_distinct_pair_inner D Φ p q hpq (hpx.trans hqx.symm)
    refine ⟨p, ?_, q, ?_, hpq, ?_, ?_⟩
    · simpa [smallInteriorDisk, Metric.mem_ball, dist_zero_right] using hi.1
    · simpa [smallInteriorDisk, Metric.mem_ball, dist_zero_right] using hi.2
    · rwa [isotopyAttachedMap_eq_rescaled D Φ hi.1.le] at hpx
    · rwa [isotopyAttachedMap_eq_rescaled D Φ hi.2.le] at hqx
  · rintro ⟨p, hp, q, hq, hpq, hpx, hqx⟩
    have hpi : ‖p‖ < (1 / 2 : ℝ) := by simpa [smallInteriorDisk, Metric.mem_ball, dist_zero_right] using hp
    have hqi : ‖q‖ < (1 / 2 : ℝ) := by simpa [smallInteriorDisk, Metric.mem_ball, dist_zero_right] using hq
    refine ⟨p, ?_, q, ?_, hpq, ?_, ?_⟩
    · simpa [interiorD2, Metric.mem_ball, dist_zero_right] using (show ‖p‖ < 1 by linarith)
    · simpa [interiorD2, Metric.mem_ball, dist_zero_right] using (show ‖q‖ < 1 by linarith)
    · rw [isotopyAttachedMap_eq_rescaled D Φ hpi.le]
      exact hpx
    · rw [isotopyAttachedMap_eq_rescaled D Φ hqi.le]
      exact hqx

theorem isotopyAttachedMap_doubleImages_finite (D : ImmersedDisk K)
    (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3) : (doubleImages (isotopyAttachedMap D Φ)).Finite := by
  rw [isotopyAttachedMap_doubleImages]
  exact smallDoubleImages_finite D (by norm_num)

theorem isotopyAttachedMap_doubleImages_ncard (D : ImmersedDisk K)
    (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3) :
    (doubleImages (isotopyAttachedMap D Φ)).ncard = totalDoublePointCount D := by
  rw [isotopyAttachedMap_doubleImages, smallDoubleImages_ncard D (by norm_num)]

/-- Actual positive double images with preimages in the rescaled open disk. -/
def smallPositiveDoubleImages (D : ImmersedDisk K) (a : ℝ) : Set E4 :=
  {x | ∃ p ∈ smallInteriorDisk a, ∃ q ∈ smallInteriorDisk a,
    p ≠ q ∧ rescaledDiskMap D a p = x ∧ rescaledDiskMap D a q = x ∧
      0 < doublePointDeterminant (rescaledDiskMap D a) p q}

/-- The actual positive image set transports literally under positive equal source/target scaling. -/
theorem smallPositiveDoubleImages_eq_image (D : ImmersedDisk K) {a : ℝ} (ha : 0 < a) :
    smallPositiveDoubleImages D a = (fun x : E4 => a • x) '' positiveDoubleImages D.map := by
  ext x
  constructor
  · rintro ⟨p, hp, q, hq, hpq, hpx, hqx, hpos⟩
    refine ⟨D.map (a⁻¹ • p), ?_, hpx⟩
    refine ⟨a⁻¹ • p, (inv_smul_mem_interiorD2_iff ha p).mpr hp,
      a⁻¹ • q, (inv_smul_mem_interiorD2_iff ha q).mpr hq, ?_, rfl, ?_, ?_⟩
    · intro h
      exact hpq (smul_right_injective E2 (inv_ne_zero ha.ne') h)
    · exact smul_right_injective E4 ha.ne' (hqx.trans hpx.symm)
    · rwa [rescaledDiskMap_doublePointDeterminant D ha.ne'] at hpos
  · rintro ⟨y, ⟨p, hp, q, hq, hpq, hpy, hqy, hpos⟩, rfl⟩
    refine ⟨a • p, ?_, a • q, ?_, ?_, ?_, ?_, ?_⟩
    · apply (inv_smul_mem_interiorD2_iff ha (a • p)).mp
      simpa only [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] using hp
    · apply (inv_smul_mem_interiorD2_iff ha (a • q)).mp
      simpa only [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] using hq
    · intro h
      exact hpq (smul_right_injective E2 ha.ne' h)
    · simp [rescaledDiskMap, smul_smul, ha.ne', hpy]
    · simp [rescaledDiskMap, smul_smul, ha.ne', hqy]
    · rw [rescaledDiskMap_doublePointDeterminant D ha.ne']
      simpa only [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] using hpos

theorem smallPositiveDoubleImages_ncard (D : ImmersedDisk K) {a : ℝ} (ha : 0 < a) :
    (smallPositiveDoubleImages D a).ncard = positiveDoublePointCount D := by
  rw [smallPositiveDoubleImages_eq_image D ha,
    Set.ncard_image_of_injective _ (smul_right_injective E4 ha.ne')]
  rfl

/-- The actual positive double-image set is also exactly the preserved old set. -/
theorem isotopyAttachedMap_positiveDoubleImages (D : ImmersedDisk K)
    (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3) :
    positiveDoubleImages (isotopyAttachedMap D Φ) = smallPositiveDoubleImages D (1 / 2) := by
  ext x
  constructor
  · rintro ⟨p, hp, q, hq, hpq, hpx, hqx, hpos⟩
    have heq := hpx.trans hqx.symm
    have hi := isotopyAttachedMap_distinct_pair_inner D Φ p q hpq heq
    have hdet := isotopyAttachedMap_doublePointDeterminant_eq D Φ p q hpq heq
    refine ⟨p, ?_, q, ?_, hpq, ?_, ?_, ?_⟩
    · simpa [smallInteriorDisk, Metric.mem_ball, dist_zero_right] using hi.1
    · simpa [smallInteriorDisk, Metric.mem_ball, dist_zero_right] using hi.2
    · rwa [isotopyAttachedMap_eq_rescaled D Φ hi.1.le] at hpx
    · rwa [isotopyAttachedMap_eq_rescaled D Φ hi.2.le] at hqx
    · rwa [hdet] at hpos
  · rintro ⟨p, hp, q, hq, hpq, hpx, hqx, hpos⟩
    have hpi : ‖p‖ < (1 / 2 : ℝ) := by simpa [smallInteriorDisk, Metric.mem_ball, dist_zero_right] using hp
    have hqi : ‖q‖ < (1 / 2 : ℝ) := by simpa [smallInteriorDisk, Metric.mem_ball, dist_zero_right] using hq
    have hp' : isotopyAttachedMap D Φ p = x := (isotopyAttachedMap_eq_rescaled D Φ hpi.le).trans hpx
    have hq' : isotopyAttachedMap D Φ q = x := (isotopyAttachedMap_eq_rescaled D Φ hqi.le).trans hqx
    refine ⟨p, ?_, q, ?_, hpq, hp', hq', ?_⟩
    · simpa [interiorD2, Metric.mem_ball, dist_zero_right] using (show ‖p‖ < 1 by linarith)
    · simpa [interiorD2, Metric.mem_ball, dist_zero_right] using (show ‖q‖ < 1 by linarith)
    · rw [isotopyAttachedMap_doublePointDeterminant_eq D Φ p q hpq (hp'.trans hq'.symm)]
      exact hpos

theorem isotopyAttachedMap_positiveDoubleImages_ncard (D : ImmersedDisk K)
    (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3) :
    (positiveDoubleImages (isotopyAttachedMap D Φ)).ncard = positiveDoublePointCount D := by
  rw [isotopyAttachedMap_positiveDoubleImages, smallPositiveDoubleImages_ncard D (by norm_num)]

/-- The actually constructed disk spanning the final sphere-diffeotopy image of the knot. -/
def isotopyDisk (D : ImmersedDisk K) (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3) :
    ImmersedDisk (K.transDiffeomorph Φ.final) where
  map := isotopyAttachedMap D Φ
  smooth := isotopyAttachedMap_smooth D Φ
  regular := fun p _ => isotopyAttachedMap_fderiv_injective D Φ p
  interior_mem := isotopyAttachedMap_interior_norm_lt_one D Φ
  collarWidth := 1 / 8
  collarWidth_pos := by norm_num
  collarWidth_lt_one := by norm_num
  collar_eq := by
    intro ρ hρ z
    apply isotopyAttachedMap_outer_collar D Φ ρ _ z
    norm_num at hρ ⊢
    exact hρ
  noTriple := fun p _ q _ r _ hpq hpr => isotopyAttachedMap_noTriple D Φ p q r hpq hpr
  transverse := fun p _ q _ hpq heq => isotopyAttachedMap_transverse D Φ p q hpq heq
  finiteDoubleImages := isotopyAttachedMap_doubleImages_finite D Φ

theorem isotopyDisk_totalDoublePointCount (D : ImmersedDisk K)
    (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3) :
    totalDoublePointCount (isotopyDisk D Φ) = totalDoublePointCount D :=
  isotopyAttachedMap_doubleImages_ncard D Φ

theorem isotopyDisk_positiveDoublePointCount (D : ImmersedDisk K)
    (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3) :
    positiveDoublePointCount (isotopyDisk D Φ) = positiveDoublePointCount D :=
  isotopyAttachedMap_positiveDoubleImages_ncard D Φ

/-- Actual zero-crossing transport with both actual double-image counts preserved. -/
theorem exists_disk_after_diffeotopy (D : ImmersedDisk K)
    (Φ : TauCeti.Diffeotopy (𝓡 3) ∞ S3) :
    ∃ D' : ImmersedDisk (K.transDiffeomorph Φ.final),
      totalDoublePointCount D' = totalDoublePointCount D ∧
      positiveDoublePointCount D' = positiveDoublePointCount D :=
  ⟨isotopyDisk D Φ, isotopyDisk_totalDoublePointCount D Φ, isotopyDisk_positiveDoublePointCount D Φ⟩

end KnotHolonomy.Geometry.CollaredIsotopyAttachment



