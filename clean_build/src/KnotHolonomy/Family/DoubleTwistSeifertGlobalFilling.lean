import KnotHolonomy.Family.DoubleTwistSeifertGlobalBridgeCut
import KnotHolonomy.Geometry.CircleCosineArc
import KnotHolonomy.Geometry.TwoSheetCircleIsotopy
import KnotHolonomy.Geometry.DiskMobius
import KnotHolonomy.Geometry.StandardDiskSpaceImmersion

/-!
# An actual isolated standard-disk filling of the global Seifert circle

A literal two-sheet movie of the frozen none circle supplies a genuine
compactly supported ambient diffeotopy.  Its inverse takes the explicitly
rotated rational Mobius disk to a disk with exactly the original parametrized
boundary.  This module makes no band-separation, surface, or genus assertion.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace KnotHolonomy.Family.DoubleTwistSeifertGlobalFilling
open SmoothTwistBox DoubleTwistSeifertGlobalBridgeCut
open DoubleTwistSeifertCircles
open KnotHolonomy.Geometry
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Dots.SharedGeometry StandardDiskManifold
attribute [local instance] diskChartedSpace disk_isManifold diskCompactSpace diskPathConnectedSpace

/-- Actual none-circle angular speed from the actual sum of Euclidean arclengths. -/
def omega (m : ℕ) (hm : 0 < m) : ℝ := 2 * Real.pi / (data m hm).period
def alphaR (m : ℕ) (hm : 0 < m) : ℝ := omega m hm * rightClock m hm
def alphaL (m : ℕ) (hm : 0 < m) : ℝ := omega m hm * leftClock m hm
def beta (m : ℕ) (hm : 0 < m) : ℝ := (alphaR m hm + alphaL m hm) / 2
def gamma (m : ℕ) (hm : 0 < m) : ℝ := (alphaL m hm - alphaR m hm) / 2
def boostCos (m : ℕ) (hm : 0 < m) : ℝ := Real.cos (gamma m hm)
def boostSin (m : ℕ) (hm : 0 < m) : ℝ := Real.sin (gamma m hm)

theorem omega_pos (m : ℕ) (hm : 0 < m) : 0 < omega m hm :=
  div_pos (by positivity) (data m hm).period_pos

theorem alphaR_pos (m : ℕ) (hm : 0 < m) : 0 < alphaR m hm :=
  mul_pos (omega_pos m hm) (rightClock_pos m hm)

theorem alphaR_lt_alphaL (m : ℕ) (hm : 0 < m) : alphaR m hm < alphaL m hm :=
  mul_lt_mul_of_pos_left (rightClock_lt_leftClock m hm) (omega_pos m hm)

theorem alphaL_lt_two_pi (m : ℕ) (hm : 0 < m) : alphaL m hm < 2 * Real.pi := by
  calc
    _ < omega m hm * (data m hm).period := mul_lt_mul_of_pos_left (leftClock_lt_period m hm) (omega_pos m hm)
    _ = _ := div_mul_cancel₀ _ (data m hm).period_pos.ne'

theorem gamma_pos (m : ℕ) (hm : 0 < m) : 0 < gamma m hm := by
  dsimp [gamma]
  linarith [alphaR_lt_alphaL m hm]

theorem gamma_lt_pi (m : ℕ) (hm : 0 < m) : gamma m hm < Real.pi := by
  dsimp [gamma]
  linarith [alphaR_pos m hm, alphaL_lt_two_pi m hm]

theorem boostSin_pos (m : ℕ) (hm : 0 < m) : 0 < boostSin m hm :=
  Real.sin_pos_of_pos_of_lt_pi (gamma_pos m hm) (gamma_lt_pi m hm)

theorem boost_coordinates_sq (m : ℕ) (hm : 0 < m) : boostCos m hm ^ 2 + boostSin m hm ^ 2 = 1 := by
  dsimp [boostCos, boostSin]
  nlinarith [Real.sin_sq_add_cos_sq (gamma m hm)]

/-- Literal source rotation followed by the actual rational Circle diffeomorphism. -/
def sourceDiffeomorph (m : ℕ) (hm : 0 < m) : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle :=
  (TauCeti.circleRotationHom (Circle.exp (-beta m hm))).trans
    (CircleMobius.diffeomorph (boostCos m hm) (boostSin m hm)
      (boost_coordinates_sq m hm) (boostSin_pos m hm))

@[simp] theorem sourceDiffeomorph_scaled_exp (m : ℕ) (hm : 0 < m) (t : ℝ) :
    sourceDiffeomorph m hm (Circle.exp (omega m hm * t)) =
      CircleMobius.map (boostCos m hm) (boostSin m hm) (boost_coordinates_sq m hm) (boostSin_pos m hm)
        (Circle.exp (omega m hm * t - beta m hm)) := by
  change CircleMobius.map (boostCos m hm) (boostSin m hm) (boost_coordinates_sq m hm) (boostSin_pos m hm)
    (Circle.exp (-beta m hm) * Circle.exp (omega m hm * t)) = _
  rw [← Circle.exp_add]
  congr 2
  ring

theorem scaled_angle_mem_Ico (m : ℕ) (hm : 0 < m) {t : ℝ} (ht : t ∈ Ico 0 (data m hm).period) :
    omega m hm * t ∈ Ico 0 (2 * Real.pi) := by
  constructor
  · exact mul_nonneg (omega_pos m hm).le ht.1
  · calc
      _ < omega m hm * (data m hm).period := mul_lt_mul_of_pos_left ht.2 (omega_pos m hm)
      _ = _ := div_mul_cancel₀ _ (data m hm).period_pos.ne'

theorem source_re_pos_scaled_iff (m : ℕ) (hm : 0 < m) (t : ℝ) (ht : t ∈ Ico 0 (data m hm).period) :
    0 < (sourceDiffeomorph m hm (Circle.exp (omega m hm * t)) : ℂ).re ↔
      rightClock m hm < t ∧ t < leftClock m hm := by
  rw [sourceDiffeomorph_scaled_exp, CircleMobius.map_re_pos_iff, CircleMobius.exp_re]
  change Real.cos ((alphaL m hm - alphaR m hm) / 2) <
    Real.cos (omega m hm * t - (alphaR m hm + alphaL m hm) / 2) ↔ _
  rw [CircleCosineArc.cos_gt_iff _ _ _ (alphaR_pos m hm) (alphaR_lt_alphaL m hm)
    (alphaL_lt_two_pi m hm) (scaled_angle_mem_Ico m hm ht)]
  simp only [alphaR, alphaL, mul_lt_mul_iff_of_pos_left (omega_pos m hm)]

theorem source_re_neg_scaled_iff (m : ℕ) (hm : 0 < m) (t : ℝ) (ht : t ∈ Ico 0 (data m hm).period) :
    (sourceDiffeomorph m hm (Circle.exp (omega m hm * t)) : ℂ).re < 0 ↔
      t < rightClock m hm ∨ leftClock m hm < t := by
  rw [sourceDiffeomorph_scaled_exp, CircleMobius.map_re_neg_iff, CircleMobius.exp_re]
  change Real.cos (omega m hm * t - (alphaR m hm + alphaL m hm) / 2) <
    Real.cos ((alphaL m hm - alphaR m hm) / 2) ↔ _
  rw [CircleCosineArc.cos_lt_iff _ _ _ (alphaR_pos m hm) (alphaR_lt_alphaL m hm)
    (alphaL_lt_two_pi m hm) (scaled_angle_mem_Ico m hm ht)]
  simp only [alphaR, alphaL, mul_lt_mul_iff_of_pos_left (omega_pos m hm)]

theorem source_re_zero_scaled_iff (m : ℕ) (hm : 0 < m) (t : ℝ) (ht : t ∈ Ico 0 (data m hm).period) :
    (sourceDiffeomorph m hm (Circle.exp (omega m hm * t)) : ℂ).re = 0 ↔
      t = rightClock m hm ∨ t = leftClock m hm := by
  rw [sourceDiffeomorph_scaled_exp, CircleMobius.map_re_zero_iff, CircleMobius.exp_re]
  change Real.cos (omega m hm * t - (alphaR m hm + alphaL m hm) / 2) =
    Real.cos ((alphaL m hm - alphaR m hm) / 2) ↔ _
  rw [CircleCosineArc.cos_eq_iff _ _ _ (alphaR_pos m hm) (alphaR_lt_alphaL m hm)
    (alphaL_lt_two_pi m hm) (scaled_angle_mem_Ico m hm ht)]
  simp only [alphaR, alphaL, mul_right_inj' (omega_pos m hm).ne']

theorem curve_above_of_source_re_pos (m : ℕ) (hm : 0 < m) (z : Circle)
    (hz : 0 < (sourceDiffeomorph m hm z : ℂ).re) : 3 < spatialCurve m hm z 1 := by
  obtain ⟨t, ht, he⟩ := scaled_exp_surjective_Ico m hm z
  rw [← he] at hz ⊢
  exact (circle_height_gt_three_scaled_iff m hm t ht).mpr ((source_re_pos_scaled_iff m hm t ht).mp hz)

theorem curve_below_of_source_re_neg (m : ℕ) (hm : 0 < m) (z : Circle)
    (hz : (sourceDiffeomorph m hm z : ℂ).re < 0) : spatialCurve m hm z 1 < 3 := by
  obtain ⟨t, ht, he⟩ := scaled_exp_surjective_Ico m hm z
  rw [← he] at hz ⊢
  exact (circle_height_lt_three_scaled_iff m hm t ht).mpr ((source_re_neg_scaled_iff m hm t ht).mp hz)

theorem source_re_zero_iff_cut (m : ℕ) (hm : 0 < m) (z : Circle) :
    (sourceDiffeomorph m hm z : ℂ).re = 0 ↔ z = rightPoint m hm ∨ z = leftPoint m hm := by
  obtain ⟨t, ht, he⟩ := scaled_exp_surjective_Ico m hm z
  rw [← he]
  change (sourceDiffeomorph m hm (Circle.exp (omega m hm * t)) : ℂ).re = 0 ↔ _
  rw [source_re_zero_scaled_iff m hm t ht]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · exact Or.inl (scaled_exp_injOn_Ico m hm ht (rightClock_mem_Ico m hm) h)
    · exact Or.inr (scaled_exp_injOn_Ico m hm ht (leftClock_mem_Ico m hm) h)

theorem right_clock_angle (m : ℕ) (hm : 0 < m) : omega m hm * rightClock m hm - beta m hm = -gamma m hm := by
  dsimp [beta, gamma, alphaR, alphaL]; ring

theorem left_clock_angle (m : ℕ) (hm : 0 < m) : omega m hm * leftClock m hm - beta m hm = gamma m hm := by
  dsimp [beta, gamma, alphaR, alphaL]; ring

theorem hasDerivAt_source_re_clock (m : ℕ) (hm : 0 < m) (t : ℝ) :
    HasDerivAt (fun u => (sourceDiffeomorph m hm (Circle.exp (omega m hm * u)) : ℂ).re)
      ((-boostSin m hm ^ 2 * Real.sin (omega m hm * t - beta m hm) /
        (1 - boostCos m hm * Real.cos (omega m hm * t - beta m hm)) ^ 2) * omega m hm) t := by
  have h := (CircleMobius.hasDerivAt_map_exp_re (boostCos m hm) (boostSin m hm)
    (boost_coordinates_sq m hm) (boostSin_pos m hm) (omega m hm * t - beta m hm)).scomp t
    (((hasDerivAt_id t).const_mul (omega m hm)).sub_const (beta m hm))
  simp only [sourceDiffeomorph_scaled_exp]
  simpa only [Function.comp_def, smul_eq_mul, id_eq, mul_one, one_mul, mul_comm] using h

theorem hasDerivAt_source_im_clock (m : ℕ) (hm : 0 < m) (t : ℝ) :
    HasDerivAt (fun u => (sourceDiffeomorph m hm (Circle.exp (omega m hm * u)) : ℂ).im)
      ((boostSin m hm * (Real.cos (omega m hm * t - beta m hm) - boostCos m hm) /
        (1 - boostCos m hm * Real.cos (omega m hm * t - beta m hm)) ^ 2) * omega m hm) t := by
  have h := (CircleMobius.hasDerivAt_map_exp_im (boostCos m hm) (boostSin m hm)
    (boost_coordinates_sq m hm) (boostSin_pos m hm) (omega m hm * t - beta m hm)).scomp t
    (((hasDerivAt_id t).const_mul (omega m hm)).sub_const (beta m hm))
  simp only [sourceDiffeomorph_scaled_exp]
  simpa only [Function.comp_def, smul_eq_mul, id_eq, mul_one, one_mul, mul_comm] using h

theorem hasDerivAt_source_re_right (m : ℕ) (hm : 0 < m) :
    HasDerivAt (fun u => (sourceDiffeomorph m hm (Circle.exp (omega m hm * u)) : ℂ).re)
      (omega m hm / boostSin m hm) (rightClock m hm) := by
  have h := hasDerivAt_source_re_clock m hm (rightClock m hm)
  rw [right_clock_angle, Real.sin_neg, Real.cos_neg] at h
  have hn := (boostSin_pos m hm).ne'
  have hd : 1 - boostCos m hm ^ 2 = boostSin m hm ^ 2 := by linarith [boost_coordinates_sq m hm]
  convert h using 1
  dsimp [boostCos, boostSin] at hd hn ⊢
  rw [← pow_two, hd]
  field_simp [hn]

theorem hasDerivAt_source_re_left (m : ℕ) (hm : 0 < m) :
    HasDerivAt (fun u => (sourceDiffeomorph m hm (Circle.exp (omega m hm * u)) : ℂ).re)
      (-(omega m hm / boostSin m hm)) (leftClock m hm) := by
  have h := hasDerivAt_source_re_clock m hm (leftClock m hm)
  rw [left_clock_angle] at h
  have hn := (boostSin_pos m hm).ne'
  have hd : 1 - boostCos m hm ^ 2 = boostSin m hm ^ 2 := by linarith [boost_coordinates_sq m hm]
  convert h using 1
  dsimp [boostCos, boostSin] at hd hn ⊢
  rw [← pow_two, hd]
  field_simp [hn]

theorem hasDerivAt_source_im_right (m : ℕ) (hm : 0 < m) :
    HasDerivAt (fun u => (sourceDiffeomorph m hm (Circle.exp (omega m hm * u)) : ℂ).im) 0 (rightClock m hm) := by
  simpa only [right_clock_angle, Real.cos_neg, boostCos, sub_self, mul_zero, zero_div, zero_mul] using
    hasDerivAt_source_im_clock m hm (rightClock m hm)

theorem hasDerivAt_source_im_left (m : ℕ) (hm : 0 < m) :
    HasDerivAt (fun u => (sourceDiffeomorph m hm (Circle.exp (omega m hm * u)) : ℂ).im) 0 (leftClock m hm) := by
  simpa only [left_clock_angle, boostCos, sub_self, mul_zero, zero_div, zero_mul] using
    hasDerivAt_source_im_clock m hm (leftClock m hm)


/-- Actual cut velocities use the proved positive physical-to-arclength clock. -/
theorem curve_cut_velocities (m : ℕ) (hm : 0 < m) :
    TwoSheetCircleIsotopy.CutVelocities (spatialCurve m hm) (sourceDiffeomorph m hm) := by
  intro z hz
  rcases (source_re_zero_iff_cut m hm z).mp hz with rfl | rfl
  · have hR := (hasDerivAt_source_re_right m hm).scomp_of_eq (DoubleTwistBaselineCut.rightCutClock m)
      (outerClock_hasDerivAt m hm _) rfl
    have hI := (hasDerivAt_source_im_right m hm).scomp_of_eq (DoubleTwistBaselineCut.rightCutClock m)
      (outerClock_hasDerivAt m hm _) rfl
    refine ⟨cutSource m hm, DoubleTwistBaselineCut.rightCutClock m, 1,
      outerClockSpeed m hm (DoubleTwistBaselineCut.rightCutClock m) * (omega m hm / boostSin m hm),
      cutSource_smooth m hm, rfl, spatialCurve_cutSource_height_hasDerivAt_right m hm, ?_, ?_, ?_⟩
    · simpa only [cutSource, omega, Function.comp_def, smul_eq_mul] using hR
    · simpa only [cutSource, omega, Function.comp_def, smul_eq_mul, mul_zero] using hI
    · simpa only [one_mul] using mul_pos (outerClockSpeed_pos m hm _) (div_pos (omega_pos m hm) (boostSin_pos m hm))
  · have hR := (hasDerivAt_source_re_left m hm).scomp_of_eq (DoubleTwistBaselineCut.leftCutClock m)
      (outerClock_hasDerivAt m hm _) rfl
    have hI := (hasDerivAt_source_im_left m hm).scomp_of_eq (DoubleTwistBaselineCut.leftCutClock m)
      (outerClock_hasDerivAt m hm _) rfl
    refine ⟨cutSource m hm, DoubleTwistBaselineCut.leftCutClock m, -1,
      outerClockSpeed m hm (DoubleTwistBaselineCut.leftCutClock m) * (-(omega m hm / boostSin m hm)),
      cutSource_smooth m hm, rfl, spatialCurve_cutSource_height_hasDerivAt_left m hm, ?_, ?_, ?_⟩
    · simpa only [cutSource, omega, Function.comp_def, smul_eq_mul] using hR
    · simpa only [cutSource, omega, Function.comp_def, smul_eq_mul, mul_zero] using hI
    · have hpos := mul_pos (outerClockSpeed_pos m hm (DoubleTwistBaselineCut.leftCutClock m))
        (div_pos (omega_pos m hm) (boostSin_pos m hm))
      simpa only [neg_one_mul, mul_neg, neg_neg] using hpos

def bridgeMovie (m : ℕ) (hm : 0 < m) : ℝ × Circle → Space :=
  TwoSheetCircleIsotopy.movie (spatialCurve m hm) (sourceDiffeomorph m hm)

theorem bridgeMovie_smooth (m : ℕ) (hm : 0 < m) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ (bridgeMovie m hm) :=
  TwoSheetCircleIsotopy.contMDiff_movie _ _ (spatialCurve_smooth m hm)

theorem bridgeMovie_isSmoothEmbedding (m : ℕ) (hm : 0 < m) {t : ℝ} (ht : t ∈ Icc 0 1) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun z => bridgeMovie m hm (t, z)) :=
  TwoSheetCircleIsotopy.movie_isSmoothEmbedding _ _ (spatialCurve_isSmoothEmbedding m hm)
    (spatialCurve_height m hm) (curve_above_of_source_re_pos m hm) (curve_below_of_source_re_neg m hm)
    (curve_cut_velocities m hm) ht

/-- Genuine compactly supported motion of the entire closed actual none circle. -/
theorem exists_ambientMotion (m : ℕ) (hm : 0 < m) :
    ∃ Φ : TauCeti.Diffeotopy 𝓘(ℝ, Space) ∞ Space, ∃ K : Set Space,
      IsCompact K ∧ (∀ (t : unitInterval) (y : Space), y ∉ K → Φ (t, y) = y) ∧
      ∀ z : Circle, Φ.final (spatialCurve m hm z) =
        ![0, 3 + (sourceDiffeomorph m hm z : ℂ).re, (sourceDiffeomorph m hm z : ℂ).im] := by
  obtain ⟨Φ, K, hK, hfix, hmove⟩ := exists_circle_endpoint_diffeotopy (bridgeMovie m hm)
    (bridgeMovie_smooth m hm) (fun _ ht => bridgeMovie_isSmoothEmbedding m hm ht)
  refine ⟨Φ, K, hK, hfix, ?_⟩
  intro z
  simpa only [bridgeMovie, TwoSheetCircleIsotopy.movie_zero _ _ (spatialCurve_height m hm),
    TwoSheetCircleIsotopy.movie_one] using hmove z

/-- Selected actual motion from the proved closed-circle extension. -/
def ambientMotion (m : ℕ) (hm : 0 < m) : TauCeti.Diffeotopy 𝓘(ℝ, Space) ∞ Space :=
  Classical.choose (exists_ambientMotion m hm)

def motionSupport (m : ℕ) (hm : 0 < m) : Set Space :=
  Classical.choose (Classical.choose_spec (exists_ambientMotion m hm))

theorem motionSupport_isCompact (m : ℕ) (hm : 0 < m) : IsCompact (motionSupport m hm) :=
  (Classical.choose_spec (Classical.choose_spec (exists_ambientMotion m hm))).1

theorem ambientMotion_fixed_off_support (m : ℕ) (hm : 0 < m) (t : unitInterval) (y : Space)
    (hy : y ∉ motionSupport m hm) : ambientMotion m hm (t, y) = y :=
  (Classical.choose_spec (Classical.choose_spec (exists_ambientMotion m hm))).2.1 t y hy

theorem ambientMotion_final_curve (m : ℕ) (hm : 0 < m) (z : Circle) :
    (ambientMotion m hm).final (spatialCurve m hm z) =
      ![0, 3 + (sourceDiffeomorph m hm z : ℂ).re, (sourceDiffeomorph m hm z : ℂ).im] :=
  (Classical.choose_spec (Classical.choose_spec (exists_ambientMotion m hm))).2.2 z

/-- Literal rational disk map and its genuine positive-denominator domain. -/
def diskMap (m : ℕ) (hm : 0 < m) : E2 → E2 :=
  DiskMobius.rotatedMap (boostCos m hm) (boostSin m hm) (Circle.exp (-beta m hm))

def extensionDomain (m : ℕ) (hm : 0 < m) : Set E2 :=
  DiskMobius.rotatedDomain (boostCos m hm) (Circle.exp (-beta m hm))

theorem extensionDomain_isOpen (m : ℕ) (hm : 0 < m) : IsOpen (extensionDomain m hm) :=
  DiskMobius.rotatedDomain_isOpen _ _

theorem closedD2_subset_extensionDomain (m : ℕ) (hm : 0 < m) : closedD2 ⊆ extensionDomain m hm :=
  DiskMobius.rotatedDomain_contains_closedD2 _ _ (boost_coordinates_sq m hm) (boostSin_pos m hm) _

theorem diskMap_smooth_on_domain (m : ℕ) (hm : 0 < m) :
    ContDiffOn ℝ ∞ (diskMap m hm) (extensionDomain m hm) := DiskMobius.rotatedMap_contDiffOn _ _ _

theorem diskMap_fderiv_injective (m : ℕ) (hm : 0 < m) (p : E2) (hp : p ∈ extensionDomain m hm) :
    Injective (fderiv ℝ (diskMap m hm) p) :=
  DiskMobius.rotatedMap_fderiv_injective _ _ (boost_coordinates_sq m hm) (boostSin_pos m hm) _ p hp

theorem diskMap_injOn_domain (m : ℕ) (hm : 0 < m) : InjOn (diskMap m hm) (extensionDomain m hm) := by
  intro p hp q hq heq
  have h := congrArg (DiskMobius.rotatedInverse (boostCos m hm) (boostSin m hm) (Circle.exp (-beta m hm))) heq
  simpa only [diskMap, DiskMobius.rotatedMap_left_inverse _ _ (boost_coordinates_sq m hm) (boostSin_pos m hm) _ p hp,
    DiskMobius.rotatedMap_left_inverse _ _ (boost_coordinates_sq m hm) (boostSin_pos m hm) _ q hq] using h

@[simp] theorem diskMap_boundary (m : ℕ) (hm : 0 < m) (z : Circle) :
    diskMap m hm (circlePoint z) = circlePoint (sourceDiffeomorph m hm z) :=
  DiskMobius.rotatedMap_boundary _ _ (boost_coordinates_sq m hm) (boostSin_pos m hm) _ z

/-- Actual linear yz-inclusion from Euclidean E2 into the native Pi-norm Space. -/
def yzLinear : E2 →L[ℝ] Space :=
  ContinuousLinearMap.pi (![0, EuclideanSpace.proj 0, EuclideanSpace.proj 1] : Fin 3 → E2 →L[ℝ] ℝ)

@[simp] theorem yzLinear_apply (p : E2) : yzLinear p = ![0, p 0, p 1] := by
  ext i
  fin_cases i <;> rfl

theorem yzLinear_injective : Injective yzLinear := by
  intro p q heq
  apply PiLp.ext
  intro i
  fin_cases i
  · exact congrFun heq 1
  · exact congrFun heq 2

def baseAmbient (m : ℕ) (hm : 0 < m) : E2 → Space :=
  StandardDiskSpaceImmersion.affineLift ![0, 3, 0] yzLinear (diskMap m hm)

@[simp] theorem baseAmbient_apply (m : ℕ) (hm : 0 < m) (p : E2) :
    baseAmbient m hm p = ![0, 3 + diskMap m hm p 0, diskMap m hm p 1] := by
  ext i
  fin_cases i <;> simp [baseAmbient, StandardDiskSpaceImmersion.affineLift]

theorem baseAmbient_smooth_on_domain (m : ℕ) (hm : 0 < m) :
    ContDiffOn ℝ ∞ (baseAmbient m hm) (extensionDomain m hm) :=
  StandardDiskSpaceImmersion.affineLift_contDiffOn _ _ _ _ (diskMap_smooth_on_domain m hm)

theorem baseAmbient_fderiv_injective (m : ℕ) (hm : 0 < m) (p : E2) (hp : p ∈ extensionDomain m hm) :
    Injective (fderiv ℝ (baseAmbient m hm) p) := by
  apply StandardDiskSpaceImmersion.affineLift_fderiv_injective _ _ yzLinear_injective _ p
    (((diskMap_smooth_on_domain m hm).contDiffAt ((extensionDomain_isOpen m hm).mem_nhds hp)).differentiableAt (by simp))
  exact diskMap_fderiv_injective m hm p hp

theorem baseAmbient_injOn_domain (m : ℕ) (hm : 0 < m) : InjOn (baseAmbient m hm) (extensionDomain m hm) :=
  StandardDiskSpaceImmersion.affineLift_injOn _ _ yzLinear_injective _ _ (diskMap_injOn_domain m hm)

/-- Literal open ambient filling formula. -/
def ambientFilling (m : ℕ) (hm : 0 < m) : E2 → Space :=
  (ambientMotion m hm).final.symm ∘ baseAmbient m hm

@[simp] theorem ambientFilling_apply (m : ℕ) (hm : 0 < m) (p : E2) :
    ambientFilling m hm p = (ambientMotion m hm).final.symm
      ![0, 3 + diskMap m hm p 0, diskMap m hm p 1] := by
  rw [ambientFilling, Function.comp_apply, baseAmbient_apply]

theorem ambientFilling_smooth_on_domain (m : ℕ) (hm : 0 < m) :
    ContDiffOn ℝ ∞ (ambientFilling m hm) (extensionDomain m hm) :=
  (ambientMotion m hm).final.symm.contMDiff.contDiff.comp_contDiffOn (baseAmbient_smooth_on_domain m hm)

theorem ambientFilling_fderiv_injective (m : ℕ) (hm : 0 < m) (p : E2) (hp : p ∈ extensionDomain m hm) :
    Injective (fderiv ℝ (ambientFilling m hm) p) := by
  have hG := ((baseAmbient_smooth_on_domain m hm).contDiffAt ((extensionDomain_isOpen m hm).mem_nhds hp)).differentiableAt (by simp)
  have hΦ := (ambientMotion m hm).final.symm.contMDiff.contDiff.differentiable (by simp) (baseAmbient m hm p)
  rw [ambientFilling, fderiv_comp p hΦ hG]
  have hi : Injective (fderiv ℝ (ambientMotion m hm).final.symm (baseAmbient m hm p)) := by
    let Φ := (ambientMotion m hm).final
    let x := baseAmbient m hm p
    have hInv := Φ.contMDiff.contDiff.differentiable (by simp) (Φ.symm x)
    have hcomp := hInv.hasFDerivAt.comp x hΦ.hasFDerivAt
    have hfun : (fun y : Space => Φ (Φ.symm y)) = id := by
      funext y
      exact Φ.apply_symm_apply y
    change HasFDerivAt (fun y : Space => Φ (Φ.symm y))
      ((fderiv ℝ Φ (Φ.symm x)).comp (fderiv ℝ Φ.symm x)) x at hcomp
    rw [hfun] at hcomp
    have hCL := hcomp.unique (hasFDerivAt_id x)
    intro v w hvw
    have hz := congrArg (fderiv ℝ Φ (Φ.symm x)) hvw
    change ((fderiv ℝ Φ (Φ.symm x)).comp (fderiv ℝ Φ.symm x)) v =
      ((fderiv ℝ Φ (Φ.symm x)).comp (fderiv ℝ Φ.symm x)) w at hz
    rw [hCL] at hz
    exact hz
  exact hi.comp (baseAmbient_fderiv_injective m hm p hp)

theorem ambientFilling_injOn_domain (m : ℕ) (hm : 0 < m) : InjOn (ambientFilling m hm) (extensionDomain m hm) := by
  intro p hp q hq heq
  exact baseAmbient_injOn_domain m hm hp hq ((ambientMotion m hm).final.symm.injective heq)

/-- Unchanged actual standard closed disk with the explicit ambient formula. -/
def diskFilling (m : ℕ) (hm : 0 < m) : Disk → Space :=
  StandardDiskSpaceImmersion.restriction (ambientFilling m hm)

theorem diskFilling_isSmoothEmbedding (m : ℕ) (hm : 0 < m) :
    Manifold.IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, Space) ∞ (diskFilling m hm) :=
  StandardDiskSpaceImmersion.restriction_isSmoothEmbedding _ _ (extensionDomain_isOpen m hm)
    (closedD2_subset_extensionDomain m hm) (ambientFilling_smooth_on_domain m hm)
    (fun p => ambientFilling_fderiv_injective m hm p (closedD2_subset_extensionDomain m hm p.property))
    ((ambientFilling_injOn_domain m hm).mono (closedD2_subset_extensionDomain m hm))

/-- Exact identical Circle boundary parametrization of the frozen none circle. -/
theorem diskFilling_boundary (m : ℕ) (hm : 0 < m) (z : Circle) :
    diskFilling m hm (boundaryCircle z) = spatialCurve m hm z := by
  rw [diskFilling, StandardDiskSpaceImmersion.restriction_boundary, ambientFilling_apply, diskMap_boundary]
  have hp : ![0, 3 + circlePoint (sourceDiffeomorph m hm z) 0, circlePoint (sourceDiffeomorph m hm z) 1] =
      ![0, 3 + (sourceDiffeomorph m hm z : ℂ).re, (sourceDiffeomorph m hm z : ℂ).im] := by
    ext i
    fin_cases i <;> simp [circlePoint]
  rw [hp, ← ambientMotion_final_curve m hm z, Diffeomorph.symm_apply_apply]

theorem diskFilling_isCompact_range (m : ℕ) (hm : 0 < m) : IsCompact (range (diskFilling m hm)) :=
  by simpa only [image_univ] using isCompact_univ.image (diskFilling_isSmoothEmbedding m hm).2.continuous

/-- A genuine bound on the entire isolated disk's height. -/
theorem exists_diskFilling_height_bound (m : ℕ) (hm : 0 < m) :
    ∃ M : ℝ, 0 < M ∧ ∀ p : Disk, |diskFilling m hm p 2| ≤ M := by
  obtain ⟨M, hM, hbound⟩ := (diskFilling_isCompact_range m hm).isBounded.exists_pos_norm_le
  refine ⟨M, hM, ?_⟩
  intro p
  have hc : |diskFilling m hm p 2| ≤ ‖diskFilling m hm p‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (diskFilling m hm p) (2 : Fin 3)
  exact hc.trans (hbound _ (mem_range_self p))

end KnotHolonomy.Family.DoubleTwistSeifertGlobalFilling