import KnotHolonomy.Family.DoubleTwistBaselineCut
import KnotHolonomy.Geometry.CircleCosineArc
import KnotHolonomy.Geometry.TwoSheetCircleIsotopy
import KnotHolonomy.Unknotting.DiagramEquivalence.AnyChartUnknot

/-!
# The actual closed double-twist baseline is an unknot

An explicit rational source diffeomorphism puts the actual two y=3 cuts at
opposite imaginary poles. The literal spatial movie has separated sheets and
signed nonzero cut velocities. Actual compactly supported isotopy extension
then moves this specific closed representative to a round circle.
-/

noncomputable section
open Set Function Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace KnotHolonomy.Family.DoubleTwistBaselineUnknot
open SmoothTwistBox DoubleTwistLayout DoubleTwistEmbedding
open DoubleTwistBaselineCut DoubleTwistLCapUnwind
open KnotHolonomy.Geometry
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.DiagramEquivalence

/-- Actual angular speed of the frozen real source clock. -/
def angularSpeed (m : ℕ) : ℝ := 2 * Real.pi / period m

def midpointAngle (m : ℕ) : ℝ := (rightCutAngle m + leftCutAngle m) / 2

def halfArcAngle (m : ℕ) : ℝ := (leftCutAngle m - rightCutAngle m) / 2

def boostCos (m : ℕ) : ℝ := Real.cos (halfArcAngle m)

def boostSin (m : ℕ) : ℝ := Real.sin (halfArcAngle m)

theorem angularSpeed_pos (m : ℕ) : 0 < angularSpeed m :=
  div_pos (by positivity) (period_pos m)

theorem halfArcAngle_pos (m : ℕ) : 0 < halfArcAngle m := by
  dsimp [halfArcAngle]
  linarith [rightCutAngle_lt_leftCutAngle m]

theorem halfArcAngle_lt_pi (m : ℕ) : halfArcAngle m < Real.pi := by
  dsimp [halfArcAngle]
  linarith [rightCutAngle_pos m, leftCutAngle_lt_two_pi m]

theorem boostSin_pos (m : ℕ) : 0 < boostSin m :=
  Real.sin_pos_of_pos_of_lt_pi (halfArcAngle_pos m) (halfArcAngle_lt_pi m)

theorem boost_coordinates_sq (m : ℕ) : boostCos m ^ 2 + boostSin m ^ 2 = 1 := by
  dsimp [boostCos, boostSin]
  nlinarith [Real.sin_sq_add_cos_sq (halfArcAngle m)]

/-- Literal smooth source rotation followed by the proved rational Circle map. -/
def sourceDiffeomorph (m : ℕ) : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle :=
  (TauCeti.circleRotationHom (Circle.exp (-midpointAngle m))).trans
    (CircleMobius.diffeomorph (boostCos m) (boostSin m)
      (boost_coordinates_sq m) (boostSin_pos m))

@[simp] theorem sourceDiffeomorph_scaled_exp (m : ℕ) (t : ℝ) :
    sourceDiffeomorph m (Circle.exp (angularSpeed m * t)) =
      CircleMobius.map (boostCos m) (boostSin m) (boost_coordinates_sq m) (boostSin_pos m)
        (Circle.exp (angularSpeed m * t - midpointAngle m)) := by
  change CircleMobius.map (boostCos m) (boostSin m) (boost_coordinates_sq m) (boostSin_pos m)
    (Circle.exp (-midpointAngle m) * Circle.exp (angularSpeed m * t)) = _
  rw [← Circle.exp_add]
  congr 2
  ring

theorem scaled_angle_mem_Ico (m : ℕ) {t : ℝ} (ht : t ∈ Ico 0 (period m)) :
    angularSpeed m * t ∈ Ico 0 (2 * Real.pi) := by
  constructor
  · exact mul_nonneg (angularSpeed_pos m).le ht.1
  · calc
      _ < angularSpeed m * period m := mul_lt_mul_of_pos_left ht.2 (angularSpeed_pos m)
      _ = 2 * Real.pi := div_mul_cancel₀ _ (period_pos m).ne'

theorem sourceDiffeomorph_re_pos_scaled_iff (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    0 < (sourceDiffeomorph m (Circle.exp (angularSpeed m * t)) : ℂ).re ↔
      rightCutClock m < t ∧ t < leftCutClock m := by
  rw [sourceDiffeomorph_scaled_exp, CircleMobius.map_re_pos_iff, CircleMobius.exp_re]
  change Real.cos ((leftCutAngle m - rightCutAngle m) / 2) <
    Real.cos (angularSpeed m * t - (rightCutAngle m + leftCutAngle m) / 2) ↔ _
  rw [CircleCosineArc.cos_gt_iff _ _ _ (rightCutAngle_pos m)
    (rightCutAngle_lt_leftCutAngle m) (leftCutAngle_lt_two_pi m) (scaled_angle_mem_Ico m ht)]
  simp only [rightCutAngle, leftCutAngle, angularSpeed,
    mul_lt_mul_iff_of_pos_left (show 0 < 2 * Real.pi / period m from angularSpeed_pos m)]

theorem sourceDiffeomorph_re_neg_scaled_iff (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    (sourceDiffeomorph m (Circle.exp (angularSpeed m * t)) : ℂ).re < 0 ↔
      t < rightCutClock m ∨ leftCutClock m < t := by
  rw [sourceDiffeomorph_scaled_exp, CircleMobius.map_re_neg_iff, CircleMobius.exp_re]
  change Real.cos (angularSpeed m * t - (rightCutAngle m + leftCutAngle m) / 2) <
    Real.cos ((leftCutAngle m - rightCutAngle m) / 2) ↔ _
  rw [CircleCosineArc.cos_lt_iff _ _ _ (rightCutAngle_pos m)
    (rightCutAngle_lt_leftCutAngle m) (leftCutAngle_lt_two_pi m) (scaled_angle_mem_Ico m ht)]
  simp only [rightCutAngle, leftCutAngle, angularSpeed,
    mul_lt_mul_iff_of_pos_left (show 0 < 2 * Real.pi / period m from angularSpeed_pos m)]

theorem sourceDiffeomorph_re_zero_scaled_iff (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    (sourceDiffeomorph m (Circle.exp (angularSpeed m * t)) : ℂ).re = 0 ↔
      t = rightCutClock m ∨ t = leftCutClock m := by
  rw [sourceDiffeomorph_scaled_exp, CircleMobius.map_re_zero_iff, CircleMobius.exp_re]
  change Real.cos (angularSpeed m * t - (rightCutAngle m + leftCutAngle m) / 2) =
    Real.cos ((leftCutAngle m - rightCutAngle m) / 2) ↔ _
  rw [CircleCosineArc.cos_eq_iff _ _ _ (rightCutAngle_pos m)
    (rightCutAngle_lt_leftCutAngle m) (leftCutAngle_lt_two_pi m) (scaled_angle_mem_Ico m ht)]
  simp only [rightCutAngle, leftCutAngle, angularSpeed,
    mul_right_inj' (show 2 * Real.pi / period m ≠ 0 from (angularSpeed_pos m).ne')]

theorem baseline_above_of_source_re_pos (m : ℕ) (z : Circle)
    (hz : 0 < (sourceDiffeomorph m z : ℂ).re) : 3 < baselineCurve m z 1 := by
  obtain ⟨t, ht, he⟩ := DoubleTwistProjectionRegular.scaled_exp_surjective_Ico m z
  rw [← he] at hz ⊢
  rw [baselineCurve_scaled_exp m t ht]
  exact (baseline_height_gt_three_iff m t ht).mpr
    ((sourceDiffeomorph_re_pos_scaled_iff m t ht).mp hz)

theorem baseline_below_of_source_re_neg (m : ℕ) (z : Circle)
    (hz : (sourceDiffeomorph m z : ℂ).re < 0) : baselineCurve m z 1 < 3 := by
  obtain ⟨t, ht, he⟩ := DoubleTwistProjectionRegular.scaled_exp_surjective_Ico m z
  rw [← he] at hz ⊢
  rw [baselineCurve_scaled_exp m t ht]
  exact (baseline_height_lt_three_iff m t ht).mpr
    ((sourceDiffeomorph_re_neg_scaled_iff m t ht).mp hz)

theorem source_re_zero_iff_cut (m : ℕ) (z : Circle) :
    (sourceDiffeomorph m z : ℂ).re = 0 ↔ z = rightCutPoint m ∨ z = leftCutPoint m := by
  obtain ⟨t, ht, he⟩ := DoubleTwistProjectionRegular.scaled_exp_surjective_Ico m z
  rw [← he]
  change (sourceDiffeomorph m (Circle.exp (angularSpeed m * t)) : ℂ).re = 0 ↔
    Circle.exp (angularSpeed m * t) = rightCutPoint m ∨
    Circle.exp (angularSpeed m * t) = leftCutPoint m
  rw [sourceDiffeomorph_re_zero_scaled_iff m t ht]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · exact Or.inl (DoubleTwistProjectionRegular.scaled_exp_injOn_Ico m ht (rightCutClock_mem_Ico m) h)
    · exact Or.inr (DoubleTwistProjectionRegular.scaled_exp_injOn_Ico m ht (leftCutClock_mem_Ico m) h)

theorem right_clock_angle (m : ℕ) :
    angularSpeed m * rightCutClock m - midpointAngle m = -halfArcAngle m := by
  dsimp [angularSpeed, midpointAngle, halfArcAngle, rightCutAngle, leftCutAngle]
  ring

theorem left_clock_angle (m : ℕ) :
    angularSpeed m * leftCutClock m - midpointAngle m = halfArcAngle m := by
  dsimp [angularSpeed, midpointAngle, halfArcAngle, rightCutAngle, leftCutAngle]
  ring

theorem hasDerivAt_source_re_clock (m : ℕ) (t : ℝ) :
    HasDerivAt (fun u => (sourceDiffeomorph m (Circle.exp (angularSpeed m * u)) : ℂ).re)
      ((-boostSin m ^ 2 * Real.sin (angularSpeed m * t - midpointAngle m) /
        (1 - boostCos m * Real.cos (angularSpeed m * t - midpointAngle m)) ^ 2) * angularSpeed m) t := by
  have h := (CircleMobius.hasDerivAt_map_exp_re (boostCos m) (boostSin m)
    (boost_coordinates_sq m) (boostSin_pos m) (angularSpeed m * t - midpointAngle m)).scomp t
    (((hasDerivAt_id t).const_mul (angularSpeed m)).sub_const (midpointAngle m))
  simp only [sourceDiffeomorph_scaled_exp]
  simpa only [Function.comp_def, smul_eq_mul, id_eq, mul_one, one_mul, mul_comm] using h

theorem hasDerivAt_source_im_clock (m : ℕ) (t : ℝ) :
    HasDerivAt (fun u => (sourceDiffeomorph m (Circle.exp (angularSpeed m * u)) : ℂ).im)
      ((boostSin m * (Real.cos (angularSpeed m * t - midpointAngle m) - boostCos m) /
        (1 - boostCos m * Real.cos (angularSpeed m * t - midpointAngle m)) ^ 2) * angularSpeed m) t := by
  have h := (CircleMobius.hasDerivAt_map_exp_im (boostCos m) (boostSin m)
    (boost_coordinates_sq m) (boostSin_pos m) (angularSpeed m * t - midpointAngle m)).scomp t
    (((hasDerivAt_id t).const_mul (angularSpeed m)).sub_const (midpointAngle m))
  simp only [sourceDiffeomorph_scaled_exp]
  simpa only [Function.comp_def, smul_eq_mul, id_eq, mul_one, one_mul, mul_comm] using h

theorem hasDerivAt_source_re_right (m : ℕ) :
    HasDerivAt (fun u => (sourceDiffeomorph m (Circle.exp (angularSpeed m * u)) : ℂ).re)
      (angularSpeed m / boostSin m) (rightCutClock m) := by
  have h := hasDerivAt_source_re_clock m (rightCutClock m)
  rw [right_clock_angle, Real.sin_neg, Real.cos_neg] at h
  have hn := (boostSin_pos m).ne'
  have hd : 1 - boostCos m ^ 2 = boostSin m ^ 2 := by linarith [boost_coordinates_sq m]
  convert h using 1
  dsimp [boostCos, boostSin] at hd hn ⊢
  rw [← pow_two, hd]
  field_simp [hn]

theorem hasDerivAt_source_re_left (m : ℕ) :
    HasDerivAt (fun u => (sourceDiffeomorph m (Circle.exp (angularSpeed m * u)) : ℂ).re)
      (-(angularSpeed m / boostSin m)) (leftCutClock m) := by
  have h := hasDerivAt_source_re_clock m (leftCutClock m)
  rw [left_clock_angle] at h
  have hn := (boostSin_pos m).ne'
  have hd : 1 - boostCos m ^ 2 = boostSin m ^ 2 := by linarith [boost_coordinates_sq m]
  convert h using 1
  dsimp [boostCos, boostSin] at hd hn ⊢
  rw [← pow_two, hd]
  field_simp [hn]

theorem hasDerivAt_source_im_right (m : ℕ) :
    HasDerivAt (fun u => (sourceDiffeomorph m (Circle.exp (angularSpeed m * u)) : ℂ).im)
      0 (rightCutClock m) := by
  have h := hasDerivAt_source_im_clock m (rightCutClock m)
  simpa only [right_clock_angle, Real.cos_neg, boostCos, sub_self, mul_zero, zero_div, zero_mul] using h

theorem hasDerivAt_source_im_left (m : ℕ) :
    HasDerivAt (fun u => (sourceDiffeomorph m (Circle.exp (angularSpeed m * u)) : ℂ).im)
      0 (leftCutClock m) := by
  have h := hasDerivAt_source_im_clock m (leftCutClock m)
  simpa only [left_clock_angle, boostCos, sub_self, mul_zero, zero_div, zero_mul] using h

theorem baseline_cut_velocities (m : ℕ) :
    TwoSheetCircleIsotopy.CutVelocities (baselineCurve m) (sourceDiffeomorph m) := by
  intro z hz
  rcases (source_re_zero_iff_cut m z).mp hz with rfl | rfl
  · refine ⟨(fun u => Circle.exp (angularSpeed m * u)), rightCutClock m, 1,
      angularSpeed m / boostSin m, PeriodicCircleCurve.scaled_exp_contMDiff _, rfl,
      baselineCurve_clock_height_hasDerivAt_right m, hasDerivAt_source_re_right m,
      hasDerivAt_source_im_right m, ?_⟩
    simpa using div_pos (angularSpeed_pos m) (boostSin_pos m)
  · refine ⟨(fun u => Circle.exp (angularSpeed m * u)), leftCutClock m, -1,
      -(angularSpeed m / boostSin m), PeriodicCircleCurve.scaled_exp_contMDiff _, rfl,
      baselineCurve_clock_height_hasDerivAt_left m, hasDerivAt_source_re_left m,
      hasDerivAt_source_im_left m, ?_⟩
    simpa using div_pos (angularSpeed_pos m) (boostSin_pos m)

/-- The literal geometric movie starting at the frozen closed baseline. -/
def bridgeMovie (m : ℕ) : ℝ × Circle → Space :=
  TwoSheetCircleIsotopy.movie (baselineCurve m) (sourceDiffeomorph m)

theorem contMDiff_bridgeMovie (m : ℕ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ (bridgeMovie m) :=
  TwoSheetCircleIsotopy.contMDiff_movie _ _ (baselineCurve_isSmoothEmbedding m).1.contMDiff

theorem bridgeMovie_isSmoothEmbedding (m : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (fun z => bridgeMovie m (t, z)) :=
  TwoSheetCircleIsotopy.movie_isSmoothEmbedding _ _ (baselineCurve_isSmoothEmbedding m)
    (baselineCurve_height_zero m) (baseline_above_of_source_re_pos m)
    (baseline_below_of_source_re_neg m) (baseline_cut_velocities m) ht



/-- The actual oval endpoint produced by the bridge movie. -/
def ovalCurve (m : ℕ) (z : Circle) : Space := bridgeMovie m (1, z)

@[simp] theorem ovalCurve_apply (m : ℕ) (z : Circle) :
    ovalCurve m z = ![0, 3 + (sourceDiffeomorph m z : ℂ).re, (sourceDiffeomorph m z : ℂ).im] :=
  TwoSheetCircleIsotopy.movie_one _ _ z

def ovalRepresentative (m : ℕ) : KnotType.Representative :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (SphereChart.embedding ∘ ovalCurve m)
    ⟨EndpointEmbedding.embedding_comp_isImmersion
      (bridgeMovie_isSmoothEmbedding m (t := 1) (by simp)).1,
      SphereChart.embedding.isEmbedding.comp
        (bridgeMovie_isSmoothEmbedding m (t := 1) (by simp)).2⟩

@[simp] theorem ovalRepresentative_apply (m : ℕ) (z : Circle) :
    ovalRepresentative m z = SphereChart.embedding (ovalCurve m z) := rfl

/-- An actual sphere ambient diffeotopy follows the complete bridge endpoint. -/
theorem exists_bridge_sphereMotion (m : ℕ) :
    ∃ Φ : TauCeti.Diffeotopy (𝓡 3) ∞ KnotType.S3,
      ∀ z, Φ.final (baselineRepresentative m z) = ovalRepresentative m z := by
  obtain ⟨Φ, hΦ⟩ := CircleIntervalMotion.exists_sphere_interval_motion_of_ordered
    (bridgeMovie m) (contMDiff_bridgeMovie m) (a := 0) (b := 1) (by norm_num)
    (fun _ ht => bridgeMovie_isSmoothEmbedding m ht)
  refine ⟨Φ, ?_⟩
  intro z
  have h0 : bridgeMovie m (0, z) = baselineCurve m z :=
    TwoSheetCircleIsotopy.movie_zero _ _ (baselineCurve_height_zero m) z
  simpa only [baselineRepresentative_apply, ovalRepresentative_apply, ovalCurve, h0] using hΦ z

theorem baseline_ambientEquiv_oval (m : ℕ) :
    KnotType.AmbientEquiv (baselineRepresentative m) (ovalRepresentative m) := by
  obtain ⟨Φ, hΦ⟩ := exists_bridge_sphereMotion m
  exact KnotType.AmbientEquiv.of_diffeotopy Φ hΦ

/-- The literal centered and rotated unit-circle endpoint. -/
def roundCurve (m : ℕ) (z : Circle) : Space :=
  TwoSheetCircleIsotopy.roundingMovie (sourceDiffeomorph m) (1, z)

def roundRepresentative (m : ℕ) : KnotType.Representative :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (SphereChart.embedding ∘ roundCurve m)
    ⟨EndpointEmbedding.embedding_comp_isImmersion
      (TwoSheetCircleIsotopy.roundingMovie_isSmoothEmbedding (sourceDiffeomorph m) 1).1,
      SphereChart.embedding.isEmbedding.comp
        (TwoSheetCircleIsotopy.roundingMovie_isSmoothEmbedding (sourceDiffeomorph m) 1).2⟩

@[simp] theorem roundRepresentative_apply (m : ℕ) (z : Circle) :
    roundRepresentative m z = SphereChart.embedding (roundCurve m z) := rfl

/-- Actual sphere ambient motion recenters and rotates the oval through genuine embeddings. -/
theorem exists_rounding_sphereMotion (m : ℕ) :
    ∃ Φ : TauCeti.Diffeotopy (𝓡 3) ∞ KnotType.S3,
      ∀ z, Φ.final (ovalRepresentative m z) = roundRepresentative m z := by
  obtain ⟨Φ, hΦ⟩ := CircleIntervalMotion.exists_sphere_interval_motion_of_ordered
    (TwoSheetCircleIsotopy.roundingMovie (sourceDiffeomorph m))
    (TwoSheetCircleIsotopy.contMDiff_roundingMovie (sourceDiffeomorph m))
    (a := 0) (b := 1) (by norm_num)
    (fun t _ => TwoSheetCircleIsotopy.roundingMovie_isSmoothEmbedding (sourceDiffeomorph m) t)
  refine ⟨Φ, ?_⟩
  intro z
  simpa only [ovalRepresentative_apply, roundRepresentative_apply, roundCurve,
    TwoSheetCircleIsotopy.roundingMovie_zero, ovalCurve_apply] using hΦ z

theorem oval_ambientEquiv_round (m : ℕ) :
    KnotType.AmbientEquiv (ovalRepresentative m) (roundRepresentative m) := by
  obtain ⟨Φ, hΦ⟩ := exists_rounding_sphereMotion m
  exact KnotType.AmbientEquiv.of_diffeotopy Φ hΦ

theorem roundRepresentative_eq_chartRound (m : ℕ) :
    roundRepresentative m = (AnyChartUnknot.chartRound SphereChart.northPole).compDiffeomorph
      (TwoSheetCircleIsotopy.swappedSource (sourceDiffeomorph m)) := by
  apply TauCeti.SmoothEmbedding.ext
  intro z
  rw [roundRepresentative_apply]
  change SphereChart.embedding (TwoSheetCircleIsotopy.roundingMovie (sourceDiffeomorph m) (1, z)) = _
  rw [TwoSheetCircleIsotopy.roundingMovie_one_standardCircle]
  rfl

theorem roundRepresentative_mk_eq_unknot (m : ℕ) :
    KnotType.mk (roundRepresentative m) = KnotType.unknot := by
  rw [roundRepresentative_eq_chartRound, KnotType.mk_compDiffeomorph]
  exact AnyChartUnknot.chartRound_mk_eq_unknot SphereChart.northPole

/-- The actual rounded baseline endpoint has the distinguished unknot type. -/
theorem baselineKnot_eq_unknot (m : ℕ) : baselineKnot m = KnotType.unknot := by
  apply Eq.trans ((KnotType.mk_eq_mk_iff _ _).mpr (baseline_ambientEquiv_oval m))
  apply Eq.trans ((KnotType.mk_eq_mk_iff _ _).mpr (oval_ambientEquiv_round m))
  exact roundRepresentative_mk_eq_unknot m

/-- Genuine ambient equivalence of the baseline image and the standard unknot image. -/
theorem baseline_ambientEquiv_unknot (m : ℕ) :
    KnotType.AmbientEquiv (baselineRepresentative m) KnotType.unknotRepresentative :=
  (KnotType.mk_eq_mk_iff _ _).mp (baselineKnot_eq_unknot m)

/-- The actual m geometric crossing changes now terminate at the proved unknot. -/
theorem geometric_path_to_unknot (m : ℕ) :
    KnotHolonomy.Unknotting.ExactPath KnotHolonomy.Unknotting.Crossing m
      (DoubleTwistEmbedding.actualKnot m) KnotType.unknot := by
  rw [← baselineKnot_eq_unknot m]
  exact DoubleTwistLCapUnwind.geometric_path_to_baseline m

end KnotHolonomy.Family.DoubleTwistBaselineUnknot



