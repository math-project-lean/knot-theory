import KnotHolonomy.Family.DoubleTwistCutMeridians
import KnotHolonomy.Family.KnotTubeInverseNormalDifferential
import KnotHolonomy.Family.KnotExteriorPolarCoordinates

/-!
# Actual cut inverse-normal winding

This module uses the existing positive sphere representative and the frozen
original planar generators. The normal map and its Jacobian are actual derivatives
of the existing tube inverse. Their signs are derived from actual cut derivatives,
and the generic winding homotopies are instantiated only after that calculation.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped unitInterval Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace KnotHolonomy.Family.DoubleTwistCutMeridianLocalWinding
open KnotHolonomy.Unknotting KnotHolonomy.Geometry KnotHolonomy.Topology
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistEmbedding DoubleTwistComplementCover DoubleTwistCutOrientation
open DoubleTwistCutMeridians
open KnotNormalFrame KnotNormalTwoFrame KnotTubeMap KnotTubularNeighborhood
open KnotTubeInverseNormalDifferential
open ComplexLinearLocalWinding CircleFundamentalGroup FourPuncturedPlaneSinglePoint

/-- Literal (+y,+z) real-linear disk coordinate differential. -/
def cutCoordinatesDifferential : ℂ →L[ℝ] Space :=
  Complex.reCLM.smulRight (Pi.single 1 1) + Complex.imCLM.smulRight (Pi.single 2 1)

/-- Actual ambient sphere disk map in complex CCW coordinates. -/
def complexDiskAmbient (m : ℕ) (j : Fin 4) (z : ℂ) : SphereChart.E4 := cutDiskComplex m j z

theorem cutCoordinates_hasFDerivAt (m : ℕ) (j : Fin 4) :
    HasFDerivAt (fun z : ℂ => cutDiskCoordinates m j ![z.re, z.im]) cutCoordinatesDifferential 0 := by
  have h := ((hasFDerivAt_const (cutPoint m j) (0 : ℂ)).add
    (Complex.reCLM.hasFDerivAt.smul_const (Pi.single 1 1 : Space))).add
      (Complex.imCLM.hasFDerivAt.smul_const (Pi.single 2 1 : Space))
  simpa [cutCoordinatesDifferential, cutDiskCoordinates] using h

theorem complexDiskAmbient_hasFDerivAt (m : ℕ) (j : Fin 4) :
    HasFDerivAt (complexDiskAmbient m j)
      ((fderiv ℝ OrientedSphereChart.ambientMap (cutPoint m j)).comp cutCoordinatesDifferential) 0 := by
  have hz : cutDiskCoordinates m j ![(0 : ℂ).re, (0 : ℂ).im] = cutPoint m j := by
    simp [cutDiskCoordinates]
  have ho : HasFDerivAt OrientedSphereChart.ambientMap
      (fderiv ℝ OrientedSphereChart.ambientMap (cutPoint m j))
      (cutDiskCoordinates m j ![(0 : ℂ).re, (0 : ℂ).im]) := by
    rw [hz]
    simpa [OrientedSphereChart.fderiv_ambientMap] using OrientedSphereChart.hasFDerivAt_ambientMap (cutPoint m j)
  exact ho.comp 0 (cutCoordinates_hasFDerivAt m j)

@[simp] theorem complexDiskAmbient_fderiv_one (m : ℕ) (j : Fin 4) :
    fderiv ℝ (complexDiskAmbient m j) 0 1 = cutDiskYDerivative m j := by
  rw [(complexDiskAmbient_hasFDerivAt m j).fderiv]
  simp [cutCoordinatesDifferential]

@[simp] theorem complexDiskAmbient_fderiv_I (m : ℕ) (j : Fin 4) :
    fderiv ℝ (complexDiskAmbient m j) 0 Complex.I = cutDiskZDerivative m j := by
  rw [(complexDiskAmbient_hasFDerivAt m j).fderiv]
  simp [cutCoordinatesDifferential]

/-- The actual family inverse-normal differential is computed from the actual disk. -/
theorem inverseNormalDifferential_eq_projection (m : ℕ) (j : Fin 4) :
    inverseNormalDifferential m j =
      (normalProjection (positiveRepresentative m) (cutSource m j)).comp
        (fderiv ℝ (complexDiskAmbient m j) 0) := by
  have hz : cutDiskComplex m j 0 =
      tubeMap (positiveRepresentative m) (cutSource m j, (0 : E2)) :=
    (cutDiskComplex_zero m j).trans (tubeMap_zero _ _).symm
  exact normalInverse_comp_fderiv (positiveRepresentative m) (cutSource m j)
    (cutDiskComplex m j) (cutDiskComplex_contMDiff m j 0) hz

/-- Read the existing normal plane in the existing (1,I) orthonormal coordinates. -/
def complexNormalCoordinates (m : ℕ) (j : Fin 4) (z : ℂ) : ℂ :=
  Complex.orthonormalBasisOneI.repr.symm (inverseNormalCoordinates m j z)

/-- Actual complex-valued derivative, obtained from the proved actual derivative. -/
def complexNormalDifferential (m : ℕ) (j : Fin 4) : ℂ →L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (inverseNormalDifferential m j)

@[simp] theorem complexNormalCoordinates_zero (m : ℕ) (j : Fin 4) :
    complexNormalCoordinates m j 0 = 0 := by
  simp [complexNormalCoordinates]

theorem complexNormalCoordinates_hasFDerivAt (m : ℕ) (j : Fin 4) :
    HasFDerivAt (complexNormalCoordinates m j) (complexNormalDifferential m j) 0 :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp 0
    (inverseNormalCoordinates_hasFDerivAt m j)

/-- Literal actual normal-coordinate Jacobian of the CCW cut disk. -/
theorem complexNormalDifferential_realMatrix (m : ℕ) (j : Fin 4) :
    realMatrix (complexNormalDifferential m j) =
      normalMinor (positiveRepresentative m) (cutSource m j)
        (cutDiskYDerivative m j) (cutDiskZDerivative m j) := by
  have hy : complexNormalDifferential m j 1 =
      Complex.orthonormalBasisOneI.repr.symm
        (normalProjection (positiveRepresentative m) (cutSource m j) (cutDiskYDerivative m j)) := by
    simp [complexNormalDifferential, inverseNormalDifferential_eq_projection]
  have hz : complexNormalDifferential m j Complex.I =
      Complex.orthonormalBasisOneI.repr.symm
        (normalProjection (positiveRepresentative m) (cutSource m j) (cutDiskZDerivative m j)) := by
    simp [complexNormalDifferential, inverseNormalDifferential_eq_projection]
  unfold realMatrix normalMinor
  rw [hy, hz]
  simp [Complex.orthonormalBasisOneI_repr_symm_apply]

/-- The positive actual angular speed is the exact determinant conversion factor. -/
theorem complexNormalDifferential_det_speed (m : ℕ) (j : Fin 4) :
    ‖angularTangent (positiveRepresentative m) (cutSource m j)‖ *
      (realMatrix (complexNormalDifferential m j)).det = cutDiskFrameDet m j := by
  rw [complexNormalDifferential_realMatrix]
  exact (ambientFrame_normalMinor_det (positiveRepresentative m) (cutSource m j)
    (cutDiskYDerivative m j) (cutDiskZDerivative m j)).symm

theorem complexNormalDifferential_det_pos_iff (m : ℕ) (j : Fin 4) :
    0 < (realMatrix (complexNormalDifferential m j)).det ↔ 0 < cutDirection j := by
  have hs := norm_pos_iff.mpr (angularTangent_ne_zero (positiveRepresentative m) (cutSource m j))
  rw [← mul_pos_iff_of_pos_left hs, complexNormalDifferential_det_speed, cutDiskFrameDet_pos_iff]

theorem complexNormalDifferential_det_neg_iff (m : ℕ) (j : Fin 4) :
    (realMatrix (complexNormalDifferential m j)).det < 0 ↔ cutDirection j < 0 := by
  have hs := norm_pos_iff.mpr (angularTangent_ne_zero (positiveRepresentative m) (cutSource m j))
  have he : ‖angularTangent (positiveRepresentative m) (cutSource m j)‖ *
      (realMatrix (complexNormalDifferential m j)).det < 0 ↔
      (realMatrix (complexNormalDifferential m j)).det < 0 := by
    simpa using (mul_lt_mul_iff_right₀ hs (b := (realMatrix (complexNormalDifferential m j)).det) (c := (0 : ℝ)))
  rw [← he, complexNormalDifferential_det_speed, cutDiskFrameDet_neg_iff]

theorem complexNormalDifferential_det_sign_table (m : ℕ) :
    0 < (realMatrix (complexNormalDifferential m 0)).det ∧
    (realMatrix (complexNormalDifferential m 1)).det < 0 ∧
    0 < (realMatrix (complexNormalDifferential m 2)).det ∧
    (realMatrix (complexNormalDifferential m 3)).det < 0 := by
  simp [complexNormalDifferential_det_pos_iff, complexNormalDifferential_det_neg_iff, cutDirection]

theorem complexNormalDifferential_det_ne_zero (m : ℕ) (j : Fin 4) :
    (realMatrix (complexNormalDifferential m j)).det ≠ 0 := by
  fin_cases j
  · exact (complexNormalDifferential_det_sign_table m).1.ne'
  · exact (complexNormalDifferential_det_sign_table m).2.1.ne
  · exact (complexNormalDifferential_det_sign_table m).2.2.1.ne'
  · exact (complexNormalDifferential_det_sign_table m).2.2.2.ne

/-- The actual derivative yields a proved small-error disk still inside the actual tube. -/
theorem exists_winding_disk_radius (m : ℕ) (j : Fin 4) :
    ∃ δ > 0, δ ≤ tubeDiskRadius m j ∧ ∀ z : ℂ, ‖z‖ < δ →
      ‖complexNormalCoordinates m j z - complexNormalDifferential m j z‖ ≤
        (linearGap (complexNormalDifferential m j) / 2) * ‖z‖ := by
  obtain ⟨δ, hδ, he⟩ := exists_derivative_error_radius
    (complexNormalCoordinates_hasFDerivAt m j) (complexNormalCoordinates_zero m j)
      (complexNormalDifferential_det_ne_zero m j)
  refine ⟨min δ (tubeDiskRadius m j), lt_min hδ (tubeDiskRadius_pos m j), min_le_right _ _, ?_⟩
  intro z hz
  exact he z (lt_of_lt_of_le hz (min_le_left _ _))

def windingDiskRadius (m : ℕ) (j : Fin 4) : ℝ := (exists_winding_disk_radius m j).choose

theorem windingDiskRadius_pos (m : ℕ) (j : Fin 4) : 0 < windingDiskRadius m j :=
  (exists_winding_disk_radius m j).choose_spec.1

theorem windingDiskRadius_le_tube (m : ℕ) (j : Fin 4) : windingDiskRadius m j ≤ tubeDiskRadius m j :=
  (exists_winding_disk_radius m j).choose_spec.2.1

theorem windingDiskRadius_error (m : ℕ) (j : Fin 4) (z : ℂ) (hz : ‖z‖ < windingDiskRadius m j) :
    ‖complexNormalCoordinates m j z - complexNormalDifferential m j z‖ ≤
      (linearGap (complexNormalDifferential m j) / 2) * ‖z‖ :=
  (exists_winding_disk_radius m j).choose_spec.2.2 z hz

theorem complexNormalCoordinates_continuousOn (m : ℕ) (j : Fin 4) :
    ContinuousOn (complexNormalCoordinates m j) (Metric.ball (0 : ℂ) (windingDiskRadius m j)) := by
  intro z hz
  exact Complex.orthonormalBasisOneI.repr.symm.continuous.continuousAt.comp_continuousWithinAt
    (((inverseNormalCoordinates_continuousOn m j).mono
      (Metric.ball_subset_ball (windingDiskRadius_le_tube m j))) z hz)

/-- A single actual radius satisfies the derived error disk and the frozen quarter-radius bound. -/
def windingRadius (m : ℕ) (j : Fin 4) : ℝ := min (windingDiskRadius m j) FourPuncturedPlane.meridianRadius / 2

theorem windingRadius_pos (m : ℕ) (j : Fin 4) : 0 < windingRadius m j := by
  unfold windingRadius
  exact div_pos (lt_min (windingDiskRadius_pos m j) (by norm_num [FourPuncturedPlane.meridianRadius])) (by norm_num)

theorem windingRadius_lt_disk (m : ℕ) (j : Fin 4) : windingRadius m j < windingDiskRadius m j := by
  have hp := windingDiskRadius_pos m j
  have hm := min_le_left (windingDiskRadius m j) FourPuncturedPlane.meridianRadius
  unfold windingRadius
  linarith

theorem windingRadius_le_quarter (m : ℕ) (j : Fin 4) : windingRadius m j ≤ FourPuncturedPlane.meridianRadius := by
  have hm := min_le_right (windingDiskRadius m j) FourPuncturedPlane.meridianRadius
  have hp : 0 < FourPuncturedPlane.meridianRadius := by norm_num [FourPuncturedPlane.meridianRadius]
  unfold windingRadius
  linarith

theorem windingRadius_lt_tube_disk (m : ℕ) (j : Fin 4) : windingRadius m j < tubeDiskRadius m j :=
  lt_of_lt_of_le (windingRadius_lt_disk m j) (windingDiskRadius_le_tube m j)

/-- Literal actual inverse-normal image of the proved small planar circle. -/
def cutNormalCircleMap (m : ℕ) (j : Fin 4) : C(Circle, NonzeroComplex) :=
  derivativeCircleMap (complexNormalCoordinates m j) (complexNormalDifferential m j)
    (complexNormalDifferential_det_ne_zero m j) (windingDiskRadius m j) (windingRadius m j)
      (windingRadius_pos m j) (windingRadius_lt_disk m j)
        (complexNormalCoordinates_continuousOn m j) (windingDiskRadius_error m j)

@[simp] theorem cutNormalCircleMap_value (m : ℕ) (j : Fin 4) (z : Circle) :
    (cutNormalCircleMap m j z : ℂ) =
      Complex.orthonormalBasisOneI.repr.symm
        (inverseNormalCoordinates m j (windingRadius m j • (z : ℂ))) := rfl

/-- Based phase normalization of the actual normal direction; its phase is retained separately. -/
def cutNormalDirectionMap (m : ℕ) (j : Fin 4) : C(Circle, Circle) := basedDirectionMap (cutNormalCircleMap m j)

@[simp] theorem cutNormalDirectionMap_one (m : ℕ) (j : Fin 4) : cutNormalDirectionMap m j 1 = 1 :=
  basedDirectionMap_one _

def cutNormalWindingClass (m : ℕ) (j : Fin 4) : FundamentalGroup Circle 1 :=
  FundamentalGroup.mapOfEq (cutNormalDirectionMap m j) (cutNormalDirectionMap_one m j) positiveClass

/-- The literal integer signs, in the existing unsorted cut-point order. -/
def cutExponent : Fin 4 → ℤ := ![1, -1, 1, -1]

/-- The actual small nonlinear normal circle has the proved winding +1,-1,+1,-1. -/
theorem cutNormalWindingClass_sign_table (m : ℕ) :
    cutNormalWindingClass m 0 = positiveClass ∧
    cutNormalWindingClass m 1 = positiveClass⁻¹ ∧
    cutNormalWindingClass m 2 = positiveClass ∧
    cutNormalWindingClass m 3 = positiveClass⁻¹ := by
  have hp (j : Fin 4) (h : j = 0 ∨ j = 2) : cutNormalWindingClass m j = positiveClass := by
    have hJ : 0 < (realMatrix (complexNormalDifferential m j)).det := by
      rw [complexNormalDifferential_det_pos_iff]
      rcases h with rfl | rfl <;> norm_num [cutDirection]
    exact positive_derivative_circle_winding (complexNormalCoordinates m j) (complexNormalDifferential m j)
      hJ (windingDiskRadius m j) (windingRadius m j) (windingRadius_pos m j) (windingRadius_lt_disk m j)
        (complexNormalCoordinates_continuousOn m j) (windingDiskRadius_error m j)
  have hn (j : Fin 4) (h : j = 1 ∨ j = 3) : cutNormalWindingClass m j = positiveClass⁻¹ := by
    have hJ : (realMatrix (complexNormalDifferential m j)).det < 0 := by
      rw [complexNormalDifferential_det_neg_iff]
      rcases h with rfl | rfl <;> norm_num [cutDirection]
    exact negative_derivative_circle_winding (complexNormalCoordinates m j) (complexNormalDifferential m j)
      hJ (windingDiskRadius m j) (windingRadius m j) (windingRadius_pos m j) (windingRadius_lt_disk m j)
        (complexNormalCoordinates_continuousOn m j) (windingDiskRadius_error m j)
  exact ⟨hp 0 (Or.inl rfl), hn 1 (Or.inl rfl), hp 2 (Or.inr rfl), hn 3 (Or.inr rfl)⟩

theorem cutNormalWindingClass_eq (m : ℕ) (j : Fin 4) :
    cutNormalWindingClass m j = positiveClass ^ cutExponent j := by
  fin_cases j
  · simpa [cutExponent] using (cutNormalWindingClass_sign_table m).1
  · simpa [cutExponent] using (cutNormalWindingClass_sign_table m).2.1
  · simpa [cutExponent] using (cutNormalWindingClass_sign_table m).2.2.1
  · simpa [cutExponent] using (cutNormalWindingClass_sign_table m).2.2.2
/-- The complex winding direction is the existing actual tube polar angle. -/
theorem cutNormalCircleMap_direction (m : ℕ) (j : Fin 4) (z : Circle) :
    unitDirection (cutNormalCircleMap m j z) =
      KnotExteriorPolarCoordinates.polarAngle
        ⟨inverseNormalCoordinates m j (windingRadius m j • (z : ℂ)),
          inverseNormalCoordinates_circle_ne_zero m j (windingRadius m j) (windingRadius_pos m j)
            (windingRadius_le_quarter m j) (windingRadius_lt_tube_disk m j) z⟩ := by
  apply Circle.ext
  rw [unitDirection_coe, cutNormalCircleMap_value]
  change ‖Complex.orthonormalBasisOneI.repr.symm
      (inverseNormalCoordinates m j (windingRadius m j • (z : ℂ)))‖⁻¹ •
        Complex.orthonormalBasisOneI.repr.symm
          (inverseNormalCoordinates m j (windingRadius m j • (z : ℂ))) =
    Complex.orthonormalBasisOneI.repr.symm
      (‖inverseNormalCoordinates m j (windingRadius m j • (z : ℂ))‖⁻¹ •
        inverseNormalCoordinates m j (windingRadius m j • (z : ℂ)))
  rw [Complex.orthonormalBasisOneI.repr.symm.norm_map, map_smul]

/-- Retained literal normal phase of the actual small-circle starting point. -/
def cutNormalPhase (m : ℕ) (j : Fin 4) : Circle := unitDirection (cutNormalCircleMap m j 1)

/-- Explicit phase path from the retained actual phase to the canonical meridian phase. -/
def normalPhasePath (m : ℕ) (j : Fin 4) : Path (cutNormalPhase m j) (1 : Circle) where
  toFun t := Circle.exp ((1 - (t : ℝ)) * (cutNormalPhase m j : ℂ).arg)
  continuous_toFun := Circle.exp.continuous.comp ((continuous_const.sub continuous_subtype_val).mul continuous_const)
  source' := by simp [Circle.exp_arg]
  target' := by simp

@[simp] theorem normalPhasePath_apply (m : ℕ) (j : Fin 4) (t : I) :
    normalPhasePath m j t = Circle.exp ((1 - (t : ℝ)) * (cutNormalPhase m j : ℂ).arg) := rfl

/-- Explicit source-clock longitude path from the actual cut source to source phase 1. -/
def sourceLongitudePath (m : ℕ) (j : Fin 4) : Path (cutSource m j) (1 : Circle) where
  toFun t := Circle.exp ((1 - (t : ℝ)) * (2 * Real.pi / period m * cutClock m j))
  continuous_toFun := Circle.exp.continuous.comp ((continuous_const.sub continuous_subtype_val).mul continuous_const)
  source' := by simp [cutSource]
  target' := by simp

@[simp] theorem sourceLongitudePath_apply (m : ℕ) (j : Fin 4) (t : I) :
    sourceLongitudePath m j t = Circle.exp ((1 - (t : ℝ)) * (2 * Real.pi / period m * cutClock m j)) := rfl

/-- Literal torus access: first retained normal phase, then retained source longitude. -/
def canonicalTorusAccess (m : ℕ) (j : Fin 4) :
    Path (cutSource m j, cutNormalPhase m j) ((1, 1) : KnotBoundaryTorus.TorusSource) :=
  ((Path.refl (cutSource m j)).prod (normalPhasePath m j)).trans
    ((sourceLongitudePath m j).prod (Path.refl (1 : Circle)))

/-- The literal access mapped into the actual complement at the frozen canonical boundary point. -/
def canonicalBoundaryAccess (m : ℕ) (j : Fin 4) :
    Path (KnotBoundaryTorus.boundaryToComplement (positiveRepresentative m) (cutSource m j, cutNormalPhase m j))
      (KnotExterior.exteriorInclusion (positiveRepresentative m) (KnotExterior.boundaryPoint (positiveRepresentative m))) :=
  (canonicalTorusAccess m j).map (KnotBoundaryTorus.boundaryToComplement_continuous (positiveRepresentative m))
end KnotHolonomy.Family.DoubleTwistCutMeridianLocalWinding





