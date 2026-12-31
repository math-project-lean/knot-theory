import KnotHolonomy.Dots.Development.SphereIntegration.ComplementTubeBall

/-! Exact inner product-cone density on the unchanged longitude, radial, and
meridional carriers. Both angular Haar factors remain explicit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric MeasureTheory
open scoped ENNReal

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalTwoFrame KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem patchedConeVolumeRatio_mul_jacobian_polar (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (s : TubeAngle) (r : TubeRadial K) (z : TubeAngle)
    (hr : (r : ℝ) ≤ innerRadius K) :
    patchedConeVolumeRatio K nu z₀ (tubePolarPoint K s r z) * tubeCartesianJacobian K
      (AddCircle.homeomorphCircle' s, (r : ℝ) • circleCoordinates (AddCircle.homeomorphCircle' z)) =
        tubeLongitudinalSpeed K (AddCircle.homeomorphCircle' s) / nu := by
  let x := nativeTubeSourceOfPoint K (tubePolarPoint K s r z) (tubePolarPoint_mem_tube K s r z)
  have hx : (x : Source) =
      (AddCircle.homeomorphCircle' s, (r : ℝ) • circleCoordinates (AddCircle.homeomorphCircle' z)) :=
    tubeInverse_tubePolarPoint K s r z
  have hnorm : ‖x.1.2‖ ≤ innerRadius K := by
    rw [hx]
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos r.property.1, circleCoordinates_norm, mul_one]
      using hr
  have h := patchedConeVolumeRatio_mul_tubeJacobian K hnu z₀ x hnorm
  rw [nativeTubeParam_sourceOfPoint] at h
  simpa only [hx] using h

/-- Native patched-cone integration on the actual smaller punctured tube.
The Cartesian density is the true speed divided by nu, the polar density
contains r, and the two normalized Haar circles contribute (2*pi)^2. -/
theorem patchedConeMeasure_lintegral_inner_haarPolar (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) {R : ℝ} (hR : R ≤ innerRadius K)
    (f : Complement K → ENNReal) (hf : Measurable f) :
    (∫⁻ p in complementTubeBall K R, f p ∂patchedConeMeasure K nu) =
      ENNReal.ofReal ((2 * Real.pi) ^ 2) * ∫⁻ s : TubeAngle,
        (∫⁻ r : TubeRadial K in {r : TubeRadial K | (r : ℝ) < R},
          ENNReal.ofReal (r : ℝ) * ENNReal.ofReal
            (tubeLongitudinalSpeed K (AddCircle.homeomorphCircle' s) / nu) *
              (∫⁻ z : TubeAngle, f (tubePolarPoint K s r z) ∂AddCircle.haarAddCircle)
            ∂tubeRadialMeasure K) ∂AddCircle.haarAddCircle := by
  classical
  have hRt : R ≤ tubeRadius K := hR.trans
    ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le
  have hS := (complementTubeBall_isOpen K hRt).measurableSet
  let g := (complementTubeBall K R).indicator f
  have hg : Measurable g := hf.indicator hS
  let w := fun p => ENNReal.ofReal (patchedConeVolumeRatio K nu 1 p) * g p
  have hw : Measurable w := (patchedConeVolumeRatio_continuous K nu 1).measurable.ennreal_ofReal.mul hg
  have hsupp : Function.support w ⊆ complementTube K := by
    intro p hp
    have hmem : p ∈ complementTubeBall K R := by
      by_contra hn
      apply hp
      simp [w, g, Set.indicator_of_notMem hn]
    exact complementTubeBall_subset K hRt hmem
  calc
    _ = ∫⁻ p, g p ∂patchedConeMeasure K nu := (lintegral_indicator hS f).symm
    _ = ∫⁻ p, w p ∂complementMeasure K := patchedConeMeasure_lintegral K nu 1 g hg
    _ = ∫⁻ p in complementTube K, w p ∂complementMeasure K :=
      (setLIntegral_eq_of_support_subset hsupp).symm
    _ = _ := by
      rw [complementMeasure_lintegral_tube_haarPolar K w hw]
      congr 1
      apply lintegral_congr
      intro s
      rw [← lintegral_indicator (show MeasurableSet {r : TubeRadial K | (r : ℝ) < R} from
        measurableSet_lt continuous_subtype_val.measurable measurable_const)]
      apply lintegral_congr
      intro r
      by_cases hr : (r : ℝ) < R
      · have hp (z : TubeAngle) := (tubePolarPoint_mem_ball_iff K hRt s r z).mpr hr
        rw [Set.indicator_of_mem (show r ∈ {r : TubeRadial K | (r : ℝ) < R} from hr)]
        rw [mul_assoc]
        congr 1
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply lintegral_congr
        intro z
        simp only [w, g, Set.indicator_of_mem (hp z)]
        rw [← mul_assoc, mul_comm (ENNReal.ofReal (tubeCartesianJacobian K _)),
          ← ENNReal.ofReal_mul (patchedConeVolumeRatio_pos K hnu.ne' 1 _).le,
          patchedConeVolumeRatio_mul_jacobian_polar K hnu 1 s r z (hr.le.trans hR)]
      · have hp (z : TubeAngle) : tubePolarPoint K s r z ∉ complementTubeBall K R :=
          fun h => hr ((tubePolarPoint_mem_ball_iff K hRt s r z).mp h)
        rw [Set.indicator_of_notMem (show r ∉ {r : TubeRadial K | (r : ℝ) < R} from hr)]
        simp only [w, g, Set.indicator_of_notMem (hp _),
          mul_zero, lintegral_zero]

end KnotHolonomy.Dots.Development.SphereIntegration
