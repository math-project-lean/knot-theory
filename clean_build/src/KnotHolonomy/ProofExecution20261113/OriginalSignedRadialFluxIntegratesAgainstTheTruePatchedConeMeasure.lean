import KnotHolonomy.ProofExecution20261113.OriginalLogarithmicNativeCutoffSlopeHasUnitPositiveRadialMass

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Filter MeasureTheory
open scoped ENNReal Interval _root_.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Dots.Development
open ReferenceConnection SingularAnalysis SingularAnalysis.DiagonalCutoff SphereIntegration
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12200000
set_option maxRecDepth 10000
open KnotHolonomy.ProofExecution20261113.OriginalLogarithmicNativeCutoffSlopeHasUnitPositiveRadialMass
set_option maxHeartbeats 18600000
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedRadialFluxIntegratesAgainstTheTruePatchedConeMeasure

private theorem positive_part (K : Representative) (ν L R : ℝ)
    (hν : 0 < ν) (hL : 0 < L) (hR : Real.exp (-L) < R) (hinner : R ≤ innerRadius K)
    (T : Circle → ℝ) (f : Complement K → ℝ) (hf : Measurable f)
    (hsupp : ∀ p, p ∉ complementTubeBall K R → f p = 0)
    (hread : ∀ x : nativeTubeSourceOpen K, ‖x.1.2‖ < R →
      f (nativeTubeParam K x) =
        cutoffSlope L ‖x.1.2‖ * (ν / ‖x.1.2‖) * (T x.1.1 / tubeLongitudinalSpeed K x.1.1)) :
    (∫⁻ p, ENNReal.ofReal (f p) ∂patchedConeMeasure K ν) =
      ENNReal.ofReal ((2 * Real.pi)^2) *
        ∫⁻ s : TubeAngle, ENNReal.ofReal (T (AddCircle.homeomorphCircle' s)) ∂AddCircle.haarAddCircle := by
  have hRt := hinner.trans ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le
  have hs : support (fun p => ENNReal.ofReal (f p)) ⊆ complementTubeBall K R := by
    intro p hp
    by_contra hn
    exact hp (by simp [hsupp p hn])
  rw [← setLIntegral_eq_of_support_subset hs,
    patchedConeMeasure_lintegral_inner_haarPolar K hν hinner _ hf.ennreal_ofReal]
  congr 1
  apply lintegral_congr
  intro s
  let y := AddCircle.homeomorphCircle' s
  have hspeed := tubeLongitudinalSpeed_pos K y
  have hmass :=
    (the_actual_logarithmic_cutoff_slope_is_nonnegative_and_has_unit_mass_for_the_original_radial_measure
      L hL).2 K R hR.le hRt
  calc
    _ = ∫⁻ r : TubeRadial K in {r : TubeRadial K | (r : ℝ) < R},
          ENNReal.ofReal (cutoffSlope L r) * ENNReal.ofReal (T y) ∂tubeRadialMeasure K := by
      apply setLIntegral_congr_fun (measurableSet_lt continuous_subtype_val.measurable measurable_const)
      intro r hr
      have hr' : (r : ℝ) < R := hr
      have hpos : 0 < (r : ℝ) := r.property.1
      let a := cutoffSlope L r * (ν / (r : ℝ)) * (T y / tubeLongitudinalSpeed K y)
      have hpoint (z : TubeAngle) : f (tubePolarPoint K s r z) = a := by
        let x := nativeTubeSourceOfPoint K (tubePolarPoint K s r z) (tubePolarPoint_mem_tube K s r z)
        have hx : (x : Source) = (y,(r : ℝ) • circleCoordinates (AddCircle.homeomorphCircle' z)) :=
          tubeInverse_tubePolarPoint K s r z
        have hn : ‖x.1.2‖ = (r : ℝ) := by
          rw [hx]
          simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, circleCoordinates_norm, mul_one]
        have h := hread x (hn.trans_lt hr')
        rw [nativeTubeParam_sourceOfPoint, hn, hx] at h
        exact h
      simp only [hpoint, lintegral_const, measure_univ, mul_one]
      have hd : 0 ≤ tubeLongitudinalSpeed K y / ν := div_nonneg hspeed.le hν.le
      have hsl := (the_actual_logarithmic_cutoff_slope_is_nonnegative_and_has_unit_mass_for_the_original_radial_measure
        L hL).1 r hpos
      rw [← ENNReal.ofReal_mul hpos.le, ← ENNReal.ofReal_mul (mul_nonneg hpos.le hd),
        ← ENNReal.ofReal_mul hsl]
      apply congrArg ENNReal.ofReal
      change (r : ℝ) * (tubeLongitudinalSpeed K y / ν) * a = cutoffSlope L r * T y
      unfold a
      field_simp
    _ = _ := by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hmass, one_mul]

theorem the_whole_native_polar_flux_integrates_to_the_signed_longitudinal_average_with_both_haar_factors :
  ∀ (K : Representative) (ν L R : ℝ), 0 < ν → 0 < L →
    Real.exp (-L) < R → R ≤ innerRadius K →
    let μ := patchedConeMeasure K ν
    let σ := fun z : TubeAngle => AddCircle.homeomorphCircle' z
    ∀ (T : Circle → ℝ) (f : Complement K → ℝ), Continuous T → Measurable f →
    (∀ p, p ∉ complementTubeBall K R → f p = 0) →
    (∀ x : nativeTubeSourceOpen K, ‖x.1.2‖ < R →
      f (nativeTubeParam K x) =
        cutoffSlope L ‖x.1.2‖ * (ν / ‖x.1.2‖) * (T x.1.1 / tubeLongitudinalSpeed K x.1.1)) →
    Integrable f μ ∧
    (∫ p, f p ∂μ) = (2 * Real.pi)^2 * ∫ s : TubeAngle, T (σ s) ∂AddCircle.haarAddCircle := by
  intro K ν L R hν hL hR hinner μ σ T f hT hf hsupp hread
  have hcont : Continuous (fun s : TubeAngle => T (σ s)) :=
    hT.comp AddCircle.homeomorphCircle'.continuous
  have hti : Integrable (fun s : TubeAngle => T (σ s)) AddCircle.haarAddCircle :=
    integrableOn_univ.mp (hcont.continuousOn.integrableOn_compact isCompact_univ)
  have hpos := positive_part K ν L R hν hL hR hinner T f hf hsupp hread
  have hneg := positive_part K ν L R hν hL hR hinner (fun y => -T y) (fun p => -f p)
    hf.neg (fun p hp => by simp [hsupp p hp]) (by
      intro x hx
      rw [hread x hx, neg_div, mul_neg])
  have hfabs : Measurable (fun p => |f p|) := by
    simpa only [Real.norm_eq_abs] using hf.norm
  have habs := positive_part K ν L R hν hL hR hinner (fun y => |T y|) (fun p => |f p|)
    hfabs (fun p hp => by simp [hsupp p hp]) (by
      intro x hx
      have hr : 0 < ‖x.1.2‖ := norm_pos_iff.mpr x.property.2
      have hs := (the_actual_logarithmic_cutoff_slope_is_nonnegative_and_has_unit_mass_for_the_original_radial_measure
        L hL).1 _ hr
      rw [hread x hx, abs_mul, abs_of_nonneg (mul_nonneg hs (div_nonneg hν.le hr.le)),
        abs_div, abs_of_pos (tubeLongitudinalSpeed_pos K _)])
  have hi : Integrable f μ := by
    apply (integrable_norm_iff hf.aestronglyMeasurable).mp
    simp only [Real.norm_eq_abs]
    refine ⟨hfabs.aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun p => abs_nonneg (f p)))).mpr
    unfold μ
    rw [habs]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun s => abs_nonneg (T (σ s))))).mp
        hti.abs.hasFiniteIntegral)
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hti]
  unfold μ σ
  rw [hpos, hneg, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _), mul_sub]

end KnotHolonomy.ProofExecution20261113.OriginalSignedRadialFluxIntegratesAgainstTheTruePatchedConeMeasure
