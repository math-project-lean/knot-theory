import KnotHolonomy.Dots.Development.SphereIntegration.ComplementTubeBall
import KnotHolonomy.Dots.Development.SphereIntegration.TubeJacobianBounds

/-! Finite total spatial volume of the actual patched-cone metric. The proof
uses the exact inner density, a uniform positive true Jacobian, compactness
away from the knot, and the proved finite native round measure. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric MeasureTheory
open scoped ENNReal

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalTwoFrame KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection

/-- The actual speed has a genuine uniform upper bound on the original circle. -/
theorem tubeLongitudinalSpeed_uniform_upper (K : Representative) :
    ∃ B : ℝ, ∀ s : Circle, tubeLongitudinalSpeed K s ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_univ : IsCompact (univ : Set Circle)).bddAbove_image
    (tubeLongitudinalSpeed_continuous K).continuousOn
  exact ⟨B, fun s => hB ⟨s, mem_univ s, rfl⟩⟩

/-- A finite global bound on the actual intrinsic volume ratio. Near the
removed knot this comes from the proved exact product-cone density, rather
than from compactness of the noncompact punctured complement. -/
theorem patchedConeVolumeRatio_uniform_upper (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) :
    ∃ C : ℝ, ∀ p : Complement K, patchedConeVolumeRatio K nu z₀ p ≤ C := by
  obtain ⟨R₀, m, M, hR₀, hRt, hm, _, _, hJ⟩ := exists_uniform_tubeJacobian_bounds K
  let R := min R₀ (innerRadius K)
  have hR : 0 < R := lt_min hR₀ (innerRadius_pos K)
  have hRt' : R ≤ tubeRadius K := (min_le_left _ _).trans hRt.le
  obtain ⟨B, hB⟩ := tubeLongitudinalSpeed_uniform_upper K
  obtain ⟨C, hC⟩ := (complementTubeBall_compl_isCompact K hR hRt').bddAbove_image
    (patchedConeVolumeRatio_continuous K nu z₀).continuousOn
  refine ⟨max (B / nu / m) C, fun p => ?_⟩
  by_cases hp : p ∈ complementTubeBall K R
  · obtain ⟨ht, hr⟩ := (mem_complementTubeBall_iff K hRt' p).mp hp
    let x := nativeTubeSourceOfPoint K p ht
    have hxi : ‖x.1.2‖ ≤ innerRadius K := hr.le.trans (min_le_right _ _)
    have hxR : (x : Source) ∈ closedRadialDomain R₀ := hr.le.trans (min_le_left _ _)
    have hd := patchedConeVolumeRatio_mul_tubeJacobian K hnu z₀ x hxi
    rw [nativeTubeParam_sourceOfPoint] at hd
    have hlow := (hJ (x : Source) hxR).1
    have hb : patchedConeVolumeRatio K nu z₀ p * m ≤ B / nu := by
      calc
        _ ≤ patchedConeVolumeRatio K nu z₀ p * tubeCartesianJacobian K (x : Source) :=
          mul_le_mul_of_nonneg_left hlow (patchedConeVolumeRatio_pos K hnu.ne' z₀ p).le
        _ = tubeLongitudinalSpeed K x.1.1 / nu := hd
        _ ≤ B / nu := div_le_div_of_nonneg_right (hB _) hnu.le
    exact ((le_div_iff₀ hm).mpr hb).trans (le_max_left _ _)
  · exact (hC ⟨p, hp, rfl⟩).trans (le_max_right _ _)

/-- Genuine finite total spatial measure. No assertion is made that the
unbounded time cylinder has finite total measure. -/
theorem patchedConeMeasure_isFinite (K : Representative) {nu : ℝ} (hnu : 0 < nu) :
    IsFiniteMeasure (patchedConeMeasure K nu) := by
  obtain ⟨C, hC⟩ := patchedConeVolumeRatio_uniform_upper K hnu 1
  constructor
  rw [patchedConeMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc
    _ ≤ ∫⁻ _ : Complement K, ENNReal.ofReal C ∂complementMeasure K :=
      lintegral_mono (fun p => ENNReal.ofReal_le_ofReal (hC p))
    _ = ENNReal.ofReal C * complementMeasure K univ := lintegral_const _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

end KnotHolonomy.Dots.Development.SphereIntegration
