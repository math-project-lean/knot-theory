import KnotHolonomy.Dots.Development.SphereIntegration.RegularTubeCoverDegree

/-! Exact regular-source measure transport and a.e. concentration on the genuine
punctured source. Its topological support may meet the normal axis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology MeasureTheory
open scoped ENNReal
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open SphereIntegration ReferenceConnection
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- The literal regular measure is nu times the actual restricted native cone
measure pushed through the guarded, proved measurable tube coordinates. -/
theorem regularSourceMeasure_eq_coordinate_map (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    {R : ℝ} (hR : R ≤ innerRadius K) :
    regularTubeSourceMeasure K R = ENNReal.ofReal nu •
      Measure.map (nativeTubeSourceCoordinates K)
        ((patchedConeMeasure K nu).restrict (complementTubeBall K R)) := by
  apply Measure.ext_of_lintegral
  intro G hG
  rw [lintegral_smul_measure, lintegral_map hG (nativeTubeSourceCoordinates_measurable K),
    regularTubeSourceMeasure_lintegral_eq_scaled_native K hnu hR G hG]
  congr 1
  have hRt : R ≤ tubeRadius K := hR.trans ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le
  apply setLIntegral_congr_fun (complementTubeBall_isOpen K hRt).measurableSet
  intro p hp
  dsimp only
  rw [nativeTubeSourceCoordinates_eq K (complementTubeBall_subset K hRt hp)]

/-- The actual regular measure gives zero mass to the excluded normal axis and
the source exterior. This is an a.e. statement, not topological support containment. -/
theorem regularSourceMeasure_ae_mem (K : Representative) {R : ℝ} (hR : R ≤ innerRadius K) :
    ∀ᵐ x ∂regularTubeSourceMeasure K R, x ∈ (nativeTubeSourceOpen K : Set Source) := by
  rw [regularSourceMeasure_eq_coordinate_map K (by norm_num : (0 : ℝ)<1) hR,
    ENNReal.ofReal_one, one_smul]
  apply (ae_map_iff (nativeTubeSourceCoordinates_measurable K).aemeasurable
    (nativeTubeSourceOpen K).isOpen.measurableSet).mpr
  have hRt : R ≤ tubeRadius K := hR.trans ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le
  filter_upwards [ae_restrict_mem (complementTubeBall_isOpen K hRt).measurableSet] with p hp
  have ht := complementTubeBall_subset K hRt hp
  rw [nativeTubeSourceCoordinates_eq K ht]
  exact ⟨tubeInverse_mem_domain K ht,tubeInverse_normal_ne_zero K ht⟩

/-- The genuine punctured open source inherits the actual regular measure. -/
def regularOpenSourceMeasure (K : Representative) (R : ℝ) : Measure (nativeTubeSourceOpen K) :=
  (regularTubeSourceMeasure K R).comap (fun x : nativeTubeSourceOpen K => (x : Source))

/-- Pushing that inherited measure back by the actual inclusion recovers the
entire regular measure, since its omitted set has proved measure zero. -/
theorem regularOpenSourceMeasure_map_inclusion (K : Representative) {R : ℝ} (hR : R ≤ innerRadius K) :
    Measure.map (fun x : nativeTubeSourceOpen K => (x : Source)) (regularOpenSourceMeasure K R) =
      regularTubeSourceMeasure K R := by
  have h := map_comap_subtype_coe (nativeTubeSourceOpen K).isOpen.measurableSet
    (regularTubeSourceMeasure K R)
  exact h.trans (Measure.restrict_eq_self_of_ae_mem (regularSourceMeasure_ae_mem K hR))

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
