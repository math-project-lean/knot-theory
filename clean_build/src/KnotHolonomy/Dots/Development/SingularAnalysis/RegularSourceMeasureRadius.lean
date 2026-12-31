import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceMeasureTransport

/-! The exact smaller-radius a.e. support of the regular source measure. -/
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

/-- Almost every actual regular source point lies in the stated normal ball. -/
theorem regularSourceMeasure_ae_radius (K : Representative) {R : ℝ} (hR : R ≤ innerRadius K) :
    ∀ᵐ x ∂regularTubeSourceMeasure K R, ‖x.2‖ < R := by
  rw [regularSourceMeasure_eq_coordinate_map K (by norm_num : (0 : ℝ)<1) hR,
    ENNReal.ofReal_one, one_smul]
  apply (ae_map_iff (nativeTubeSourceCoordinates_measurable K).aemeasurable
    (isOpen_lt continuous_snd.norm continuous_const).measurableSet).mpr
  have hRt : R ≤ tubeRadius K := hR.trans ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le
  filter_upwards [ae_restrict_mem (complementTubeBall_isOpen K hRt).measurableSet] with p hp
  have ht := (mem_complementTubeBall_iff K hRt p).mp hp
  rw [nativeTubeSourceCoordinates_eq K ht.1]
  exact ht.2

/-- The inherited genuine punctured measure has the same exact a.e. radius bound. -/
theorem regularOpenSourceMeasure_ae_radius (K : Representative) {R : ℝ} (hR : R ≤ innerRadius K) :
    ∀ᵐ x ∂regularOpenSourceMeasure K R, ‖x.1.2‖ < R := by
  have h := regularSourceMeasure_ae_radius K hR
  rw [← regularOpenSourceMeasure_map_inclusion K hR] at h
  exact (ae_map_iff measurable_subtype_coe.aemeasurable
    (isOpen_lt continuous_snd.norm continuous_const).measurableSet).mp h

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
