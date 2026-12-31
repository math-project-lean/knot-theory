import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisPhysicalWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisOrientationSmooth
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeCoreTransport

noncomputable section
open Set Filter Function MeasureTheory Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002HigherFullAxisOrientationSmooth
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 120000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisWeakDensityTransport
universe u

/-- The exact original cone density used in the completed full-cover weak
read theorem has the same null sets as flat volume on every window inside
the actual source, after its null normal axis is removed. The conclusion
retains the actual off-axis subtype, so it applies to its literal fiber read.
No identification with the separately normalized cover density is used. -/
theorem same_original_full_cover_weak_read_has_its_flat_almost_everywhere_value
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hNu : 0 < nu)
    (s : Completion.Surface disk) (W : Set (Model 4)) (hW : IsOpen W)
    (hWU : W ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (P : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart → Prop)
    (hP : ∀ᵐ z ∂
      (((volume : Measure (Model 4)).comap
          (Subtype.val : ASDAdjoint.OffAxisSource (G := S.completion) nu
            (S.atlas.charts s).chart → Model 4)).withDensity
        (fun z => ENNReal.ofReal (originalConeVolumeDensity nu
          (S.metricData.surfaceMetrics s) z.val))).restrict (Subtype.val ⁻¹' W), P z) :
    ∀ᵐ z ∂(volume : Measure (Model 4)).restrict W,
      ∃ hz : z ∈ ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
        P ⟨z,hz⟩ := by
  classical
  let Off := ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart
  let rho := originalConeVolumeDensity nu (S.metricData.surfaceMetrics s)
  let m0 := (volume : Measure (Model 4)).comap (Subtype.val : Off → Model 4)
  have hOff : MeasurableSet Off :=
    (actual_original_off_axis_source_open S.completion nu (S.atlas.charts s).chart).measurableSet
  have hRho : Measurable (fun z : Off => ENNReal.ofReal (rho z.val)) :=
    ENNReal.measurable_ofReal.comp
      ((original_cone_volume_density_continuous nu (S.metricData.surfaceMetrics s)).measurable.comp
        measurable_subtype_coe)
  have hPositive (z : Off) : ENNReal.ofReal (rho z.val) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr
      (original_cone_volume_density_pos hNu (S.metricData.surfaceMetrics s) z.val))
  have hWeighted : ∀ᵐ z ∂m0.withDensity (fun z : Off => ENNReal.ofReal (rho z.val)),
      z.val ∈ W → P z :=
    (ae_restrict_iff' (hW.measurableSet.preimage measurable_subtype_coe)).mp hP
  have hRaw : ∀ᵐ z ∂m0, z.val ∈ W → P z := by
    filter_upwards [(ae_withDensity_iff hRho).mp hWeighted] with z hz
    exact hz (hPositive z)
  have hOnOff : ∀ᵐ z ∂(volume : Measure (Model 4)).restrict Off,
      z ∈ W → ∃ hz : z ∈ Off, P ⟨z,hz⟩ := by
    apply (ae_restrict_iff_subtype hOff).mpr
    filter_upwards [hRaw] with z hz hzW
    exact ⟨z.property,hz hzW⟩
  have hOutsideAxis : ∀ᵐ z ∂(volume : Measure (Model 4)),
      ASDGeometry.normalProjection z ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using original_normal_axis_volume_zero
  apply (ae_restrict_iff' hW.measurableSet).mpr
  filter_upwards [(ae_restrict_iff' hOff).mp hOnOff,hOutsideAxis] with z hz hzAxis hzW
  have hzOff : z ∈ Off := by
    change z ∈ ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart
    rw [same_actual_off_axis_source_is_the_original_source_minus_its_normal_axis]
    exact ⟨hWU hzW,hzAxis⟩
  exact hz hzOff hzW

/-- Equality of arbitrary full-coordinate representatives in the exact
weighted off-axis measure is equality in the original full flat window.
No measurable representative of a preferred frame is assumed. -/
theorem same_original_full_cover_weighted_zero_read_equality_is_flat_equality
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hNu : 0 < nu)
    (s : Completion.Surface disk) (W : Set (Model 4)) (hW : IsOpen W)
    (hWU : W ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    {F : Type*} (f g : Model 4 → F)
    (hfg : (fun z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart => f z.val)
      =ᵐ[(((volume : Measure (Model 4)).comap Subtype.val).withDensity
        (fun z => ENNReal.ofReal (originalConeVolumeDensity nu
          (S.metricData.surfaceMetrics s) z.val))).restrict (Subtype.val ⁻¹' W)]
      (fun z => g z.val)) :
    f =ᵐ[(volume : Measure (Model 4)).restrict W] g := by
  filter_upwards [same_original_full_cover_weak_read_has_its_flat_almost_everywhere_value
    S hNu s W hW hWU (fun z => f z.val = g z.val) hfg] with z hz
  exact hz.choose_spec

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisWeakDensityTransport
