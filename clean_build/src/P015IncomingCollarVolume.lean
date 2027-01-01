import P015OriginalCollarMeasure
import P015IncomingFixedParameter
import P015SameWitness
import Mathlib.MeasureTheory.Integral.IntegrableOn

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
open Set Function MeasureTheory Filter
open scoped ContDiff Topology Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41IncomingCollarVolume
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceChartMetricDensity SourceCornerChartMeasure SourcePositiveMetricGram
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingGlobalMetric001 SourceActualIncomingPhysicalMeasure001
open SourceActualIncomingMetricWindows001
open GG41 GG41Original GG41Product GG41ProductMeasure GG41IncomingMeasure GG41CollarMeasure
local instance : Fact (Module.finrank ℝ E4 = 3+1) := ⟨by simp [E4]⟩
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩
local instance : MeasurableSpace UnitS3 := borel _
local instance : BorelSpace UnitS3 := ⟨rfl⟩
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hS : S.GeometryConditions) (hn : 0<n)

include hS in
/-- In the exact fixed raw parameter, the original cap metric is the genuine
boundary form plus unit raw-time metric, with its actual derivatives in both slots. -/
theorem incomingFixedParameterTensor_product
    (i : IncomingChartIndex) (w : E4) (hw : w ∈ incomingFixedParameterSource x d i)
    (ht : (originalProductCoordinates w).2 < incomingMetricUniformWidth x d) :
    actualParameterTensor (incomingGlobalTensor x d S hn) (incomingFixedParameter x d i) w =
      e4ProductForm (incomingFixedBoundaryForm x d S hn i (originalProductCoordinates w).1) := by
  have ht' : (incomingFixedParameterProduct x d i w).2.val < incomingMetricUniformWidth x d := by
    change (incomingFixedParameterTime x d w).val < _
    rw [incomingFixedParameterTime_value x d w hw.2]
    exact ht
  ext v z
  change incomingGlobalTensor x d S hn (incomingFixedParameter x d i w)
    (mfderiv (𝓡 4) (𝓡 4) (incomingFixedParameter x d i) w v)
    (mfderiv (𝓡 4) (𝓡 4) (incomingFixedParameter x d i) w z) = _
  rw [incomingFixedParameter_derivative x d i w v hw,
    incomingFixedParameter_derivative x d i w z hw]
  have h := incomingNativeProductTensor_product x d S hS hn
    (incomingFixedParameterProduct x d i w) ht'
    (incomingFixedBoundaryTangent i (originalProductCoordinates w).1 (originalProductCoordinates v).1,
      (originalProductCoordinates v).2)
    (incomingFixedBoundaryTangent i (originalProductCoordinates w).1 (originalProductCoordinates z).1,
      (originalProductCoordinates z).2)
  exact h

theorem incomingFixedBoundaryGram_positive
    (i : IncomingChartIndex) (q : BoundaryCoord) (hq : q ∈ (incomingFixedBoundaryChart i).target) :
    0 < (boundaryGram (incomingFixedBoundaryForm x d S hn i q)).det := by
  have he : metricGram (Pi.basisFun ℝ (Fin 3)) (incomingFixedBoundaryForm x d S hn i q) =
      boundaryGram (incomingFixedBoundaryForm x d S hn i q) := by
    ext j k
    simp [metricGram,boundaryGram]
  rw [← he]
  exact metricGram_det_pos _ _ (incomingFixedBoundaryForm_symmetric x d S hn i q)
    (incomingFixedBoundaryForm_positive x d S hn i q hq)

include hS in
/-- Actual original native cap volume, including the divisor, in every specified
fixed boundary chart and unchanged raw-time window. -/
theorem incomingActualMetricVolume_fixedParameter_image
    (i : IncomingChartIndex) (Q : Set E4) (hQ : MeasurableSet Q)
    (hsub : Q ⊆ incomingFixedParameterSource x d i)
    (ht : ∀ w ∈ Q, (originalProductCoordinates w).2 < incomingMetricUniformWidth x d) :
    incomingActualMetricVolume x d S hn (incomingFixedParameter x d i '' Q) =
      ∫⁻ w in Q, incomingFixedBoundaryDensity x d S hn i (originalProductCoordinates w).1 := by
  rw [incomingActualMetricVolume_parameter_image x d S hS hn _ Q hQ
    ((incomingFixedParameter_injOn x d i).mono hsub)
    (fun w hw => incomingFixedParameter_smoothAt x d i w (hsub hw))]
  apply setLIntegral_congr_fun hQ
  intro w hw
  have hTensor := incomingFixedParameterTensor_product x d S hS hn i w (hsub hw) (ht w hw)
  have hd : ENNReal.ofReal (metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (e4ProductForm (incomingFixedBoundaryForm x d S hn i (originalProductCoordinates w).1))) =
      incomingFixedBoundaryDensity x d S hn i (originalProductCoordinates w).1 := by
    rw [e4ProductForm_density]
    change ENNReal.ofReal (Real.sqrt (boundaryGram
      (incomingFixedBoundaryForm x d S hn i (originalProductCoordinates w).1)).det) =
        ENNReal.ofReal (Real.sqrt |(boundaryGram
          (incomingFixedBoundaryForm x d S hn i (originalProductCoordinates w).1)).det|)
    rw [abs_of_pos (incomingFixedBoundaryGram_positive x d S hn i _ (hsub hw).1)]
  exact (congrArg (fun A : E4 →L[ℝ] E4 →L[ℝ] ℝ =>
    ENNReal.ofReal (metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis A)) hTensor).trans hd

include hS in
theorem incomingFixedBoundaryDensity_continuousOn (i : IncomingChartIndex) :
    ContinuousOn (incomingFixedBoundaryDensity x d S hn i) (incomingFixedBoundaryChart i).target := by
  have hmaps : MapsTo incomingBoundaryCoordinateEquiv.symm (incomingFixedBoundaryChart i).target
      (chartAt NativeBoundaryCoord i.val).target := by
    intro q hq
    simpa only [incomingFixedBoundaryChart,incomingBoundaryChart_target,mem_preimage] using hq
  have hc := (incomingBoundaryMetricDensity_continuous x d S hS hn i.val).comp
    incomingBoundaryCoordinateEquiv.symm.continuous.continuousOn hmaps
  have hd := ENNReal.continuous_ofReal.comp_continuousOn hc
  apply hd.congr
  intro q hq
  exact (incomingFixedBoundaryDensity_is_original x d S hn i q hq).symm

include hS in
theorem incomingFixedDensity_product_integral
    (i : IncomingChartIndex) (U : Set BoundaryCoord) (J : Set ℝ)
    (hU : MeasurableSet U) (hsub : U ⊆ (incomingFixedBoundaryChart i).target) :
    (∫⁻ p in U ×ˢ J, incomingFixedBoundaryDensity x d S hn i p.1
        ∂((volume : Measure BoundaryCoord).prod (volume : Measure ℝ))) =
      (∫⁻ q in U, incomingFixedBoundaryDensity x d S hn i q) * volume J := by
  have hf : AEMeasurable (incomingFixedBoundaryDensity x d S hn i) (volume.restrict U) :=
    ((incomingFixedBoundaryDensity_continuousOn x d S hS hn i).mono hsub).aemeasurable hU
  have h := lintegral_prod_mul (μ := (volume : Measure BoundaryCoord).restrict U)
    (ν := (volume : Measure ℝ).restrict J) hf
    (aemeasurable_const : AEMeasurable (fun _ : ℝ => (1 : ℝ≥0∞)) (volume.restrict J))
  rw [Measure.prod_restrict] at h
  simpa only [mul_one,lintegral_const,Measure.restrict_apply_univ,one_mul] using h

include hS in
/-- The actual cap volume of a fixed-chart raw rectangle equals the canonical
boundary volume times the original Lebesgue raw-time length. -/
theorem incomingActualMetricVolume_fixedRectangle
    (i : IncomingChartIndex) (U : Set BoundaryCoord) (J : Set ℝ)
    (hU : MeasurableSet U) (hJ : MeasurableSet J)
    (hUt : U ⊆ (incomingFixedBoundaryChart i).target)
    (hJt : J ⊆ Ioo 0 (capAttachmentWidth x d))
    (hJs : ∀ s ∈ J, s < incomingMetricUniformWidth x d) :
    incomingActualMetricVolume x d S hn
      (incomingFixedParameter x d i '' (originalProductCoordinates.symm '' (U ×ˢ J))) =
      incomingCylinderMeasure x d S hS hn (((incomingFixedBoundaryChart i).symm '' U) ×ˢ J) := by
  have hQ : MeasurableSet (originalProductCoordinates.symm '' (U ×ˢ J)) :=
    originalProductCoordinates.symm.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr (hU.prod hJ)
  have hsub : originalProductCoordinates.symm '' (U ×ˢ J) ⊆ incomingFixedParameterSource x d i := by
    rintro _ ⟨p,hp,rfl⟩
    change (originalProductCoordinates (originalProductCoordinates.symm p)).1 ∈ _ ∧
      (originalProductCoordinates (originalProductCoordinates.symm p)).2 ∈ _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨hUt hp.1,hJt hp.2⟩
  have hsmall : ∀ w ∈ originalProductCoordinates.symm '' (U ×ˢ J),
      (originalProductCoordinates w).2 < incomingMetricUniformWidth x d := by
    rintro _ ⟨p,hp,rfl⟩
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hJs p.2 hp.2
  rw [incomingActualMetricVolume_fixedParameter_image x d S hS hn i _ hQ hsub hsmall,
    incomingCylinderMeasure_fixedChart_rectangle_all x d S hS hn i U J hU hUt]
  have hc := originalProductCoordinates_symm_measurePreserving.setLIntegral_comp_emb
    originalProductCoordinates.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun w : E4 => incomingFixedBoundaryDensity x d S hn i (originalProductCoordinates w).1) (U ×ˢ J)
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hc
  rw [← hc]
  exact incomingFixedDensity_product_integral x d S hS hn i U J hU hUt

#print axioms incomingFixedParameterTensor_product
#print axioms incomingActualMetricVolume_fixedParameter_image
#print axioms incomingActualMetricVolume_fixedRectangle

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41IncomingCollarVolume
