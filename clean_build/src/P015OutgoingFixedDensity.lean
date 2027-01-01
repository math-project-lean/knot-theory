import P015OriginalCollarMeasure
import P015FixedMetricSmooth
import P015SameWitnessCylinder
import Mathlib.MeasureTheory.Integral.IntegrableOn

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function MeasureTheory Filter
open scoped ContDiff Topology Manifold ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingPhysicalMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourcePositiveMetricGram
open KnotHolonomy.Dots.SharedGeometry
open GG41Original GG41Product GG41ProductMeasure GG41CollarMeasure
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

theorem outgoingFixedBoundaryGram_positive
    (i : OutgoingChartIndex x d n hn) (q : BoundaryCoord)
    (hq : q ∈ (outgoingFixedBoundaryChart x d n hn i).target) :
    0 < (boundaryGram (outgoingFixedBoundaryForm x d n hn B.g i q)).det := by
  have he : metricGram (Pi.basisFun ℝ (Fin 3)) (outgoingFixedBoundaryForm x d n hn B.g i q) =
      boundaryGram (outgoingFixedBoundaryForm x d n hn B.g i q) := by
    ext j k
    simp [metricGram,boundaryGram]
  rw [← he]
  exact metricGram_det_pos _ _
    (outgoingFixedBoundaryForm_symmetric x d n hn B.g B.cap_symmetric i q)
    (outgoingFixedBoundaryForm_positive_on_target x d n hn B.g B.cap_positive i q hq)

theorem outgoingE4FixedBoundary_density
    (i : OutgoingChartIndex x d n hn) (q : BoundaryCoord)
    (hq : q ∈ (outgoingFixedBoundaryChart x d n hn i).target) :
    ENNReal.ofReal (metricDensity (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (e4ProductForm (outgoingFixedBoundaryForm x d n hn B.g i q))) =
      outgoingFixedBoundaryDensity x d n hn B.g i q := by
  rw [e4ProductForm_density]
  change ENNReal.ofReal (Real.sqrt (boundaryGram (outgoingFixedBoundaryForm x d n hn B.g i q)).det) =
    ENNReal.ofReal (Real.sqrt |(boundaryGram (outgoingFixedBoundaryForm x d n hn B.g i q)).det|)
  rw [abs_of_pos (outgoingFixedBoundaryGram_positive x d n S hn anchor B i q hq)]

theorem outgoingFixedBoundaryDensity_continuousOn (i : OutgoingChartIndex x d n hn) :
    ContinuousOn (outgoingFixedBoundaryDensity x d n hn B.g i)
      (outgoingFixedBoundaryChart x d n hn i).target := by
  have hF := outgoingFixedBoundaryForm_smooth x d n hn B.g B.cap_symmetric B.cap_quadratic_smooth i
  have hd : Continuous (fun A : BoundaryForm => ENNReal.ofReal (Real.sqrt |(boundaryGram A).det|)) := by
    apply ENNReal.continuous_ofReal.comp
    apply Real.continuous_sqrt.comp
    apply continuous_abs.comp
    unfold boundaryGram
    fun_prop
  exact hd.comp_continuousOn hF.continuousOn

theorem outgoingFixedDensity_product_integral
    (i : OutgoingChartIndex x d n hn) (U : Set BoundaryCoord) (J : Set ℝ)
    (hU : MeasurableSet U) (hsub : U ⊆ (outgoingFixedBoundaryChart x d n hn i).target) :
    (∫⁻ p in U ×ˢ J, outgoingFixedBoundaryDensity x d n hn B.g i p.1
        ∂((volume : Measure BoundaryCoord).prod (volume : Measure ℝ))) =
      (∫⁻ q in U, outgoingFixedBoundaryDensity x d n hn B.g i q) * volume J := by
  have hf : AEMeasurable (outgoingFixedBoundaryDensity x d n hn B.g i) (volume.restrict U) :=
    ((outgoingFixedBoundaryDensity_continuousOn x d n S hn anchor B i).mono hsub).aemeasurable hU
  have h := lintegral_prod_mul (μ := (volume : Measure BoundaryCoord).restrict U)
    (ν := (volume : Measure ℝ).restrict J) hf
    (aemeasurable_const : AEMeasurable (fun _ : ℝ => (1 : ℝ≥0∞)) (volume.restrict J))
  rw [Measure.prod_restrict] at h
  simpa only [mul_one,lintegral_const,Measure.restrict_apply_univ,one_mul] using h

#print axioms outgoingE4FixedBoundary_density
#print axioms outgoingFixedDensity_product_integral
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingPhysicalMeasure
