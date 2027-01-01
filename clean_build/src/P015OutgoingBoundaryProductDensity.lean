import P015OutgoingPhysicalCollarMeasure
import P015FixedMetricSmooth

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
open Set Function MeasureTheory
open scoped ContDiff Topology Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingPhysicalMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.Dots.SharedGeometry
open GG41Original GG41Product GG41ProductMeasure

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local instance : MeasurableSpace (OutgoingBoundary x d n) := borel _
local instance : BorelSpace (OutgoingBoundary x d n) := ⟨rfl⟩

theorem sameOutgoingFixedBoundaryDensity_continuousOn (i : OutgoingChartIndex x d n hn) :
    ContinuousOn (outgoingFixedBoundaryDensity x d n hn B.g i)
      (outgoingFixedBoundaryChart x d n hn i).target := by
  have hD : Continuous (fun A : BoundaryForm =>
      ENNReal.ofReal (Real.sqrt |(boundaryGram A).det|)) := by
    apply ENNReal.continuous_ofReal.comp
    unfold boundaryGram
    fun_prop
  exact hD.comp_continuousOn
    (outgoingFixedBoundaryForm_smooth x d n hn B.g B.physical.1 B.physical.2.2.1 i).continuousOn

theorem sameOutgoingBoundaryMeasure_fixedChart_image
    (i : OutgoingChartIndex x d n hn) (U : Set BoundaryCoord)
    (hU : MeasurableSet U) (hUt : U ⊆ (outgoingFixedBoundaryChart x d n hn i).target) :
    sameOutgoingBoundaryMeasure x d n S hn anchor B
      ((outgoingFixedBoundaryChart x d n hn i).symm '' U) =
      ∫⁻ q in U, outgoingFixedBoundaryDensity x d n hn B.g i q :=
  outgoingBoundaryMeasure_fixedChart_gram_all x d n hn B.g B.physical.1 B.physical.2.1
    B.physical.2.2.1 i U hU hUt

theorem sameOutgoingFixedDensity_product_integral
    (i : OutgoingChartIndex x d n hn) (U : Set BoundaryCoord) (J : Set ℝ)
    (hU : MeasurableSet U) (hUt : U ⊆ (outgoingFixedBoundaryChart x d n hn i).target) :
    (∫⁻ p in U ×ˢ J, outgoingFixedBoundaryDensity x d n hn B.g i p.1
      ∂((volume : Measure BoundaryCoord).prod (volume : Measure ℝ))) =
      (∫⁻ q in U, outgoingFixedBoundaryDensity x d n hn B.g i q) * volume J := by
  have hf : AEMeasurable (outgoingFixedBoundaryDensity x d n hn B.g i) (volume.restrict U) :=
    ((sameOutgoingFixedBoundaryDensity_continuousOn x d n S hn anchor B i).mono hUt).aemeasurable hU
  have h := lintegral_prod_mul (μ := (volume : Measure BoundaryCoord).restrict U)
    (ν := (volume : Measure ℝ).restrict J) hf
    (aemeasurable_const : AEMeasurable (fun _ : ℝ => (1 : ℝ≥0∞)) (volume.restrict J))
  rw [Measure.prod_restrict] at h
  simpa only [mul_one,lintegral_const,Measure.restrict_apply_univ,one_mul] using h

theorem sameOutgoingBoundaryProduct_fixedRectangle
    (i : OutgoingChartIndex x d n hn) (U : Set BoundaryCoord)
    (A : Set (outgoingSmallTime B.gamma))
    (hU : MeasurableSet U) (hA : MeasurableSet A)
    (hUt : U ⊆ (outgoingFixedBoundaryChart x d n hn i).target) :
    ((sameOutgoingBoundaryMeasure x d n S hn anchor B).prod (outgoingAcceptedRawTimeMeasure B.gamma))
      (((outgoingFixedBoundaryChart x d n hn i).symm '' U) ×ˢ A) =
      (∫⁻ q in U, outgoingFixedBoundaryDensity x d n hn B.g i q) * volume (Subtype.val '' A) := by
  letI := sameOutgoingBoundaryMeasure_finite x d n S hn anchor B
  letI := outgoingAcceptedRawTimeMeasure_finite B.gamma
  rw [Measure.prod_prod,sameOutgoingBoundaryMeasure_fixedChart_image x d n S hn anchor B i U hU hUt,
    outgoingAcceptedRawTimeMeasure_apply B.gamma A hA]

#print axioms sameOutgoingBoundaryProduct_fixedRectangle

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingPhysicalMeasure
