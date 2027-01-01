import KnotHolonomy.ContractRevision20261029.ActualRoughEndChartCoefficients
import KnotHolonomy.ContractRevision20261021.RoughNormalCoverMeasurability
import KnotHolonomy.ContractRevision20261021.MetricNormalCoverLp

/-! The literal normal-cover lift of the original rough boundary suspension
has local L2, derived from its original boundary L2 carrier. The fixed-chart
coefficients are measurable by the actual finite reconstruction. The same
physical metric-volume bound then gives ordinary local L2, and the retained
normal-cover volume law gives L2 including the normal axis. No weak jet,
individual derivative, or H1 premise on the original unknown is used.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualRoughEndNormalL2
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFixedChartTensorAssembly NativeProductEndSmoothOneForm
open NativeProductEndInverse NativeEndParameterGeometry NativeCanonicalNormalTensor
open KnotHolonomy.ContractRevision20261021
open CovariantWeakSobolev LocalMetricCoordinates ActualEndFixedFiberCoordinates
open ActualProductEndCoordinateChart ActualProductEndMeasure MetricWeakClosedness
open ActualConeProductSourceL2
open RoughNormalCoverMeasurability MetricNormalCoverLp
open ActualEndSuspensionL2 ActualEndSuspensionTensor ActualSupportedEndSuspension
open ActualCompactEndChartTests ActualRoughEndChartCoefficients ActualEndSignedL2Readback

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

include hS in
/-- Every literal ordinary scalar coefficient of the same tail-supported
rough reconstruction is measurable on its original chart. -/
theorem actualRoughEnd_chartCoefficient_aestronglyMeasurable
    (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm) (hw : Measurable w)
    (a : ASDGeometry.Complement S.completion) (index : Fin 1 → Fin 4)
    (out : Fin ASDDomains.coefficientDimension)
    (C : Set (Model 4)) (hC : IsCompact C)
    (hsub : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      C ⊆ chartDomain AdjointModel (V := Fiber S.bundle) a) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    AEStronglyMeasurable (tensorCoefficient AdjointModel ASDDomains.coefficientBasis
      (actualEndTailZeroExtension S side (actualEndReconstructedTensor S z₀ side anchor w))
      a index out) (volume.restrict C) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  classical
  let U := chartDomain (n := 4) AdjointModel (V := Fiber S.bundle) a
  let V := U ∩ (extChartAt (𝓡 4) a).symm ⁻¹' actualPhysicalTailSet S side
  have hchart : ContinuousOn (extChartAt (𝓡 4) a).symm U :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) a).mono inter_subset_left
  have hV : IsOpen V := hchart.isOpen_inter_preimage
    (nativeWeakChartDomain_isOpen (n := 4) AdjointModel (V := Fiber S.bundle) a)
    (actualPhysicalTailSet_isOpen S side)
  let point : V → actualFixedEndChartBase S.bundle S.adjoint side a := fun z =>
    ⟨(extChartAt (𝓡 4) a).symm z.val,
      ⟨nativeTensorChartBase_inverse_mem AdjointModel a z.val z.property.1,
        actualPhysicalTailSet_subset_end S side z.property.2⟩⟩
  have hp : Continuous point := by
    apply Continuous.subtype_mk
    exact (hchart.mono inter_subset_left).comp_continuous continuous_subtype_val
      (fun z : V => z.property)
  have hparameter : Continuous (fun z : V => nativeProductEndParameter S.completion
      side anchor (point z).val) := by
    have hc : ContinuousOn (nativeProductEndParameter S.completion side anchor)
        (physicalEndOpen S.completion side) := fun q hq =>
      (nativeProductEndParameter_contMDiffAt S.completion side anchor q hq).continuousAt.continuousWithinAt
    exact hc.comp_continuous (continuous_subtype_val.comp hp) (fun z => (point z).property.2)
  let f : V → ℝ := fun z => actualEndRawOneFormCoefficient S z₀ side anchor a index out
    (point z).val (w (nativeProductEndParameter S.completion side anchor (point z).val))
  have hf : Measurable f := by
    dsimp only [f]
    have hwm : Measurable (fun z : V =>
        w (nativeProductEndParameter S.completion side anchor (point z).val)) :=
      hw.comp hparameter.measurable
    have hpair : Measurable (fun z : V =>
        (point z, w (nativeProductEndParameter S.completion side anchor (point z).val))) :=
      hp.measurable.prodMk hwm
    have hraw := actualEndRawOneFormCoefficient_joint_continuous S
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS.metric.1)) z₀ side anchor a index out
    have hrawM : Measurable (fun z : (actualFixedEndChartBase S.bundle S.adjoint side a) ×
        RealForm => actualEndRawOneFormCoefficient S z₀ side anchor a index out z.1.val z.2) :=
      hraw.measurable
    change Measurable ((fun z : (actualFixedEndChartBase S.bundle S.adjoint side a) × RealForm =>
      actualEndRawOneFormCoefficient S z₀ side anchor a index out z.1.val z.2) ∘
        (fun z : V => (point z,
          w (nativeProductEndParameter S.completion side anchor (point z).val))))
    exact Measurable.comp hrawM hpair
  let F : Model 4 → ℝ := fun z => if hz : z ∈ V then f ⟨z,hz⟩ else 0
  have hF : Measurable F := hf.dite measurable_const hV.measurableSet
  apply hF.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem hC.measurableSet] with z hzC
  have hz : z ∈ U := hsub hzC
  let q := (extChartAt (𝓡 4) a).symm z
  have hq : q ∈ nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) a :=
    nativeTensorChartBase_inverse_mem AdjointModel a z hz
  have hzq : extChartAt (𝓡 4) a q = z := (extChartAt (𝓡 4) a).right_inv hz.1
  let T := actualEndTailZeroExtension S side (actualEndReconstructedTensor S z₀ side anchor w)
  have hcoeff := fixedTensorCoefficient_eq_actual AdjointModel ASDDomains.coefficientBasis
    T a q hq index out
  rw [hzq] at hcoeff
  change F z = tensorCoefficient AdjointModel ASDDomains.coefficientBasis T a index out z
  rw [← hcoeff]
  by_cases htail : q ∈ actualPhysicalTailSet S side
  · have hzV : z ∈ V := ⟨hz,htail⟩
    change (if hz : z ∈ V then f ⟨z,hz⟩ else 0) = _
    rw [dif_pos hzV]
    change actualEndRawOneFormCoefficient S z₀ side anchor a index out q
      (w (nativeProductEndParameter S.completion side anchor q)) =
        (fixedFiberBasis AdjointModel ASDDomains.coefficientBasis a q hq).repr
          (T q (fun j => fixedTangentBasis AdjointModel a q hq (index j))) out
    change _ = (fixedFiberBasis AdjointModel ASDDomains.coefficientBasis a q hq).repr
      ((if q ∈ actualPhysicalTailSet S side then actualEndReconstructedTensor S z₀ side anchor w q
        else 0) (fun j => fixedTangentBasis AdjointModel a q hq (index j))) out
    rw [if_pos htail]
    obtain ⟨p,ht,hp⟩ := htail
    have hpa : nativeProductEndPoint S.completion side p ∈
        nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) a := by
      rw [hp]
      exact hq
    have hpar : nativeProductEndParameter S.completion side anchor q = p := by
      rw [← hp, nativeProductEndParameter_point]
    rw [hpar]
    have he := (actualEndRawOneFormCoefficient_reconstruct S hS z₀ side anchor a p ht hpa w index out).trans
      (fixedTensorCoefficient_eq_actual AdjointModel ASDDomains.coefficientBasis
        (actualEndReconstructedTensor S z₀ side anchor w) a
        (nativeProductEndPoint S.completion side p) hpa index out)
    rw [hp] at he
    exact he.trans (fixedTensorCoefficient_eq_actual AdjointModel ASDDomains.coefficientBasis
      (actualEndReconstructedTensor S z₀ side anchor w) a q hq index out).symm
  · have hzV : z ∉ V := fun hh => htail hh.2
    change (if hz : z ∈ V then f ⟨z,hz⟩ else 0) = _
    rw [dif_neg hzV]
    change 0 = (fixedFiberBasis AdjointModel ASDDomains.coefficientBasis a q hq).repr
      ((if q ∈ actualPhysicalTailSet S side then actualEndReconstructedTensor S z₀ side anchor w q
        else 0) (fun j => fixedTangentBasis AdjointModel a q hq (index j))) out
    rw [if_neg htail, ContinuousMultilinearMap.zero_apply, map_zero]
    rfl

include hS in
/-- Original chart local L2 follows from the same physical L2 vector and
the preceding derived scalar measurability. -/
theorem actualRoughEnd_chartCoefficient_locallyL2
    (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm) (hw : Measurable w)
    (hL2 : MemLp w 2 (nativeProductEndTailMeasure K (nu : ℝ) side)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ a index out, LocallyL2 (chartDomain AdjointModel (V := Fiber S.bundle) a)
      (tensorCoefficient AdjointModel ASDDomains.coefficientBasis
        (actualEndTailZeroExtension S side (actualEndReconstructedTensor S z₀ side anchor w))
        a index out) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let T := actualEndTailZeroExtension S side (actualEndReconstructedTensor S z₀ side anchor w)
  have hT : MemLp (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis (fun _ => 1) T) 2 S.measure := by
    apply actualEndTailZeroExtension_memLp S side
    rw [actualEndReconstructedTensor_coefficients]
    exact actualEndReconstructionCoefficients_memLp S hS hS.metric.1 z₀ side anchor w hL2
  intro a index out C hC hsub
  have hm := actualRoughEnd_chartCoefficient_aestronglyMeasurable S hS z₀ side anchor w hw
    a index out C hC hsub
  obtain ⟨L,hL,hbound⟩ := actualAdjointTensorCoefficient_eLpNorm_compact_bound
    S.completion S.metricData.metric S.measure S.bundle S.adjoint
    hS.volume ASDDomains.coefficientBasis a 1 C hC hsub
  change eLpNorm _ 2 (volume.restrict C) < ⊤
  exact (hbound T index out hT.aestronglyMeasurable hm).trans_lt
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hL) hT)

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup

include hS in
/-- The literal full normal lift is measurable, with its retained zero
values on the axis. This is derived before any weak derivative exists. -/
theorem actualRoughEnd_normal_aestronglyMeasurable
    (s : Completion.Surface d) (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm) (hw : Measurable w)
    (hL2 : MemLp w 2 (nativeProductEndTailMeasure K (nu : ℝ) side)) :
    AEStronglyMeasurable (nativeNormalTensorPullback S s
      (actualEndTailZeroExtension S side (actualEndReconstructedTensor S z₀ side anchor w))) volume := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact roughNormalTensor_aestronglyMeasurable S hS s _
    (actualRoughEnd_chartCoefficient_locallyL2 S hS z₀ side anchor w hw hL2)

include hS in
/-- Local L2 in the original full normal-cover volume, including the axis,
for the same physical rough end tensor. -/
theorem actualRoughEnd_normal_compact_memLp
    (s : Completion.Surface d) (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm) (hw : Measurable w)
    (hL2 : MemLp w 2 (nativeProductEndTailMeasure K (nu : ℝ) side))
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    MemLp (nativeNormalTensorPullback S s
      (actualEndTailZeroExtension S side (actualEndReconstructedTensor S z₀ side anchor w))) 2
        (volume.restrict P) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let T := actualEndTailZeroExtension S side (actualEndReconstructedTensor S z₀ side anchor w)
  have hT : MemLp (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) T) 2 S.measure := by
    apply actualEndTailZeroExtension_memLp S side
    rw [actualEndReconstructedTensor_coefficients]
    exact actualEndReconstructionCoefficients_memLp S hS hS.metric.1 z₀ side anchor w hL2
  exact actualNormalCoverTensor_compact_memLp S hS anchor.val s P hP hsub 1 T
    (nativeNormalTensorPullback S s T)
    (actualRoughEnd_normal_aestronglyMeasurable S hS s z₀ side anchor w hw hL2).restrict
    (nativeNormalTensorPullback_offAxis S s T) hT

include hS in
theorem actualSignedBoundaryInput_measurable_memLp
    (c : ℝ) (hc : c*c=1) (side : Bool)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (chi : ℝ → ℝ) (hchi : Continuous chi) (hcchi : HasCompactSupport chi) :
    Measurable (fun p : NativeEndProduct K side => actualScalarSignCoordinates c
      (chi p.2.val • u p.1)) ∧
    MemLp (fun p : NativeEndProduct K side => actualScalarSignCoordinates c
      (chi p.2.val • u p.1)) 2 (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  have htime : Measurable (fun p : NativeEndProduct K side => chi p.2.val) :=
    hchi.measurable.comp (measurable_subtype_coe.comp measurable_snd)
  have hvalue : Measurable (fun p : NativeEndProduct K side => u p.1) :=
    (Lp.stronglyMeasurable u).measurable.comp measurable_fst
  have hm := actualConeProductField_compact_memLp (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1) u chi hchi hcchi
  have htail := (hm.mono_measure (Measure.prod_mono (le_refl _)
    (Measure.restrict_le_self (s := Ioi (1 : ℝ))))).comp_measurePreserving
      (actualEndTailProduct_timeInclusion_measurePreserving (K := K) (nu := nu) side)
  exact ⟨(actualScalarSignCoordinates_continuous c).measurable.comp (htime.smul hvalue),
    actualScalarSignCoordinates_memLp _ c hc htail⟩

include hS in
/-- Unconditional normal L2 supplier for the original signed boundary
suspension. Its only field input is the original boundary L2 element. -/
theorem actualSignedBoundarySuspension_normal_compact_memLp
    (s : Completion.Surface d) (c : ℝ) (hc : c*c=1) (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (chi : ℝ → ℝ) (hchi : Continuous chi) (hcchi : HasCompactSupport chi)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    MemLp (nativeNormalTensorPullback S s
      (actualSignedBoundarySuspension S c z₀ side anchor u chi)) 2 (volume.restrict P) := by
  obtain ⟨hm,hL2⟩ := actualSignedBoundaryInput_measurable_memLp S hS c hc side u chi hchi hcchi
  exact actualRoughEnd_normal_compact_memLp S hS s z₀ side anchor _ hm hL2 P hP hsub

include hS in
theorem actualSignedFullSourceInput_measurable_memLp
    (c : ℝ) (hc : c*c=1) (side : Bool)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (chi chiTime : ℝ → ℝ) (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hchiTime : Continuous chiTime) (hcchi : HasCompactSupport chi) :
    Measurable (fun p : NativeEndProduct K side => actualScalarSignCoordinates c
      (actualConeProductSource _ u w chi chiTime c (p.1,p.2.val))) ∧
    MemLp (fun p : NativeEndProduct K side => actualScalarSignCoordinates c
      (actualConeProductSource _ u w chi chiTime c (p.1,p.2.val))) 2
        (nativeProductEndTailMeasure K (nu : ℝ) side) := by
  have hchiC : Continuous chi := continuous_iff_continuousAt.mpr (fun t => (hchi t).continuousAt)
  have htime : Measurable (fun p : NativeEndProduct K side => chi p.2.val) :=
    hchiC.measurable.comp (measurable_subtype_coe.comp measurable_snd)
  have htimeD : Measurable (fun p : NativeEndProduct K side => chiTime p.2.val) :=
    hchiTime.measurable.comp (measurable_subtype_coe.comp measurable_snd)
  have hu : Measurable (fun p : NativeEndProduct K side => u p.1) :=
    (Lp.stronglyMeasurable u).measurable.comp measurable_fst
  have hw : Measurable (fun p : NativeEndProduct K side => w p.1) :=
    (Lp.stronglyMeasurable w).measurable.comp measurable_fst
  have hsource : Measurable (fun p : NativeEndProduct K side =>
      actualConeProductSource _ u w chi chiTime c (p.1,p.2.val)) :=
    (htimeD.smul hu).add ((measurable_const.mul htime).smul hw)
  have hm := actualConeProductSource_memLp (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1) u w chi chiTime hchi hchiTime hcchi c
  have htail := (hm.mono_measure (Measure.prod_mono (le_refl _)
    (Measure.restrict_le_self (s := Ioi (1 : ℝ))))).comp_measurePreserving
      (actualEndTailProduct_timeInclusion_measurePreserving (K := K) (nu := nu) side)
  exact ⟨(actualScalarSignCoordinates_continuous c).measurable.comp hsource,
    actualScalarSignCoordinates_memLp _ c hc htail⟩

include hS in
/-- The full source chi' u + c chi w has normal L2 in the same signed
four-coordinate isometry used by the physical weak pairing. This is its
coordinate encoding; the original scalar/selfdual target and its factor
one-half remain the target reconstruction in ActualSupportedEndSource. -/
theorem actualSignedFullSource_normal_compact_memLp
    (s : Completion.Surface d) (c : ℝ) (hc : c*c=1) (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (chi chiTime : ℝ → ℝ) (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hchiTime : Continuous chiTime) (hcchi : HasCompactSupport chi)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    MemLp (nativeNormalTensorPullback S s
      (actualEndTailZeroExtension S side (actualEndReconstructedTensor S z₀ side anchor
        (fun p => actualScalarSignCoordinates c
          (actualConeProductSource _ u w chi chiTime c (p.1,p.2.val)))))) 2
        (volume.restrict P) := by
  obtain ⟨hm,hL2⟩ := actualSignedFullSourceInput_measurable_memLp S hS c hc side
    u w chi chiTime hchi hchiTime hcchi
  exact actualRoughEnd_normal_compact_memLp S hS s z₀ side anchor _ hm hL2 P hP hsub

#print axioms actualRoughEnd_chartCoefficient_aestronglyMeasurable
#print axioms actualRoughEnd_chartCoefficient_locallyL2
#print axioms actualRoughEnd_normal_aestronglyMeasurable
#print axioms actualRoughEnd_normal_compact_memLp
#print axioms actualSignedBoundarySuspension_normal_compact_memLp
#print axioms actualSignedFullSource_normal_compact_memLp
end KnotHolonomy.ContractRevision20261029.ActualRoughEndNormalL2
end
