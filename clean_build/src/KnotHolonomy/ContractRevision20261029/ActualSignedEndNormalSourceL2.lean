import KnotHolonomy.ContractRevision20261029.ActualRoughEndNormalL2
import KnotHolonomy.ContractRevision20261029.ActualSupportedEndSource

/-! The SAME intrinsic scalar and selfdual two-form maximal sources have
local L2 in the original full normal-cover volume, including its zero-axis
values. We derive their literal ordinary-chart scalar measurability from
the original end inverse, then use the retained physical metric L2 bound.
The one-half and orientation in the two-form inverse are preserved. No
rough derivative, H1 admission, or alternative one-form encoding is used.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualSignedEndNormalSourceL2
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFixedChartTensorAssembly NativeProductEndSmoothOneForm
open NativeProductEndTangentBasis NativeProductEndAdjointFrame NativeProductEndInverse
open NativeEndParameterGeometry NativeEndTranslation NativeCanonicalNormalTensor
open KnotHolonomy.ContractRevision20261021
open CovariantWeakSobolev LocalMetricCoordinates ActualEndFixedFiberCoordinates
open ActualEndFixedTangentCoordinates ActualProductEndCoordinateChart ActualProductEndMeasure
open MetricWeakClosedness RoughNormalCoverMeasurability MetricNormalCoverLp
open ActualEndSuspensionL2 ActualEndSuspensionTensor ActualSupportedEndSuspension
open ActualCompactEndChartTests ActualRoughEndChartCoefficients ActualRoughEndNormalL2
open ActualEndFixedTargetCoordinates ActualProductEndTargetInverse ActualEndTargetTensor
open ActualSupportedEndSource

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem actualEndRawFiberCoordinate_joint_continuous (side : Bool)
    (a : ASDGeometry.Complement S.completion) (out : Fin ASDDomains.coefficientDimension) :
    Continuous (fun z : actualFixedEndChartBase S.bundle S.adjoint side a × HilbertSU2 =>
      actualEndRawFiberCoordinates S side a z.1.val z.2 out) := by
  have hvalue (j : Fin ASDDomains.coefficientDimension) : Continuous
      (fun z : actualFixedEndChartBase S.bundle S.adjoint side a × HilbertSU2 =>
        actualFixedFiberEndValue S.bundle S.adjoint side a z.1.val
          (ASDDomains.coefficientBasis j)) :=
    ((actualFixedFiberEndValue_continuousOn S.bundle S.adjoint side a
      (ASDDomains.coefficientBasis j)).comp_continuous continuous_subtype_val
        (fun q => q.property)).comp continuous_fst
  unfold actualEndRawFiberCoordinates Matrix.mulVec dotProduct
  apply continuous_finsetSum
  intro j _
  exact continuous_const.mul ((hvalue j).inner continuous_snd)

/-- Literal scalar coefficient in the original unnormalized chart basis. -/
def actualEndRawScalarTargetCoefficient (side : Bool)
    (a : ASDGeometry.Complement S.completion) (_index : Fin 0 → Fin 4)
    (out : Fin ASDDomains.coefficientDimension)
    (q : ASDGeometry.Complement S.completion) (w : RealForm) : ℝ :=
  actualEndRawFiberCoordinates S side a q (w 0) out

/-- All six original two-form pairs, in the original unnormalized bases. -/
def actualEndRawTwoTargetCoefficient (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side) (a : ASDGeometry.Complement S.completion)
    (index : Fin 2 → Fin 4) (out : Fin ASDDomains.coefficientDimension)
    (q : ASDGeometry.Complement S.completion) (w : RealForm) : ℝ :=
  ∑ k : Fin 6,
    (actualEndFixedPair S.completion nu z₀ S.metricData.metric side anchor a
        (ASDGeometry.pairFirst k) (index 0) q *
      actualEndFixedPair S.completion nu z₀ S.metricData.metric side anchor a
        (ASDGeometry.pairSecond k) (index 1) q -
     actualEndFixedPair S.completion nu z₀ S.metricData.metric side anchor a
        (ASDGeometry.pairFirst k) (index 1) q *
      actualEndFixedPair S.completion nu z₀ S.metricData.metric side anchor a
        (ASDGeometry.pairSecond k) (index 0) q) *
    actualEndRawFiberCoordinates S side a q
      (actualEndTargetPairValues S.completion nu z₀ side anchor q w k) out

theorem actualEndRawScalarTargetCoefficient_joint_measurable
    (side : Bool) (a : ASDGeometry.Complement S.completion) (index : Fin 0 → Fin 4)
    (out : Fin ASDDomains.coefficientDimension) :
    Measurable (fun z : actualFixedEndChartBase S.bundle S.adjoint side a × RealForm =>
      actualEndRawScalarTargetCoefficient S side a index out z.1.val z.2) := by
  have hv : Measurable (fun z : actualFixedEndChartBase S.bundle S.adjoint side a × RealForm =>
      (z.1,z.2 0)) := measurable_fst.prodMk
    ((PiLp.continuous_apply 2 (fun _ : Fin 4 => HilbertSU2) 0).measurable.comp measurable_snd)
  have hh := (actualEndRawFiberCoordinate_joint_continuous S side a out).measurable.comp hv
  exact hh

theorem actualEndRawTwoTargetCoefficient_joint_measurable (hnu : (nu : ℝ) ≠ 0)
    (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (a : ASDGeometry.Complement S.completion) (index : Fin 2 → Fin 4)
    (out : Fin ASDDomains.coefficientDimension) :
    Measurable (fun z : actualFixedEndChartBase S.bundle S.adjoint side a × RealForm =>
      actualEndRawTwoTargetCoefficient S z₀ side anchor a index out z.1.val z.2) := by
  have hC (i j : Fin 4) : Measurable
      (fun z : actualFixedEndChartBase S.bundle S.adjoint side a × RealForm =>
        actualEndFixedPair S.completion nu z₀ S.metricData.metric side anchor a i j z.1.val) := by
    have hc := actualEndFixedPair_continuousOn S.completion nu z₀ S.bundle S.adjoint
      S.metricData.metric hnu side anchor a i j
    exact ((hc.comp_continuous continuous_subtype_val
      (fun q : actualFixedEndChartBase S.bundle S.adjoint side a => q.property)).comp continuous_fst).measurable
  have hF (k : Fin 6) : Measurable
      (fun z : actualFixedEndChartBase S.bundle S.adjoint side a × RealForm =>
        actualEndRawFiberCoordinates S side a z.1.val
          (actualEndTargetPairValues S.completion nu z₀ side anchor z.1.val z.2 k) out) := by
    have hv : Measurable (fun z : actualFixedEndChartBase S.bundle S.adjoint side a × RealForm =>
        (z.1,actualEndTargetPairValues S.completion nu z₀ side anchor z.1.val z.2 k)) :=
      measurable_fst.prodMk (actualEndTargetPairValues_measurable_on_chart
        S.completion nu z₀ S.bundle S.adjoint hnu side anchor a k)
    have hh := (actualEndRawFiberCoordinate_joint_continuous S side a out).measurable.comp hv
    exact hh
  unfold actualEndRawTwoTargetCoefficient
  apply Finset.measurable_sum
  intro k _
  exact (((hC (ASDGeometry.pairFirst k) (index 0)).mul
      (hC (ASDGeometry.pairSecond k) (index 1))).sub
    ((hC (ASDGeometry.pairFirst k) (index 1)).mul
      (hC (ASDGeometry.pairSecond k) (index 0)))).mul (hF k)

theorem actualEndRawScalarTargetCoefficient_reconstruct
    (side : Bool) (anchor : physicalEndOpen S.completion side)
    (a : ASDGeometry.Complement S.completion) (p : NativeEndProduct K side)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      nativeProductEndPoint S.completion side p ∈
        nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) a)
    (w : NativeEndProduct K side → RealForm) (index : Fin 0 → Fin 4)
    (out : Fin ASDDomains.coefficientDimension) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    actualEndRawScalarTargetCoefficient S side a index out
      (nativeProductEndPoint S.completion side p) (w p) =
      (fixedFiberBasis AdjointModel ASDDomains.coefficientBasis a
        (nativeProductEndPoint S.completion side p) ha).repr
      (actualEndTargetScalarTensor S side anchor w (nativeProductEndPoint S.completion side p)
        (fun j => fixedTangentBasis AdjointModel a
          (nativeProductEndPoint S.completion side p) ha (index j))) out := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  rw [actualEndTargetScalarTensor_atPoint]
  exact congrFun (actualEndRawFiberCoordinates_reconstruct S side a p ha (w p 0)) out

theorem actualEndRawTwoTargetCoefficient_reconstruct (hS : S.GeometryConditions)
    (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (a : ASDGeometry.Complement S.completion) (p : NativeEndProduct K side) (ht : 1 < p.2.val)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      nativeProductEndPoint S.completion side p ∈
        nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) a)
    (w : NativeEndProduct K side → RealForm) (index : Fin 2 → Fin 4)
    (out : Fin ASDDomains.coefficientDimension) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    actualEndRawTwoTargetCoefficient S z₀ side anchor a index out
      (nativeProductEndPoint S.completion side p) (w p) =
      (fixedFiberBasis AdjointModel ASDDomains.coefficientBasis a
        (nativeProductEndPoint S.completion side p) ha).repr
      (actualEndTargetTwoTensor S z₀ side anchor w (nativeProductEndPoint S.completion side p)
        (fun j => fixedTangentBasis AdjointModel a
          (nativeProductEndPoint S.completion side p) ha (index j))) out := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  letI : ∀ x : ASDGeometry.Complement S.completion, NormedAddCommGroup (TangentSpace (𝓡 4) x) :=
    fun _ => inferInstanceAs (NormedAddCommGroup (Model 4))
  letI : ∀ x : ASDGeometry.Complement S.completion, NormedSpace ℝ (TangentSpace (𝓡 4) x) :=
    fun _ => inferInstanceAs (NormedSpace ℝ (Model 4))
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let q := nativeProductEndPoint S.completion side p
  let bt := actualProductEndTangentBasis S.completion nu z₀ side (p.1.val,p.2) hp
    S.metricData hS.metric ht
  let bf := fixedFiberBasis AdjointModel ASDDomains.coefficientBasis a q ha
  let v := fun j : Fin 2 => fixedTangentBasis AdjointModel a q ha (index j)
  have hC (i : Fin 4) (j : Fin 2) :
      actualEndFixedPair S.completion nu z₀ S.metricData.metric side anchor a i (index j) q =
        bt.repr (v j) i := by
    rw [actualProductEndTangentBasis_repr_metric]
    have hframe := actualEndFrameField_atPoint S.completion nu z₀ side anchor p i
    rw [actualEndFixedPair, hframe]
    dsimp only [v]
    rw [fixedTangentBasis_apply]
    rfl
  rw [actualEndTargetTwoTensor_atPoint S hS z₀ side anchor w p ht]
  unfold actualEndRawTwoTargetCoefficient
  change _ = bf.repr
    (actualBasisTwoForm bt (actualProductEndSelfDualPairValues S.completion nu z₀
      side (p.1.val,p.2) hp S.bundle (w p)) v) out
  simp only [actualBasisTwoForm,ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smulRight_apply,realCovectorWedge_apply,map_sum,map_smul,
    Finsupp.finset_sum_apply,Finsupp.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [hC,hC,hC,hC]
  refine congrArg₂ (fun c d : ℝ => c*d) ?_ ?_
  · change (bt.repr (v 0)) (ASDGeometry.pairFirst k) * (bt.repr (v 1)) (ASDGeometry.pairSecond k) -
      (bt.repr (v 1)) (ASDGeometry.pairFirst k) * (bt.repr (v 0)) (ASDGeometry.pairSecond k) =
      (bt.repr (v 0)) (ASDGeometry.pairFirst k) * (bt.repr (v 1)) (ASDGeometry.pairSecond k) -
      (bt.repr (v 0)) (ASDGeometry.pairSecond k) * (bt.repr (v 1)) (ASDGeometry.pairFirst k)
    ring
  · have hf := congrFun (actualEndRawFiberCoordinates_reconstruct S side a p ha
      (actualEndTargetPairValues S.completion nu z₀ side anchor q (w p) k)) out
    rw [actualEndTargetPairValues_atPoint] at hf
    exact hf

private theorem tailTensor_chartCoefficient_locallyL2 (hS : S.GeometryConditions)
    (p : ℕ) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm) (hw : Measurable w)
    (T : CovariantTensor S.bundle p)
    (raw : ASDGeometry.Complement S.completion → (Fin p → Fin 4) →
      Fin ASDDomains.coefficientDimension → ASDGeometry.Complement S.completion → RealForm → ℝ)
    (hraw : ∀ a index out,
      Measurable (fun z : actualFixedEndChartBase S.bundle S.adjoint side a × RealForm =>
        raw a index out z.1.val z.2))
    (hreconstruct :
      letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      ∀ a q (ha : q ∈ nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) a)
        (_ht : q ∈ actualPhysicalTailSet S side) (index : Fin p → Fin 4) out,
        raw a index out q (w (nativeProductEndParameter S.completion side anchor q)) =
          (fixedFiberBasis AdjointModel ASDDomains.coefficientBasis a q ha).repr
            (T q (fun j => fixedTangentBasis AdjointModel a q ha (index j))) out)
    (hT :
      letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      MemLp (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
        (actualEndTailZeroExtension S side T)) 2 S.measure) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ a index out, LocallyL2 (chartDomain AdjointModel (V := Fiber S.bundle) a)
      (tensorCoefficient AdjointModel ASDDomains.coefficientBasis
        (actualEndTailZeroExtension S side T) a index out) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  classical
  intro a index out C hC hsub
  have hm : AEStronglyMeasurable (tensorCoefficient AdjointModel ASDDomains.coefficientBasis
      (actualEndTailZeroExtension S side T) a index out) (volume.restrict C) := by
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
    let f : V → ℝ := fun z => raw a index out (point z).val
      (w (nativeProductEndParameter S.completion side anchor (point z).val))
    have hf : Measurable f := by
      have hwm : Measurable (fun z : V =>
          w (nativeProductEndParameter S.completion side anchor (point z).val)) :=
        hw.comp hparameter.measurable
      have hpair : Measurable (fun z : V =>
          (point z, w (nativeProductEndParameter S.completion side anchor (point z).val))) :=
        hp.measurable.prodMk hwm
      have hh := (hraw a index out).comp hpair
      exact hh
    let F : Model 4 → ℝ := fun z => if hz : z ∈ V then f ⟨z,hz⟩ else 0
    have hF : Measurable F := hf.dite measurable_const hV.measurableSet
    apply hF.aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hzC
    have hz : z ∈ U := hsub hzC
    let q := (extChartAt (𝓡 4) a).symm z
    have hq : q ∈ nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) a :=
      nativeTensorChartBase_inverse_mem AdjointModel a z hz
    have hzq : extChartAt (𝓡 4) a q = z := (extChartAt (𝓡 4) a).right_inv hz.1
    let Ts := actualEndTailZeroExtension S side T
    have hcoeff := fixedTensorCoefficient_eq_actual AdjointModel ASDDomains.coefficientBasis
      Ts a q hq index out
    rw [hzq] at hcoeff
    change F z = tensorCoefficient AdjointModel ASDDomains.coefficientBasis Ts a index out z
    rw [← hcoeff]
    by_cases htail : q ∈ actualPhysicalTailSet S side
    · have hzV : z ∈ V := ⟨hz,htail⟩
      change (if hz : z ∈ V then f ⟨z,hz⟩ else 0) = _
      rw [dif_pos hzV]
      change raw a index out q (w (nativeProductEndParameter S.completion side anchor q)) =
        (fixedFiberBasis AdjointModel ASDDomains.coefficientBasis a q hq).repr
          ((if q ∈ actualPhysicalTailSet S side then T q else 0)
            (fun j => fixedTangentBasis AdjointModel a q hq (index j))) out
      rw [if_pos htail]
      exact hreconstruct a q hq htail index out
    · have hzV : z ∉ V := fun hh => htail hh.2
      change (if hz : z ∈ V then f ⟨z,hz⟩ else 0) = _
      rw [dif_neg hzV]
      change 0 = (fixedFiberBasis AdjointModel ASDDomains.coefficientBasis a q hq).repr
        ((if q ∈ actualPhysicalTailSet S side then T q else 0)
          (fun j => fixedTangentBasis AdjointModel a q hq (index j))) out
      rw [if_neg htail, ContinuousMultilinearMap.zero_apply, map_zero]
      rfl
  obtain ⟨L,hL,hbound⟩ := actualAdjointTensorCoefficient_eLpNorm_compact_bound
    S.completion S.metricData.metric S.measure S.bundle S.adjoint
    hS.volume ASDDomains.coefficientBasis a p C hC hsub
  change eLpNorm _ 2 (volume.restrict C) < ⊤
  exact (hbound (actualEndTailZeroExtension S side T) index out
      hT.aestronglyMeasurable hm).trans_lt
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hL) hT)

/-- Each intrinsic source has ordinary-chart local L2 in its own original
rank, derived from the original physical L2 source and exact reconstruction. -/
theorem actualSignedEndSource_chartCoefficients_locallyL2 (hS : S.GeometryConditions)
    (c : ℝ) (hc : c*c=1) (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (chi chiTime : ℝ → ℝ) (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hchiTime : Continuous chiTime) (hsupp : HasCompactSupport chi) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    (∀ a index out, LocallyL2 (chartDomain AdjointModel (V := Fiber S.bundle) a)
      (tensorCoefficient AdjointModel ASDDomains.coefficientBasis
        (actualSignedEndScalarSource S c side anchor u w chi chiTime) a index out)) ∧
    (∀ a index out, LocallyL2 (chartDomain AdjointModel (V := Fiber S.bundle) a)
      (tensorCoefficient AdjointModel ASDDomains.coefficientBasis
        (actualSignedEndTwoSource S c z₀ side anchor u w chi chiTime) a index out)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let v := actualSignedEndSourceCoordinates c side u w chi chiTime
  have hv : Measurable v :=
    (actualSignedFullSourceInput_measurable_memLp S hS c hc side u w chi chiTime
      hchi hchiTime hsupp).1
  have hL2 := actualSignedEndSource_global_L2 S hS hS.metric.1 c hc z₀ side anchor u w
    chi chiTime hchi hchiTime hsupp
  constructor
  · apply tailTensor_chartCoefficient_locallyL2 S hS 0 side anchor v hv
      (actualEndTargetScalarTensor S side anchor v)
      (actualEndRawScalarTargetCoefficient S side)
      (actualEndRawScalarTargetCoefficient_joint_measurable S side) ?_ hL2.1
    intro a q ha htail index out
    obtain ⟨p,ht,rfl⟩ := htail
    rw [nativeProductEndParameter_point]
    exact actualEndRawScalarTargetCoefficient_reconstruct S side anchor a p ha v index out
  · apply tailTensor_chartCoefficient_locallyL2 S hS 2 side anchor v hv
      (actualEndTargetTwoTensor S z₀ side anchor v)
      (actualEndRawTwoTargetCoefficient S z₀ side anchor)
      (actualEndRawTwoTargetCoefficient_joint_measurable S
        (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hS.metric.1)) z₀ side anchor) ?_ hL2.2
    intro a q ha htail index out
    obtain ⟨p,ht,rfl⟩ := htail
    rw [nativeProductEndParameter_point]
    exact actualEndRawTwoTargetCoefficient_reconstruct S hS z₀ side anchor a p ht ha v index out

local instance modelTensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup

/-- The SAME scalar and two-form normal pullbacks are measurable with
their literal zero-axis values, before any weak derivative is admitted. -/
theorem actualSignedEndSource_normal_aestronglyMeasurable (hS : S.GeometryConditions)
    (s : Completion.Surface d) (c : ℝ) (hc : c*c=1) (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (chi chiTime : ℝ → ℝ) (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hchiTime : Continuous chiTime) (hsupp : HasCompactSupport chi) :
    AEStronglyMeasurable (nativeNormalTensorPullback S s
      (actualSignedEndScalarSource S c side anchor u w chi chiTime)) volume ∧
    AEStronglyMeasurable (nativeNormalTensorPullback S s
      (actualSignedEndTwoSource S c z₀ side anchor u w chi chiTime)) volume := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have h := actualSignedEndSource_chartCoefficients_locallyL2 S hS c hc z₀ side anchor u w
    chi chiTime hchi hchiTime hsupp
  exact ⟨roughNormalTensor_aestronglyMeasurable S hS s _ h.1,
    roughNormalTensor_aestronglyMeasurable S hS s _ h.2⟩

/-- Unconditional local L2 for the original scalar and selfdual maximal
source chi' u + c chi w. The compact set may meet the normal axis. -/
theorem actualSignedEndSource_normal_compact_memLp (hS : S.GeometryConditions)
    (s : Completion.Surface d) (c : ℝ) (hc : c*c=1) (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (chi chiTime : ℝ → ℝ) (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hchiTime : Continuous chiTime) (hsupp : HasCompactSupport chi)
    (P : Set (Model 4)) (hP : IsCompact P)
    (hsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    MemLp (nativeNormalTensorPullback S s
      (actualSignedEndScalarSource S c side anchor u w chi chiTime)) 2 (volume.restrict P) ∧
    MemLp (nativeNormalTensorPullback S s
      (actualSignedEndTwoSource S c z₀ side anchor u w chi chiTime)) 2 (volume.restrict P) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hm := actualSignedEndSource_normal_aestronglyMeasurable S hS s c hc z₀ side anchor
    u w chi chiTime hchi hchiTime hsupp
  have hL2 := actualSignedEndSource_global_L2 S hS hS.metric.1 c hc z₀ side anchor u w
    chi chiTime hchi hchiTime hsupp
  exact ⟨actualNormalCoverTensor_compact_memLp S hS anchor.val s P hP hsub 0 _ _
      hm.1.restrict (nativeNormalTensorPullback_offAxis S s _) hL2.1,
    actualNormalCoverTensor_compact_memLp S hS anchor.val s P hP hsub 2 _ _
      hm.2.restrict (nativeNormalTensorPullback_offAxis S s _) hL2.2⟩

#print axioms actualEndRawScalarTargetCoefficient_joint_measurable
#print axioms actualEndRawTwoTargetCoefficient_joint_measurable
#print axioms actualEndRawScalarTargetCoefficient_reconstruct
#print axioms actualEndRawTwoTargetCoefficient_reconstruct
#print axioms actualSignedEndSource_chartCoefficients_locallyL2
#print axioms actualSignedEndSource_normal_aestronglyMeasurable
#print axioms actualSignedEndSource_normal_compact_memLp
end KnotHolonomy.ContractRevision20261029.ActualSignedEndNormalSourceL2
end
