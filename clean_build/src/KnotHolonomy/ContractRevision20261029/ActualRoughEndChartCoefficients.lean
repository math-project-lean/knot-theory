import KnotHolonomy.ContractRevision20261029.ActualCompactEndChartTests
import KnotHolonomy.ContractRevision20261021.MetricWeakClosedness

/-! Fixed-chart scalar coefficients of the SAME rough physical end field.
The inverse finite Gram formula uses the retained actual end isometry and
the actual bundle trivialization. No derivative of the unknown enters.
The unnormalized coefficients here are the literal coefficients in the
original weak derivative tests, not a separately chosen measurable field.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualRoughEndChartCoefficients
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeFixedChartTensorAssembly NativeProductEndSmoothOneForm
open NativeProductEndTangentBasis NativeProductEndAdjointFrame NativeProductEndInverse
open NativeEndParameterGeometry NativeEndHilbertAlongMap NativeEndTranslation PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021
open LocalMetricCoordinates ActualEndFixedFiberCoordinates ActualEndFixedTangentCoordinates
open ActualProductEndOneFormReadout ActualProductEndCoordinateChart ActualProductEndMeasure
open ActualEndSuspensionL2 ActualEndSuspensionTensor ActualSupportedEndSuspension
open ActualCompactEndChartTests

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- The original fixed fiber coordinates, before metric normalization. -/
def actualEndRawFiberCoordinates (side : Bool)
    (a q : ASDGeometry.Complement S.completion) (w : HilbertSU2) :
    Fin ASDDomains.coefficientDimension → ℝ :=
  (basisFiberGram ASDDomains.coefficientBasis)⁻¹ *ᵥ (fun j =>
    inner ℝ (actualFixedFiberEndValue S.bundle S.adjoint side a q
      (ASDDomains.coefficientBasis j)) w)

theorem actualEndRawFiberCoordinates_reconstruct (side : Bool)
    (a : ASDGeometry.Complement S.completion) (p : NativeEndProduct K side)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      nativeProductEndPoint S.completion side p ∈
        nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) a)
    (w : HilbertSU2) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
    actualEndRawFiberCoordinates S side a (nativeProductEndPoint S.completion side p) w =
      (fun out => (fixedFiberBasis AdjointModel ASDDomains.coefficientBasis a
        (nativeProductEndPoint S.completion side p) ha).repr
          ((nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp).symm w) out) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let q := ASDGeometry.endPoint S.completion side (p.1.val,p.2) hp
  let bf := fixedFiberBasis AdjointModel ASDDomains.coefficientBasis a q ha
  let H := nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
  have hGram : basisFiberGram bf = basisFiberGram ASDDomains.coefficientBasis :=
    fixedAdjointFiberGram_constant S.bundle S.adjoint ASDDomains.coefficientBasis a q ha
  have hvalue (i : Fin ASDDomains.coefficientDimension) :
      H (bf i) = actualFixedFiberEndValue S.bundle S.adjoint side a q
        (ASDDomains.coefficientBasis i) := by
    rw [actualFixedFiberEndValue,
      nativeEndHilbertCoefficient_product S.bundle side (p.1.val,p.2) hp]
    congr 1
    change ((trivializationAt AdjointModel (Fiber S.bundle) a).continuousLinearEquivAt
      ℝ q ha.2).symm (ASDDomains.coefficientBasis i) =
        (trivializationAt AdjointModel (Fiber S.bundle) a).symmL ℝ q
          (ASDDomains.coefficientBasis i)
    rw [Trivialization.symm_continuousLinearEquivAt_eq]
  have hinner (i : Fin ASDDomains.coefficientDimension) :
      inner ℝ (bf i) (H.symm w) =
        inner ℝ (actualFixedFiberEndValue S.bundle S.adjoint side a q
          (ASDDomains.coefficientBasis i)) w := by
    rw [← H.inner_map_eq_flip, hvalue]
  have hcoord := basis_repr_eq_inverseGram_inner bf (H.symm w)
  rw [hGram] at hcoord
  simp_rw [hinner] at hcoord
  exact hcoord.symm

/-- Literal fixed one-form scalar coefficient, with the same end value. -/
def actualEndRawOneFormCoefficient (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side) (a : ASDGeometry.Complement S.completion)
    (index : Fin 1 → Fin 4) (out : Fin ASDDomains.coefficientDimension)
    (q : ASDGeometry.Complement S.completion) (w : RealForm) : ℝ :=
  ∑ i : Fin 4, actualEndFixedPair S.completion nu z₀ S.metricData.metric
    side anchor a i (index 0) q * actualEndRawFiberCoordinates S side a q (w i) out

theorem actualEndRawOneFormCoefficient_joint_continuous (hnu : (nu : ℝ) ≠ 0)
    (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (a : ASDGeometry.Complement S.completion) (index : Fin 1 → Fin 4)
    (out : Fin ASDDomains.coefficientDimension) :
    Continuous (fun z : (actualFixedEndChartBase S.bundle S.adjoint side a) × RealForm =>
      actualEndRawOneFormCoefficient S z₀ side anchor a index out z.1.val z.2) := by
  have hC (i : Fin 4) : Continuous
      (fun z : (actualFixedEndChartBase S.bundle S.adjoint side a) × RealForm =>
        actualEndFixedPair S.completion nu z₀ S.metricData.metric side anchor a i
          (index 0) z.1.val) := by
    have hc := actualEndFixedPair_continuousOn S.completion nu z₀ S.bundle S.adjoint
      S.metricData.metric hnu side anchor a i (index 0)
    exact (hc.comp_continuous continuous_subtype_val
      (fun q : actualFixedEndChartBase S.bundle S.adjoint side a => q.property)).comp continuous_fst
  have hF (i : Fin 4) : Continuous
      (fun z : (actualFixedEndChartBase S.bundle S.adjoint side a) × RealForm =>
        actualEndRawFiberCoordinates S side a z.1.val (z.2 i) out) := by
    have hvalue (j : Fin ASDDomains.coefficientDimension) : Continuous
        (fun z : (actualFixedEndChartBase S.bundle S.adjoint side a) × RealForm =>
          actualFixedFiberEndValue S.bundle S.adjoint side a z.1.val
            (ASDDomains.coefficientBasis j)) :=
      ((actualFixedFiberEndValue_continuousOn S.bundle S.adjoint side a
        (ASDDomains.coefficientBasis j)).comp_continuous continuous_subtype_val
          (fun q => q.property)).comp continuous_fst
    have hi : Continuous (fun z : (actualFixedEndChartBase S.bundle S.adjoint side a) ×
        RealForm => z.2 i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 4 => HilbertSU2) i).comp continuous_snd
    unfold actualEndRawFiberCoordinates Matrix.mulVec dotProduct
    apply continuous_finsetSum
    intro j _
    exact continuous_const.mul ((hvalue j).inner hi)
  unfold actualEndRawOneFormCoefficient
  apply continuous_finsetSum
  intro i _
  exact (hC i).mul (hF i)

theorem actualEndRawOneFormCoefficient_reconstruct (hS : S.GeometryConditions)
    (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (a : ASDGeometry.Complement S.completion) (p : NativeEndProduct K side)
    (ht : 1 < p.2.val)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      nativeProductEndPoint S.completion side p ∈
        nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) a)
    (w : NativeEndProduct K side → RealForm) (index : Fin 1 → Fin 4)
    (out : Fin ASDDomains.coefficientDimension) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    actualEndRawOneFormCoefficient S z₀ side anchor a index out
      (nativeProductEndPoint S.completion side p) (w p) =
      (fixedFiberBasis AdjointModel ASDDomains.coefficientBasis a
        (nativeProductEndPoint S.completion side p) ha).repr
      (actualEndReconstructedTensor S z₀ side anchor w (nativeProductEndPoint S.completion side p)
        (fun j => fixedTangentBasis AdjointModel a
          (nativeProductEndPoint S.completion side p) ha (index j))) out := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let q := nativeProductEndPoint S.completion side p
  let bt := actualProductEndTangentBasis S.completion nu z₀ side (p.1.val,p.2) hp
    S.metricData hS.metric ht
  let bf := fixedFiberBasis AdjointModel ASDDomains.coefficientBasis a q ha
  let H := nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp
  let L := actualOneFormReconstruct S.completion nu z₀ side (p.1.val,p.2) hp
    S.bundle S.metricData hS.metric ht (w p)
  have hrepr (v : TangentSpace (𝓡 4) q) (i : Fin 4) :
      bt.repr v i = S.metricData.metric.tensor q (bt i) v := by
    have he := congrArg (fun x : TangentSpace (𝓡 4) q => S.metricData.metric.tensor q (bt i) x)
      (bt.sum_repr v)
    have hpair (j : Fin 4) : S.metricData.metric.tensor q (bt i) (bt j) =
        if i = j then 1 else 0 := by
      simp only [bt, actualProductEndTangentBasis_apply]
      exact actualProductEndFrame_metric S.completion nu z₀ side (p.1.val,p.2) hp
        S.metricData hS.metric ht i j
    calc
      bt.repr v i = ∑ j : Fin 4, bt.repr v j * S.metricData.metric.tensor q (bt i) (bt j) := by
        simp only [hpair,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      _ = S.metricData.metric.tensor q (bt i) v := by
        simpa only [map_sum,map_smul,smul_eq_mul] using he
  have hL (v : TangentSpace (𝓡 4) q) :
      L v = ∑ i : Fin 4, S.metricData.metric.tensor q (bt i) v • H.symm (w p i) := by
    calc
      L v = L (∑ i : Fin 4, bt.repr v i • bt i) := congrArg L (bt.sum_repr v).symm
      _ = ∑ i : Fin 4, S.metricData.metric.tensor q (bt i) v • H.symm (w p i) := by
        simp only [map_sum,map_smul,hrepr,bt,actualProductEndTangentBasis_apply]
        simp only [L,H,actualOneFormReconstruct_atFrame]
  rw [actualEndReconstructedTensor_atPoint S hS z₀ side anchor w p ht,
    ContinuousMultilinearMap.ofSubsingleton_apply_apply]
  change (∑ i : Fin 4, _ * _) = bf.repr (L _) out
  rw [hL]
  simp only [map_sum,map_smul,Finsupp.finset_sum_apply,Finsupp.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  refine congrArg₂ (fun c d : ℝ => c * d) ?_ ?_
  · have hframe : actualEndFrameField S.completion nu z₀ side anchor i q = bt i :=
      (actualEndFrameField_atPoint S.completion nu z₀ side anchor p i).trans
        (actualProductEndTangentBasis_apply S.completion nu z₀ side (p.1.val,p.2) hp
          S.metricData hS.metric ht i).symm
    rw [actualEndFixedPair, hframe, fixedTangentBasis_apply]
    rfl
  · exact congrFun (actualEndRawFiberCoordinates_reconstruct S side a p ha (w p i)) out

#print axioms actualEndRawFiberCoordinates_reconstruct
#print axioms actualEndRawOneFormCoefficient_joint_continuous
#print axioms actualEndRawOneFormCoefficient_reconstruct
end KnotHolonomy.ContractRevision20261029.ActualRoughEndChartCoefficients
end
