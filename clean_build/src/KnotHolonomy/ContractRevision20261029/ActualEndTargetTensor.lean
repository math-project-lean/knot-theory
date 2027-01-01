import KnotHolonomy.ContractRevision20261029.ActualEndTargetL2
import KnotHolonomy.ContractRevision20261021.TensorReconstruction

/-! The actual scalar/selfdual end inverse is one pair of original tensors.
Their NEW coefficients are exactly the already measurable physical L2 maps.
On the true product tail they agree pointwise with the unique original
inverse and read back the entire original source. Every L2 claim here is
restricted to that original tail; no completed Sobolev/core admission or
weak operator conjugacy is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualEndTargetTensor
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace SU2OneForm
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open NativeEndTranslation NativeEndParameterGeometry NativeProductEndSmoothOneForm
open NativeProductEndAdjointFrame NativeProductEndTangentBasis NativeProductEndInverse NativeCovariantCalculus
open NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261021
open TensorReconstruction LocalMetricCoordinates ActualProductEndMeasure ActualProductEndCoordinateChart
open ActualProductEndTargetNormalization
open ActualProductEndTargetInverse ActualEndBorelTargetCoordinates ActualEndTargetL2

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def actualEndTargetScalarTensor (side : Bool) (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm) : CovariantTensor S.bundle 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact fun q => tensorFromMetricCoefficients AdjointModel S.metricData.metric ASDDomains.coefficientBasis
    q 0 (actualEndScalarTargetCoefficients S side anchor w q)

def actualEndTargetTwoTensor (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm) : CovariantTensor S.bundle 2 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact fun q => tensorFromMetricCoefficients AdjointModel S.metricData.metric ASDDomains.coefficientBasis
    q 2 (actualEndTwoFormTargetCoefficients S z₀ side anchor w q)

theorem actualEndTargetScalarTensor_coefficients (side : Bool)
    (anchor : physicalEndOpen S.completion side) (w : NativeEndProduct K side → RealForm) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
      (actualEndTargetScalarTensor S side anchor w) = actualEndScalarTargetCoefficients S side anchor w := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  funext q
  apply PiLp.ext
  rintro ⟨index,out⟩
  change (1 : ℝ) * _ = _
  rw [one_mul]
  exact tensorFromMetricCoefficients_coefficients AdjointModel S.metricData.metric ASDDomains.coefficientBasis
    q 0 (actualEndScalarTargetCoefficients S side anchor w q) index out

theorem actualEndTargetTwoTensor_coefficients (z₀ : Circle) (side : Bool)
    (anchor : physicalEndOpen S.completion side) (w : NativeEndProduct K side → RealForm) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
      (actualEndTargetTwoTensor S z₀ side anchor w) = actualEndTwoFormTargetCoefficients S z₀ side anchor w := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  funext q
  apply PiLp.ext
  rintro ⟨index,out⟩
  change (1 : ℝ) * _ = _
  rw [one_mul]
  exact tensorFromMetricCoefficients_coefficients AdjointModel S.metricData.metric ASDDomains.coefficientBasis
    q 2 (actualEndTwoFormTargetCoefficients S z₀ side anchor w q) index out

theorem actualEndTargetScalarTensor_atPoint (side : Bool)
    (anchor : physicalEndOpen S.completion side) (w : NativeEndProduct K side → RealForm)
    (p : NativeEndProduct K side) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
    let q := nativeProductEndPoint S.completion side p
    actualEndTargetScalarTensor S side anchor w q =
      ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace (𝓡 4) q)
        ((nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp).symm (w p 0)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  dsimp only
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let q := nativeProductEndPoint S.completion side p
  classical
  let v := (nativeProductEndHilbertFrame S.bundle side (p.1.val,p.2) hp).symm (w p 0)
  let C := ContinuousMultilinearMap.constOfIsEmpty ℝ
    (fun _ : Fin 0 => TangentSpace (𝓡 4) q) v
  let T : CovariantTensor S.bundle 0 := fun r => if hr : r = q then hr.symm ▸ C else 0
  have hT : T q = C := by simp only [T,dif_pos rfl]
  have he : KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
      (actualEndTargetScalarTensor S side anchor w) q =
      KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) T q := by
    rw [actualEndTargetScalarTensor_coefficients]
    simp only [actualEndScalarTargetCoefficients,q]
    rw [nativeProductEndParameter_point S.completion side anchor p,
      actualEndBorelScalarTargetCoordinates_reconstruct]
    simp only [KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor,
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedTensorCoefficients,
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricTensorCoefficient,one_smul]
    have hc : (WithLp.toLp 2 (fun j : (Fin 0 → Fin 4) × Fin ASDDomains.coefficientDimension =>
        KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricFiberCoefficient (n := 4) (V := Fiber S.bundle)
          AdjointModel ASDDomains.coefficientBasis q v j.2)) =
        normalizedTensorCoefficient S.metricData.metric q
          (KnotHolonomy.ContractRevision20261021.CovariantSobolev.tangentBasis (V := Fiber S.bundle) AdjointModel q)
          (KnotHolonomy.ContractRevision20261021.CovariantSobolev.fiberBasis (n := 4) (V := Fiber S.bundle)
            AdjointModel ASDDomains.coefficientBasis q) C := by
      apply PiLp.ext
      intro j
      rfl
    exact hc.trans (congrArg
      (normalizedTensorCoefficient S.metricData.metric q
        (KnotHolonomy.ContractRevision20261021.CovariantSobolev.tangentBasis (V := Fiber S.bundle) AdjointModel q)
        (KnotHolonomy.ContractRevision20261021.CovariantSobolev.fiberBasis (n := 4) (V := Fiber S.bundle)
          AdjointModel ASDDomains.coefficientBasis q)) hT.symm)
  exact (weightedTensor_pointwise_injective AdjointModel S.metricData.metric ASDDomains.coefficientBasis
    (fun _ => 1) q one_ne_zero (actualEndTargetScalarTensor S side anchor w) T he).trans hT

theorem actualEndTargetTwoTensor_atPoint (hS : S.GeometryConditions)
    (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm) (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
    let q := nativeProductEndPoint S.completion side p
    actualEndTargetTwoTensor S z₀ side anchor w q =
      (actualProductEndSelfDualFromElectric S.completion nu z₀ side (p.1.val,p.2) hp
        S.bundle S.metricData hS.metric ht (w p)).toContinuousMultilinearMap := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  dsimp only
  classical
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let q := nativeProductEndPoint S.completion side p
  let F := actualProductEndSelfDualFromElectric S.completion nu z₀ side (p.1.val,p.2) hp
    S.bundle S.metricData hS.metric ht (w p)
  let T : CovariantTensor S.bundle 2 := fun r =>
    if hr : r = q then hr.symm ▸ F.toContinuousMultilinearMap else 0
  have hT : T q = F.toContinuousMultilinearMap := by simp only [T,dif_pos rfl]
  have he : KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
      (actualEndTargetTwoTensor S z₀ side anchor w) q =
      KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
        AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) T q := by
    rw [actualEndTargetTwoTensor_coefficients]
    simp only [actualEndTwoFormTargetCoefficients,q]
    rw [nativeProductEndParameter_point S.completion side anchor p]
    rw [actualEndBorelTwoFormTargetCoordinates_reconstruct S.completion nu z₀ S.bundle S.adjoint
      ASDDomains.coefficientBasis S.metricData hS.metric side anchor p ht (w p)]
    simp only [KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor,
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedTensorCoefficients,
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricTensorCoefficient,one_smul]
    exact congrArg
      (normalizedTensorCoefficient S.metricData.metric q
        (KnotHolonomy.ContractRevision20261021.CovariantSobolev.tangentBasis (V := Fiber S.bundle) AdjointModel q)
        (KnotHolonomy.ContractRevision20261021.CovariantSobolev.fiberBasis (n := 4) (V := Fiber S.bundle)
          AdjointModel ASDDomains.coefficientBasis q)) hT.symm
  exact (weightedTensor_pointwise_injective AdjointModel S.metricData.metric ASDDomains.coefficientBasis
    (fun _ => 1) q one_ne_zero (actualEndTargetTwoTensor S z₀ side anchor w) T he).trans hT

/-- One actual alternating form, constructed from that SAME reconstructed tensor. -/
def actualEndTargetTwoForm (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm) : ASDClosedGraph.TwoForm S.bundle :=
  fun q => (1 / 2 : ℝ) • antisymmetricDerivative (S.bundle.Fiber q)
    (actualEndTargetTwoTensor S z₀ side anchor w q)

theorem actualEndTargetTwoForm_atPoint (hS : S.GeometryConditions)
    (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm) (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
    actualEndTargetTwoForm S z₀ side anchor w (nativeProductEndPoint S.completion side p) =
      actualProductEndSelfDualFromElectric S.completion nu z₀ side (p.1.val,p.2) hp
        S.bundle S.metricData hS.metric ht (w p) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  dsimp only
  unfold actualEndTargetTwoForm
  rw [actualEndTargetTwoTensor_atPoint S hS z₀ side anchor w p ht]
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [hv,ContinuousAlternatingMap.smul_apply,antisymmetricDerivative_apply]
  let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
  let F := actualProductEndSelfDualFromElectric S.completion nu z₀ side (p.1.val,p.2) hp
    S.bundle S.metricData hS.metric ht (w p)
  change (1 / 2 : ℝ) • (F ![v 0,v 1] - F ![v 1,v 0]) = F ![v 0,v 1]
  rw [actualTwoForm_swap F (v 0) (v 1),sub_neg_eq_add,← two_smul ℝ,smul_smul]
  norm_num

theorem actualEndTargetTwoForm_selfDual_atPoint (hS : S.GeometryConditions)
    (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm) (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    ASDGeometry.hodgeAt S.completion S.metricData.metric (nativeProductEndPoint S.completion side p)
      (actualEndTargetTwoForm S z₀ side anchor w (nativeProductEndPoint S.completion side p)) =
      actualEndTargetTwoForm S z₀ side anchor w (nativeProductEndPoint S.completion side p) := by
  rw [actualEndTargetTwoForm_atPoint S hS z₀ side anchor w p ht]
  exact actualProductEndSelfDualFromElectric_selfDual S.completion nu z₀ side (p.1.val,p.2)
    ((nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property)
    S.bundle S.metricData hS.metric ht (w p)


/-- Both reconstructed original tensors have precisely the physical L2
admission already proved for their same canonical coefficient maps. -/
theorem actualEndTargetTensors_memLp (hS : S.GeometryConditions) (hnu : 0 < nu)
    (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm)
    (hw : MemLp w 2 (nativeProductEndTailMeasure K (nu : ℝ) side)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    MemLp (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
      (actualEndTargetScalarTensor S side anchor w)) 2
      (S.measure.restrict (nativeProductEndPoint S.completion side '' nativeProductEndTail K side)) ∧
    MemLp (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      AdjointModel S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
      (actualEndTargetTwoTensor S z₀ side anchor w)) 2
      (S.measure.restrict (nativeProductEndPoint S.completion side '' nativeProductEndTail K side)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  rw [actualEndTargetScalarTensor_coefficients,actualEndTargetTwoTensor_coefficients]
  exact actualEndTargetCoefficients_memLp S hS hnu z₀ side anchor w hw

/-- The original target reads the SAME arbitrary whole source back exactly. -/
theorem actualEndTargetTensors_readback (hS : S.GeometryConditions)
    (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm) (p : NativeEndProduct K side) (ht : 1 < p.2.val) :
    let hp := (nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property
    let q := nativeProductEndPoint S.completion side p
    actualProductEndTargetCoordinates S.completion nu z₀ side (p.1.val,p.2) hp S.bundle
      ((actualEndTargetScalarTensor S side anchor w q) Fin.elim0)
      (actualEndTargetTwoForm S z₀ side anchor w q) = w p := by
  dsimp only
  rw [actualEndTargetScalarTensor_atPoint S side anchor w p,
    actualEndTargetTwoForm_atPoint S hS z₀ side anchor w p ht]
  exact actualProductEndTargetCoordinates_inverse S.completion nu z₀ side (p.1.val,p.2)
    ((nativeOpenEnd_offAxis_iff S.completion side (p.1.val,p.2)).mpr p.1.property)
    S.bundle S.metricData hS.metric ht (w p)

/-- The actual alternating target and reconstructed two-tensor are literally
one witness almost everywhere on the same physical tail. -/
theorem actualEndTargetTwoForm_tensor_ae (hS : S.GeometryConditions)
    (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (w : NativeEndProduct K side → RealForm) :
    ∀ᵐ q ∂S.measure.restrict
      (nativeProductEndPoint S.completion side '' nativeProductEndTail K side),
      (actualEndTargetTwoForm S z₀ side anchor w q).toContinuousMultilinearMap =
        actualEndTargetTwoTensor S z₀ side anchor w q := by
  have hset : MeasurableSet
      (nativeProductEndPoint S.completion side '' nativeProductEndTail K side) :=
    (nativeProductEndPoint_isOpenEmbedding S.completion side).measurableEmbedding.measurableSet_image.mpr
      (nativeProductEndTail_measurable K side)
  filter_upwards [ae_restrict_mem hset] with q hq
  obtain ⟨p,hp,rfl⟩ := hq
  rw [actualEndTargetTwoForm_atPoint S hS z₀ side anchor w p hp,
    actualEndTargetTwoTensor_atPoint S hS z₀ side anchor w p hp]

#print axioms actualEndTargetTensors_memLp
#print axioms actualEndTargetTensors_readback
#print axioms actualEndTargetTwoForm_tensor_ae
#print axioms actualEndTargetScalarTensor_coefficients
#print axioms actualEndTargetTwoTensor_coefficients
#print axioms actualEndTargetScalarTensor_atPoint
#print axioms actualEndTargetTwoTensor_atPoint
#print axioms actualEndTargetTwoForm_atPoint
#print axioms actualEndTargetTwoForm_selfDual_atPoint
end KnotHolonomy.ContractRevision20261029.ActualEndTargetTensor
end
