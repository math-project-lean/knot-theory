import Pro002V004.EndTimeSplit20261204V001.U09AllRankActualTimeLocalNorms
import KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

/- Uncompiled EndTime split candidate; canonical source SHA cc0ddebea1a8eb09c2c57bbd113f91508bdb5865497fb62d546e33cb498ba9d4.
   Literal body lines 2035--2198; declarations and proofs below are unchanged. -/
noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open scoped Topology ContDiff Manifold ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

noncomputable section

open Set Filter Function MeasureTheory Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open OriginalASDMeasuredPRO002AllRankActualTimeLocalNorms
open scoped Topology ContDiff Manifold ENNReal

open private pointTensorOfReadout readout_pointTensor pointTensor_readout
  originalTensorReadout_bijective from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankNativePointTimeRead

universe u

/-- Invert the original CFC tensor read at each point. This is linear in
the complete native code and uses the fixed parent's actual tensor inverse. -/
def sameOriginalPointTensorFieldLinear
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ p : ℕ,
      EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension p) →ₗ[ℝ]
        ASDAdjoint.CovariantTensor S.bundle p := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro p
  refine
    { toFun := fun z q => pointTensorOfReadout S.bundle S.adjoint S.metricData.metric q p z
      map_add' := ?_
      map_smul' := ?_ }
  · intro x y
    funext q
    apply (originalTensorReadout_bijective S.bundle S.adjoint S.metricData.metric q p).injective
    simp only [Pi.add_apply,map_add,readout_pointTensor]
  · intro c x
    funext q
    apply (originalTensorReadout_bijective S.bundle S.adjoint S.metricData.metric q p).injective
    simp only [Pi.smul_apply,map_smul,readout_pointTensor,RingHom.id_apply]

/-- The complete native point code pulled back by the actual end time map.
All tangent slots and the original unitary color are transported. -/
def sameActualNativePointTimeRead
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    ∀ (side : Bool) (f : P → P) (p : ℕ) (q : P),
      EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension p) →L[ℝ]
        EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension p) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P side f p q
  let read : ASDAdjoint.CovariantTensor S.bundle p →ₗ[ℝ]
      EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension p) :=
    { toFun := fun T => CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis (T q)
      map_add' := by intro T U; exact map_add _ _ _
      map_smul' := by intro c T; simpa only [Pi.smul_apply,RingHom.id_apply] using (map_smul (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis) c (T q)) }
  exact LinearMap.toContinuousLinearMap
    (read.comp ((sameActualEndTensorPullbackLinear S side f p).comp
      (sameOriginalPointTensorFieldLinear S p)))

/-- The point time map reads exactly the original tensor pullback. -/
theorem same_actual_native_point_time_read_has_its_literal_tensor_value
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    ∀ (side : Bool) (f : P → P) (p : ℕ) (T : ASDAdjoint.CovariantTensor S.bundle p) (q : P),
      sameActualNativePointTimeRead S side f p q
        (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
          S.metricData.metric (f q) ASDDomains.coefficientBasis (T (f q))) =
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric q ASDDomains.coefficientBasis
        (originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p) T q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P side f p T q
  change CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
    S.metricData.metric q ASDDomains.coefficientBasis
      (originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p)
        (fun x => pointTensorOfReadout S.bundle S.adjoint S.metricData.metric x p
          (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric (f q) ASDDomains.coefficientBasis (T (f q)))) q) = _
  apply congrArg (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
    S.metricData.metric q ASDDomains.coefficientBasis)
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [original_actual_adjoint_tensor_pullback_full_value,pointTensor_readout]

/-- At every point of the literal end region the same complete native time
read has norm exactly one on every vector, independently of the shift. -/
theorem same_actual_native_point_time_read_preserves_the_full_original_norm
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    ∀ (side : Bool) (region : Set P),
      (∀ q, q ∈ region ↔ ∃ (z : KnotHolonomy.Dots.Development.ImmersedCobordism.UnitS3 ×
          ↥Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (K := K) (d := disk) side z ∉
          Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint S.completion side z hz = q) →
      ∀ (f : P → P), MapsTo f region region →
      (∀ q ∈ region, ∀ v w : TangentSpace (𝓡 4) q,
        S.metricData.metric.tensor q v w = S.metricData.metric.tensor (f q)
          (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q w)) →
      ∀ (p : ℕ) (q : P), q ∈ region →
      ∀ z : EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension p),
        ‖sameActualNativePointTimeRead S side f p q z‖ = ‖z‖ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P side region hRegion f hMap hMetric p q hq z
  change ‖CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
    S.metricData.metric q ASDDomains.coefficientBasis
      (originalActualAdjointTensorPullback S.bundle S.adjoint side f (p := p)
        (fun x => pointTensorOfReadout S.bundle S.adjoint S.metricData.metric x p z) q)‖ = ‖z‖
  rw [same_actual_end_tensor_pullback_preserves_the_original_full_CFC_norm
    S side region hRegion f hMap hMetric p _ q hq]
  rw [readout_pointTensor]

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002AllRankNativePointTimeRead
end -- original noncomputable section

end -- close preserved original ambient noncomputable scope
