import KnotHolonomy.ContractRevision20261021.ASDDomains
import KnotHolonomy.ContractRevision20261021.ActualWeightLogTensorRegularity

/-! SOURCE ONLY. At a fixed actual base point, evaluate the actual
logarithmic covector in the ADJOINT-selected tangent frame used by the
input and output coefficients. The scalar selector need not select the
same frame. No scalar-frame coefficient array is silently identified with
this one. Continuity is only in the finite input coefficient variable;
no continuity of the Borel selector in the base point is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualWeightLogTensorCoefficient
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open CovariantSobolev CovariantWeakSobolev TensorReconstruction ActualWeightLogTensorRegularity

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta phi)

/-- The scalar is the actual phi-inverse times actual differential of phi,
evaluated on the SAME selected tangent frame as the adjoint tensor. -/
def actualWeightLogTensorCoefficient (q : ASDGeometry.Complement S.completion)
    (b : EuclideanSpace ℝ ((Fin 1 → Fin 4) ×
      Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension)) :
    EuclideanSpace ℝ ((Fin 2 → Fin 4) ×
      Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  exact WithLp.toLp 2 fun index =>
    ((phi q)⁻¹ * mvfderiv (𝓡 4) phi q
      (KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricFrame ASDAdjoint.AdjointModel S.metricData.metric
        (V := ASDAdjoint.Fiber S.bundle) q (index.1 0))) *
    b ((fun _ : Fin 1 => index.1 1),index.2)

theorem actualWeightLogTensorCoefficient_continuous
    (q : ASDGeometry.Complement S.completion) :
    Continuous (actualWeightLogTensorCoefficient S (phi := phi) q) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  unfold actualWeightLogTensorCoefficient
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro index
  exact continuous_const.mul (by fun_prop)

/-- Pointwise equality for every actual tensor, including nonsmooth
representatives of the completion; there is no derivative of that tensor. -/
theorem actualWeightLogTensorProduct_coefficient_formula
    (b : ASDAdjoint.CovariantTensor S.bundle 1)
    (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (fun _ => 1) (actualWeightLogTensorProduct S hphi b) q =
    actualWeightLogTensorCoefficient S (phi := phi) q
      (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) b q) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  apply PiLp.ext
  rintro ⟨index,out⟩
  change 1 * KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis q
    (actualWeightLogTensorProduct S hphi b q
      (fun j => KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricFrame ASDAdjoint.AdjointModel S.metricData.metric
        (V := ASDAdjoint.Fiber S.bundle) q (index j))) out = _
  rw [one_mul,actualWeightLogTensorProduct_apply,KnotHolonomy.ContractRevision20261021.TensorReconstruction.metricFiberCoefficient_smul]
  change _ = ((phi q)⁻¹ * mvfderiv (𝓡 4) phi q
      (KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricFrame ASDAdjoint.AdjointModel S.metricData.metric
        (V := ASDAdjoint.Fiber S.bundle) q (index 0))) *
    (1 * KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis q
      (b q (fun _ : Fin 1 => KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricFrame ASDAdjoint.AdjointModel S.metricData.metric
        (V := ASDAdjoint.Fiber S.bundle) q (index 1))) out)
  rw [one_mul]

#print axioms actualWeightLogTensorCoefficient_continuous
#print axioms actualWeightLogTensorProduct_coefficient_formula
end KnotHolonomy.ContractRevision20261021.ActualWeightLogTensorCoefficient
