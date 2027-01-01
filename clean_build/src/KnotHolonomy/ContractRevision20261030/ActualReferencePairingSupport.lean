import KnotHolonomy.ContractRevision20261030.ActualReferenceUnweightedCorePairing
import KnotHolonomy.ContractRevision20261030.ActualNativeCompactSupport

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Only support preservation needed for the original compact tests. The
actual first covariant jet vanishes off the same closed physical set,
and so do the same E21 scalar/SD and logarithmic-source pairings. This
does not assume a support condition on the rough target.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairingSupport
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeTensorTraceLast
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.TensorReconstruction
open KnotHolonomy.ContractRevision20261030
open ActualOriginalLowerClosure ActualReferenceUnweightedCorePairing

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)

export _root_.KnotHolonomy.ContractRevision20261030.ActualNativeCompactSupport (actualNativeCoefficient_zero_at
  actualNativeScalarSD_zero_at actualNativeCovariantTensor_zero_off_closed)

variable (hS : S.GeometryConditions) {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

theorem actualReferencePairings_zero_off_closed
    (b : CovariantTensor S.bundle 1)
    (hb : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel b)
    (C : Set (ASDGeometry.Complement S.completion)) (hC : IsClosed C)
    (hzero : ∀ q ∉ C, b q = 0) (y : actualAuxiliaryTarget S)
    (q : ASDGeometry.Complement S.completion) (hq : q ∉ C) :
    actualReferenceUnweightedPhysicalPairing S b hb y q = 0 ∧
      actualReferenceLogSourcePhysicalPairing S hS hphi b y q = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hd := actualNativeCovariantTensor_zero_off_closed S b hb C hC hzero q hq
  obtain ⟨htrace,hsd⟩ := actualNativeScalarSD_zero_at S _ q hd
  have hc0 := actualNativeCoefficient_zero_at S _ q htrace
  have hc2 := actualNativeCoefficient_zero_at S _ q hsd
  have hcb := actualNativeCoefficient_zero_at S b q (hzero q hq)
  constructor
  · simp only [actualReferenceUnweightedPhysicalPairing,hc0,hc2,inner_zero_left,zero_add]
  · simp only [actualReferenceLogSourcePhysicalPairing,hcb,inner_zero_left]

#print axioms actualNativeCoefficient_zero_at
#print axioms actualNativeScalarSD_zero_at
#print axioms actualNativeCovariantTensor_zero_off_closed
#print axioms actualReferencePairings_zero_off_closed
end KnotHolonomy.ContractRevision20261030.ActualReferencePairingSupport
end
