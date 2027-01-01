import KnotHolonomy.ContractRevision20261030.ActualRegularBackgroundDifference

/-!
SOURCE_ONLY: not elaborated or kernel checked.

Only the zero-background algebra is extracted: the original conjugated
first tensor is its actual reference derivative plus the same native
logarithmic weight tensor. This equality precedes every trace, Hodge,
target completion, weak limit, and estimate.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261030.ActualReferenceFirstTensorSplit
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261021.PhysicalAlgebra
open KnotHolonomy.ContractRevision20261021.BracketGraphTerm

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

theorem actualReferenceFirstTensor_split
    (b : CovariantTensor S.bundle 1)
    (hb : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel b) :
    nativeConjugatedFirstTensor S.bundle S.adjoint S.metricData.metric
      S.reference S.nativeAdjoint (fun _ => 0) b hb S.weight =
      (fun q => nativeCovariantTensor AdjointModel S.metricData.metric
        S.nativeAdjoint.val b hb q + nativeLogTensor S.bundle S.weight b q) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  have hz : nativeMixedCommutatorTensor S.bundle (fun _ => 0) b = 0 := by
    rw [←originalTensorCommutator_one_eq_mixed]
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    change actualBilinearTensorProduct (commutatorContinuous (S.bundle.Fiber q)) 0 (b q) v = 0
    rw [actualBilinearTensorProduct_apply,ContinuousMultilinearMap.zero_apply,
      map_zero,ContinuousLinearMap.zero_apply]
  funext q
  change _ + nativeMixedCommutatorTensor S.bundle (fun _ => 0) b q + _ = _ + _
  rw [congrFun hz q]
  exact congrArg (fun v => v + nativeLogTensor S.bundle S.weight b q) (add_zero _)

#print axioms actualReferenceFirstTensor_split
end KnotHolonomy.ContractRevision20261030.ActualReferenceFirstTensorSplit
end
