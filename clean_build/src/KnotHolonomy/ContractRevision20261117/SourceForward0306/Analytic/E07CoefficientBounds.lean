import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E07CoefficientSmoothing
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open Filter
open KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeInvariantSmoothing
open NativeEuclideanL2
universe v

def orderedCoefficientReconstructionLinear (d q : ℕ) (W : Type v)
    [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ((Fin q → Fin d) → W) →ₗ[ℝ] NativeOrdered d q W where
  toFun := actualModelTensorFromCoefficients
  map_add' c e := by
    apply actualModelTensor_ext_basis
    intro k
    simp only [actualModelTensorFromCoefficients_basis, ContinuousMultilinearMap.add_apply]
    rfl
  map_smul' a c := by
    apply actualModelTensor_ext_basis
    intro k
    simp only [actualModelTensorFromCoefficients_basis, ContinuousMultilinearMap.smul_apply]
    rfl

/-- A bounded reconstruction of actual finite coefficients in the SAME
alternating tensor. The norm here is only the finite coordinate Banach norm,
not the physical target Hilbert norm. -/
def alternatingCoefficientDecoder (d q : ℕ) (W : Type v)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    ((Fin q → Fin d) → W) →L[ℝ] NativeAlternating d q W :=
  (orderedAlternatingRetraction d q W).comp
    (LinearMap.toContinuousLinearMap (orderedCoefficientReconstructionLinear d q W))

theorem alternatingCoefficientDecoder_bound (d q : ℕ) (W : Type v)
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (c e : (Fin q → Fin d) → W) :
    ‖alternatingCoefficientDecoder d q W c - alternatingCoefficientDecoder d q W e‖ ≤
      ‖alternatingCoefficientDecoder d q W‖ * ‖c-e‖ := by
  rw [← map_sub]
  exact (alternatingCoefficientDecoder d q W).le_opNorm (c-e)

/-- All finitely many coefficient weak-jet slots converge together before
native transport. No global norm identification is inferred. -/
theorem coefficientWeakJetError_tendsto (d q m : ℕ) (margin : ℝ) (hm : 0 < margin)
    (J : (Fin q → Fin d) → WeakJetData d 3 m) :
    Tendsto (fun n => ∑ k : Fin q → Fin d, finiteJetError d 3 m margin hm (J k) n)
      atTop (𝓝 0) := by
  simpa only [Finset.sum_const_zero] using
    tendsto_finset_sum Finset.univ (fun k _ => finiteJetError_tendsto d 3 m margin hm (J k))

end NativeInvariantSmoothing
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeInvariantSmoothing.alternatingCoefficientDecoder_bound
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeInvariantSmoothing.coefficientWeakJetError_tendsto
