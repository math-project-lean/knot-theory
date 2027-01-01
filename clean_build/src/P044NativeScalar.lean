import KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification

/-! The native Cartan diagonal is a continuous, purely imaginary scalar.
The sign and coordinate are those of the original modelMatrix. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P044NativeScalar
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020 NativeAdjointModelIdentification
open KnotHolonomy.Dots.Development.SingularAnalysis

theorem modelMatrix_zero_zero (T : AdjointModel) :
    modelMatrix T 0 0 = ((nativeHilbertEquiv T).ofLp.1 : ℂ) * Complex.I := by
  rw [← toMatrix_nativeHilbertEquiv]
  simp [SU2HilbertTrace.toMatrix_apply,
    KnotHolonomy.Analysis.SU2AngularConnection.coordinateMatrix, mul_comm]

theorem modelMatrix_zero_zero_continuous :
    Continuous (fun T : AdjointModel => modelMatrix T 0 0) := by
  simp_rw [modelMatrix_zero_zero]
  change Continuous (fun T : AdjointModel => ((nativeHilbertIsometry T).ofLp.1 : ℂ) * Complex.I)
  fun_prop

/-- The original 00-entry as an actual continuous real-linear functional. -/
def modelMatrixZeroZeroCLM : AdjointModel →L[ℝ] ℂ where
  toFun := fun T => modelMatrix T 0 0
  map_add' := by
    intro A B
    simp [modelMatrix, AdjointFiber.toEnd, FrobeniusEnd.toEnd]
  map_smul' := by
    intro c A
    simp [modelMatrix, AdjointFiber.toEnd, FrobeniusEnd.toEnd]
  cont := modelMatrix_zero_zero_continuous

theorem modelMatrixZeroZeroCLM_apply (T : AdjointModel) :
    modelMatrixZeroZeroCLM T = modelMatrix T 0 0 := rfl

theorem modelMatrix_zero_zero_im_continuous :
    Continuous (fun T : AdjointModel => (modelMatrix T 0 0).im) :=
  Complex.continuous_im.comp modelMatrix_zero_zero_continuous

theorem modelMatrix_zero_zero_pure (T : AdjointModel) :
    modelMatrix T 0 0 = Complex.I * (((modelMatrix T 0 0).im : ℝ) : ℂ) := by
  rw [modelMatrix_zero_zero]
  simp [mul_comm]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P044NativeScalar
