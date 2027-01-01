import KnotHolonomy.ContractRevision20261020.NativeSharpCommutatorBound

/-! First NEW OWN implemented unit after the preserved preformal adoption.
The old Hilbert root is upper-right.  This unit represents the signed LOWER
A10 root in the SAME actual native AdjointModel and uses the old commutator
and exact matrix/Hilbert suppliers, without rebuilding them. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace

namespace KnotHolonomy.ContractRevision20261114.LowerRootNative057
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ContractRevision20261020
open NativeAdjointModelIdentification NativeSharpCommutatorBound NativeWeakCurvatureConstruction

run_cmd Lean.logInfo "LOWER_ROOT057_OWN_START"

/-- Real-antilinear change from the old upper A01 coordinate to lower A10. -/
def lowerTwist (z : ℂ) : ℂ := -star z

theorem lowerTwist_involutive (z : ℂ) : lowerTwist (lowerTwist z) = z := by
  simp [lowerTwist]

theorem lowerTwist_mul (c z : ℂ) : lowerTwist (c * z) = star c * lowerTwist z := by
  simp [lowerTwist]

def lowerMatrix (z : ℂ) : Matrix2 := X (lowerTwist z)

theorem lowerMatrix_entries (z : ℂ) : lowerMatrix z = !![0, -star z; z, 0] := by
  simp [lowerMatrix, lowerTwist, X]

/-- This is the original endomorphism AdjointModel, not an abstract new root. -/
def lowerNative (z : ℂ) : AdjointModel :=
  nativeHilbertEquiv.symm (SU2HilbertTrace.root (lowerTwist z))

def cartanNative : AdjointModel :=
  nativeHilbertEquiv.symm (SU2HilbertTrace.diagonal 1)

def lowerCoordinate (A : AdjointModel) : ℂ := modelMatrix A 1 0

theorem nativeHilbert_lowerNative (z : ℂ) :
    nativeHilbertEquiv (lowerNative z) = SU2HilbertTrace.root (lowerTwist z) := by
  exact nativeHilbertEquiv.apply_symm_apply _

theorem modelMatrix_lowerNative (z : ℂ) : modelMatrix (lowerNative z) = lowerMatrix z := by
  rw [← toMatrix_nativeHilbertEquiv, nativeHilbert_lowerNative, SU2HilbertTrace.toMatrix_root]
  rfl

theorem modelMatrix_cartanNative : modelMatrix cartanNative = H := by
  rw [← toMatrix_nativeHilbertEquiv]
  change SU2HilbertTrace.toMatrix
    (nativeHilbertEquiv (nativeHilbertEquiv.symm (SU2HilbertTrace.diagonal 1))) = H
  rw [nativeHilbertEquiv.apply_symm_apply, SU2HilbertTrace.toMatrix_diagonal, one_smul]

theorem lowerCoordinate_lowerNative (z : ℂ) : lowerCoordinate (lowerNative z) = z := by
  simp [lowerCoordinate, modelMatrix_lowerNative, lowerMatrix_entries]

theorem lowerNative_injective : Function.Injective lowerNative := by
  intro z w h
  have hh := congrArg lowerCoordinate h
  simpa only [lowerCoordinate_lowerNative] using hh

theorem old_upper_native_as_lower (z : ℂ) :
    nativeHilbertEquiv.symm (SU2HilbertTrace.root z) = lowerNative (lowerTwist z) := by
  simp [lowerNative, lowerTwist_involutive]

run_cmd Lean.logInfo "LOWER_ROOT057_ACTUAL_NATIVE_MATRIX_CONNECTED"

/-- Native actualCommutator and the old +2 upper identity give the signed -2 lower action. -/
theorem native_cartan_lower_commutator (z : ℂ) :
    actualCommutator SU2Model cartanNative (lowerNative z) =
      lowerNative ((-2 : ℂ) * Complex.I * z) := by
  apply nativeToActual_injective
  apply Subtype.ext
  change modelMatrix (actualCommutator SU2Model cartanNative (lowerNative z)) =
    modelMatrix (lowerNative ((-2 : ℂ) * Complex.I * z))
  rw [modelMatrix_actualCommutator, modelMatrix_cartanNative,
    modelMatrix_lowerNative, modelMatrix_lowerNative]
  unfold lowerMatrix
  rw [H_commutator_X]
  apply congrArg X
  simp [lowerTwist]

/-- The SAME actual native commutator is tied to the retained Hilbert adjoint. -/
theorem hilbert_adjoint_cartan_lower (z : ℂ) :
    SU2HilbertTrace.adjoint (SU2HilbertTrace.toActual (nativeHilbertEquiv cartanNative))
      (nativeHilbertEquiv (lowerNative z)) =
        SU2HilbertTrace.root (lowerTwist ((-2 : ℂ) * Complex.I * z)) := by
  rw [← nativeHilbert_commutator, native_cartan_lower_commutator, nativeHilbert_lowerNative]

/-- The signed lower J acts on the actual native real fiber. -/
def signedRootJ (A : AdjointModel) : AdjointModel :=
  (- (1 / 2 : ℝ)) • actualCommutator SU2Model cartanNative A

theorem lowerNative_real_smul (r : ℝ) (z : ℂ) :
    lowerNative ((r : ℂ) * z) = r • lowerNative z := by
  apply nativeHilbertEquiv.injective
  rw [map_smul, nativeHilbert_lowerNative, nativeHilbert_lowerNative]
  change WithLp.toLp 2 ((0 : ℝ), -star ((r : ℂ) * z)) =
    r • WithLp.toLp 2 ((0 : ℝ), -star z)
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℂ).injective
  ext <;> simp [Complex.real_smul]

theorem signedRootJ_lowerNative (z : ℂ) :
    signedRootJ (lowerNative z) = lowerNative (Complex.I * z) := by
  rw [signedRootJ, native_cartan_lower_commutator, ← lowerNative_real_smul]
  apply congrArg lowerNative
  push_cast
  ring

theorem signedRootJ_sq_lowerNative (z : ℂ) :
    signedRootJ (signedRootJ (lowerNative z)) = lowerNative (-z) := by
  rw [signedRootJ_lowerNative, signedRootJ_lowerNative]
  congr 1
  simp [← mul_assoc]

theorem lowerCoordinate_signedRootJ (z : ℂ) :
    lowerCoordinate (signedRootJ (lowerNative z)) = Complex.I * z := by
  rw [signedRootJ_lowerNative, lowerCoordinate_lowerNative]

theorem norm_lowerNative (z : ℂ) : ‖lowerNative z‖ = ‖z‖ := by
  rw [← nativeHilbertEquiv_norm (lowerNative z), nativeHilbert_lowerNative,
    SU2HilbertTrace.norm_root]
  simp [lowerTwist]

theorem norm_signedRootJ_lowerNative (z : ℂ) :
    ‖signedRootJ (lowerNative z)‖ = ‖lowerNative z‖ := by
  rw [signedRootJ_lowerNative, norm_lowerNative, norm_lowerNative]
  simp

run_cmd Lean.logInfo "LOWER_ROOT057_SIGNED_NATIVE_J_COMPLETE"

end KnotHolonomy.ContractRevision20261114.LowerRootNative057
run_cmd Lean.logInfo "LOWER_ROOT057_SOURCE_EOF"
