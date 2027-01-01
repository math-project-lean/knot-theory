import KnotHolonomy.ContractRevision20261020.NativeCurvatureTraceBounds

/-! The prescribed identification of the original adjoint endomorphism model
with the retained real Hilbert su(2) coordinates.  Every matrix entry and the
normalized intrinsic trace pairing are preserved. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis
open NativeCurvatureTraceBounds

attribute [local instance] LieRing.ofAssociativeRing
local instance : Module ℝ su2 := (inferInstance : NormedSpace ℝ su2).toModule

private abbrev modelBasis := EuclideanSpace.basisFun (Fin 2) ℂ

def operatorMatrix (A : SU2Model →L[ℂ] SU2Model) : Matrix2 :=
  LinearMap.toMatrix modelBasis.toBasis modelBasis.toBasis A.toLinearMap

theorem modelMatrix_eq_operatorMatrix (A : AdjointModel) :
    modelMatrix A = operatorMatrix (AdjointFiber.toEnd SU2Model A) := by
  ext i j
  simp only [modelMatrix, operatorMatrix, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe]

theorem modelMatrix_mem_su2 (A : AdjointModel) : modelMatrix A ∈ su2 := by
  have hskew : (AdjointFiber.toEnd SU2Model A).adjoint =
      -(AdjointFiber.toEnd SU2Model A) := (skewAdjoint.mem_iff).mp A.property.1
  have htrace : LinearMap.trace ℂ SU2Model
      (AdjointFiber.toEnd SU2Model A).toLinearMap = 0 := A.property.2
  constructor
  · rw [modelMatrix_eq_operatorMatrix]
    unfold operatorMatrix
    rw [← LinearMap.toMatrix_adjoint modelBasis modelBasis,
      ContinuousLinearMap.adjoint_toLinearMap, hskew]
    simp
  · rw [modelMatrix_eq_operatorMatrix]
    exact (LinearMap.trace_eq_matrix_trace ℂ modelBasis.toBasis
      (AdjointFiber.toEnd SU2Model A).toLinearMap).symm.trans htrace

/-- Literal matrix entries of the same actual endomorphism. -/
def nativeToActual : AdjointModel →ₗ[ℝ] su2 where
  toFun A := ⟨modelMatrix A, modelMatrix_mem_su2 A⟩
  map_add' A B := by
    apply Subtype.ext
    ext i j
    rfl
  map_smul' r A := by
    apply Subtype.ext
    ext i j
    have h := congrArg
      (fun L : SU2Model →L[ℝ] SU2Model => L (modelBasis j) i)
      ((AdjointFiber.realEndInclusion SU2Model).map_smul r A)
    exact h

@[simp] theorem nativeToActual_matrix (A : AdjointModel) :
    (nativeToActual A : Matrix2) = modelMatrix A := rfl

/-- The original complex endomorphism recovered from the actual matrix. -/
def actualToNative (A : su2) : AdjointModel :=
  ⟨(Matrix.toLin modelBasis.toBasis modelBasis.toBasis (A : Matrix2)).toContinuousLinearMap, by
    constructor
    · apply (skewAdjoint.mem_iff).mpr
      change ((Matrix.toLin modelBasis.toBasis modelBasis.toBasis (A : Matrix2)).toContinuousLinearMap).adjoint = _
      rw [← LinearMap.adjoint_toContinuousLinearMap,
        ← Matrix.toLin_conjTranspose modelBasis modelBasis, A.property.1]
      simp only [map_neg]
    · change LinearMap.trace ℂ SU2Model
        (Matrix.toLin modelBasis.toBasis modelBasis.toBasis (A : Matrix2)) = 0
      rw [Matrix.trace_toLin_eq]
      exact A.property.2⟩

theorem nativeToActual_injective : Injective nativeToActual := by
  intro A B h
  have hm := congrArg (fun T : su2 => (T : Matrix2)) h
  change modelMatrix A = modelMatrix B at hm
  rw [modelMatrix_eq_operatorMatrix, modelMatrix_eq_operatorMatrix] at hm
  have hl := (LinearMap.toMatrix modelBasis.toBasis modelBasis.toBasis).injective hm
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg (fun L : SU2Model →ₗ[ℂ] SU2Model => L x) hl

theorem nativeToActual_actualToNative (A : su2) : nativeToActual (actualToNative A) = A := by
  apply Subtype.ext
  change modelMatrix (actualToNative A) = (A : Matrix2)
  rw [modelMatrix_eq_operatorMatrix]
  change LinearMap.toMatrix modelBasis.toBasis modelBasis.toBasis
    (Matrix.toLin modelBasis.toBasis modelBasis.toBasis (A : Matrix2)) = _
  exact (LinearMap.toMatrix modelBasis.toBasis modelBasis.toBasis).apply_symm_apply _

def nativeActualEquiv : AdjointModel ≃ₗ[ℝ] su2 :=
  LinearEquiv.ofBijective nativeToActual
    ⟨nativeToActual_injective, fun A => ⟨actualToNative A, nativeToActual_actualToNative A⟩⟩

def nativeHilbertEquiv : AdjointModel ≃ₗ[ℝ] SU2HilbertTrace.HilbertSU2 :=
  nativeActualEquiv.trans SU2HilbertTrace.toActual.symm.toLinearEquiv

theorem toMatrix_nativeHilbertEquiv (A : AdjointModel) :
    SU2HilbertTrace.toMatrix (nativeHilbertEquiv A) = modelMatrix A := by
  change SU2HilbertTrace.toMatrix (SU2HilbertTrace.toActual.symm (nativeToActual A)) = _
  rw [SU2HilbertTrace.toMatrix_symm]
  rfl

/-- Native operator trace is the trace of these literal matrix coefficients. -/
theorem modelMatrix_traceProduct (A B : AdjointModel) :
    (Matrix.trace (modelMatrix A * modelMatrix B)).re =
      realTraceProduct SU2Model A B := by
  rw [modelMatrix_eq_operatorMatrix, modelMatrix_eq_operatorMatrix]
  unfold operatorMatrix realTraceProduct
  rw [← LinearMap.toMatrix_comp modelBasis.toBasis modelBasis.toBasis modelBasis.toBasis]
  exact congrArg Complex.re (LinearMap.trace_eq_matrix_trace ℂ modelBasis.toBasis _).symm

theorem nativeHilbertEquiv_inner (A B : AdjointModel) :
    ⟪nativeHilbertEquiv A, nativeHilbertEquiv B⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [SU2HilbertTrace.inner_eq_neg_half_trace,
    toMatrix_nativeHilbertEquiv, toMatrix_nativeHilbertEquiv,
    modelMatrix_traceProduct, realTraceProduct_eq]
  ring

theorem nativeHilbertEquiv_norm (A : AdjointModel) : ‖nativeHilbertEquiv A‖ = ‖A‖ := by
  have h := nativeHilbertEquiv_inner A A
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (nativeHilbertEquiv A), norm_nonneg A]

/-- A real linear isometry of the original model, with its exact matrix dictionary. -/
def nativeHilbertIsometry : AdjointModel ≃ₗᵢ[ℝ] SU2HilbertTrace.HilbertSU2 where
  toLinearEquiv := nativeHilbertEquiv
  norm_map' := nativeHilbertEquiv_norm

def modelIdentification : ASDAdjoint.ModelIdentification :=
  ⟨nativeHilbertIsometry, toMatrix_nativeHilbertEquiv⟩

/-- The exact original model-identification obligation, with no additional premise. -/
theorem modelIdentificationGoal : ASDAdjoint.ModelIdentificationGoal :=
  ⟨modelIdentification⟩

#print axioms nativeHilbertIsometry
#print axioms toMatrix_nativeHilbertEquiv
#print axioms modelIdentificationGoal

end KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
