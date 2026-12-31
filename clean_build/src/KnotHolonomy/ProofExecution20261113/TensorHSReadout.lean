import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-! Pointwise full ordered tensor coordinates. These finite-dimensional inner
products must be supplied from the actual physical metrics; the native tangent
norm is not identified with the metric g by this module. No claim is made here
about Borel frames, intrinsic jet tensoriality or Sobolev completions. -/
noncomputable section
open scoped BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
run_cmd Lean.logInfo "TENSOR_HS_READOUT:BEGIN_NOT_PASS"

namespace KnotHolonomy.ProofExecution20261113.TensorHSReadout

universe u v
variable {n r p : ℕ} {E : Type u} {F : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

abbrev Index (n r p : ℕ) := (Fin p → Fin n) × Fin r
abbrev Tensor (p : ℕ) (E : Type u) (F : Type v)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  ContinuousMultilinearMap ℝ (fun _ : Fin p => E) F

/-- Actual ordered-frame coordinate values, packaged as a real linear map. -/
def coord (bE : OrthonormalBasis (Fin n) ℝ E)
    (bF : OrthonormalBasis (Fin r) ℝ F) :
    Tensor p E F →ₗ[ℝ] EuclideanSpace ℝ (Index n r p) where
  toFun T := WithLp.toLp 2 fun a => ⟪T (fun j => bE (a.1 j)), bF a.2⟫_ℝ
  map_add' T S := by
    ext a
    simp [inner_add_left]
  map_smul' x T := by
    ext a
    simp [real_inner_smul_left]

@[simp] theorem coord_apply (bE : OrthonormalBasis (Fin n) ℝ E)
    (bF : OrthonormalBasis (Fin r) ℝ F) (T : Tensor p E F)
    (a : Index n r p) :
    coord bE bF T a = ⟪T (fun j => bE (a.1 j)), bF a.2⟫_ℝ := rfl

run_cmd Lean.logInfo "TENSOR_HS_READOUT:COORD_NOT_PASS"

/-- Every value of the tensor is determined by these actual coordinates. -/
theorem coord_injective (bE : OrthonormalBasis (Fin n) ℝ E)
    (bF : OrthonormalBasis (Fin r) ℝ F) : Function.Injective (coord bE bF :
      Tensor p E F → EuclideanSpace ℝ (Index n r p)) := by
  intro T S h
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin p => bE.toBasis)
  intro a
  apply bF.repr.injective
  ext c
  rw [bF.repr_apply_apply, bF.repr_apply_apply]
  have hc := congrArg (fun z : EuclideanSpace ℝ (Index n r p) => z (a, c)) h
  simpa only [coord_apply, real_inner_comm, OrthonormalBasis.coe_toBasis, ContinuousMultilinearMap.coe_coe] using hc

run_cmd Lean.logInfo "TENSOR_HS_READOUT:INJECTIVITY_NOT_PASS"

/-- Parseval in the physical output fiber, at a fixed ordered input frame. -/
theorem fiber_parseval (bE : OrthonormalBasis (Fin n) ℝ E)
    (bF : OrthonormalBasis (Fin r) ℝ F) (T : Tensor p E F)
    (a : Fin p → Fin n) :
    (∑ c : Fin r, ‖coord bE bF T (a, c)‖ ^ 2) =
      ‖T (fun j => bE (a j))‖ ^ 2 := by
  simpa only [coord_apply] using bF.sum_sq_norm_inner_left (T (fun j => bE (a j)))

/-- This is the full ordered-tensor HS formula; it has no factorial. -/
theorem coord_norm_sq (bE : OrthonormalBasis (Fin n) ℝ E)
    (bF : OrthonormalBasis (Fin r) ℝ F) (T : Tensor p E F) :
    ‖coord bE bF T‖ ^ 2 =
      ∑ a : Fin p → Fin n, ‖T (fun j => bE (a j))‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => fiber_parseval bE bF T a

/-- Full function value of the actual bundled coordinate map. -/
theorem coord_full_value (bE : OrthonormalBasis (Fin n) ℝ E)
    (bF : OrthonormalBasis (Fin r) ℝ F) :
    ⇑(coord (p := p) bE bF) =
      (fun T : Tensor p E F => WithLp.toLp 2
        (fun a : Index n r p => ⟪T (fun j => bE (a.1 j)), bF a.2⟫_ℝ)) := rfl

private def coord_data_binding (bE : OrthonormalBasis (Fin n) ℝ E)
    (bF : OrthonormalBasis (Fin r) ℝ F) :
    Tensor p E F →ₗ[ℝ] EuclideanSpace ℝ (Index n r p) := coord bE bF

run_cmd Lean.logInfo "TENSOR_HS_READOUT:SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.TensorHSReadout


