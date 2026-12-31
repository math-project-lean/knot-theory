import KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric
import KnotHolonomy.ProofExecution20261113.TensorHSBasisChange
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! Actual pointwise metric frame and full ordered-tensor coordinates. No
measurability, smooth frame, jet, fiber trace, or Sobolev assertion. -/
open InnerProductSpace
noncomputable section
open Bundle Manifold
open scoped Manifold InnerProductSpace BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
run_cmd Lean.logInfo "PHYSICAL_TENSOR_READOUT:BEGIN_NOT_PASS"

namespace KnotHolonomy.ProofExecution20261113.PhysicalTensorReadout
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric
open PhysicalTangent TensorHSReadout TensorHSBasisChange
universe u v
variable {n r p : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
variable (g : SmoothMetric (n := n) M) (q : M)

/-- The actual native standard basis transported to the metric carrier. -/
def physicalBasis : Module.Basis (Fin n) ℝ (PhysicalTangent g q) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map (toNative g q).symm

theorem physicalBasis_data_value :
    physicalBasis g q = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map (toNative g q).symm := rfl

theorem physicalBasis_apply (i : Fin n) :
    physicalBasis g q i = (toNative g q).symm (EuclideanSpace.basisFun (Fin n) ℝ i) := rfl

theorem physical_finrank : Module.finrank ℝ (PhysicalTangent g q) = Fintype.card (Fin n) :=
  Module.finrank_eq_card_basis (physicalBasis g q)

/-- Pointwise Gram–Schmidt applied to the transported actual native basis. -/
def physicalONB : OrthonormalBasis (Fin n) ℝ (PhysicalTangent g q) :=
  gramSchmidtOrthonormalBasis (physical_finrank g q) (physicalBasis g q)

theorem physicalONB_data_value :
    physicalONB g q = gramSchmidtOrthonormalBasis (physical_finrank g q) (physicalBasis g q) := rfl

theorem physicalONB_apply (i : Fin n) :
    physicalONB g q i = gramSchmidtNormed ℝ (physicalBasis g q) i := by
  apply gramSchmidtOrthonormalBasis_apply
  exact LinearIndependent.ne_zero i (gramSchmidtNormed_linearIndependent (physicalBasis g q).linearIndependent)

theorem physicalONB_full_value :
    ⇑(physicalONB g q) = gramSchmidtNormed ℝ (physicalBasis g q) := by
  funext i
  exact physicalONB_apply g q i

theorem physicalONB_g (i j : Fin n) :
    g.tensor q (physicalONB g q i).val (physicalONB g q j).val = if i = j then 1 else 0 := by
  simpa only [← inner_eq_g] using (physicalONB g q).inner_eq_ite i j

run_cmd Lean.logInfo "PHYSICAL_TENSOR_READOUT:FRAME_NOT_PASS"

variable {F : Type v} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The actual pullback of a native tensor, packaged with its linearity. -/
def physicalTensorLinear : NativeTensor (n := n) (q := q) (F := F) (p := p) →ₗ[ℝ]
    PhysicalTensor g q (F := F) (p := p) where
  toFun := physicalTensor g q
  map_add' T S := by ext x; rfl
  map_smul' c T := by ext x; rfl

theorem physicalTensorLinear_data_value :
    physicalTensorLinear (p := p) (F := F) g q =
      { toFun := physicalTensor g q
        map_add' := by intro T S; ext x; rfl
        map_smul' := by intro c T; ext x; rfl } := rfl

theorem physicalTensorLinear_full_value :
    ⇑(physicalTensorLinear (p := p) (F := F) g q) = physicalTensor g q := rfl

def readout (bF : OrthonormalBasis (Fin r) ℝ F) :
    NativeTensor (n := n) (q := q) (F := F) (p := p) →ₗ[ℝ]
      EuclideanSpace ℝ (Index n r p) :=
  (coord (physicalONB g q) bF).comp (physicalTensorLinear g q)

theorem readout_data_value (bF : OrthonormalBasis (Fin r) ℝ F) :
    readout (p := p) g q bF = (coord (physicalONB g q) bF).comp (physicalTensorLinear g q) := rfl

@[simp] theorem readout_apply (bF : OrthonormalBasis (Fin r) ℝ F)
    (T : NativeTensor (n := n) (q := q) (F := F) (p := p)) (a : Index n r p) :
    readout g q bF T a =
      ⟪T (fun j => (physicalONB g q (a.1 j)).val), bF a.2⟫_ℝ := rfl

theorem readout_full_value (bF : OrthonormalBasis (Fin r) ℝ F) :
    ⇑(readout (p := p) g q bF) =
      (fun T : NativeTensor (n := n) (q := q) (F := F) (p := p) => WithLp.toLp 2
        (fun a : Index n r p =>
          ⟪T (fun j => (physicalONB g q (a.1 j)).val), bF a.2⟫_ℝ)) := rfl

theorem readout_injective (bF : OrthonormalBasis (Fin r) ℝ F) :
    Function.Injective (readout (p := p) g q bF) := by
  intro T S h
  have h' : physicalTensor g q T = physicalTensor g q S :=
    coord_injective (physicalONB g q) bF h
  have h'' := congrArg (nativeTensor g q) h'
  simpa only [native_physical] using h''

theorem readout_norm_sq (bF : OrthonormalBasis (Fin r) ℝ F)
    (T : NativeTensor (n := n) (q := q) (F := F) (p := p)) :
    ‖readout g q bF T‖ ^ 2 =
      ∑ a : Fin p → Fin n, ‖T (fun j => (physicalONB g q (a j)).val)‖ ^ 2 := by
  change ‖coord (physicalONB g q) bF (physicalTensor g q T)‖ ^ 2 = _
  simpa only [physicalTensor_apply] using
    coord_norm_sq (physicalONB g q) bF (physicalTensor g q T)

theorem readout_norm_basis_independent (bE : OrthonormalBasis (Fin n) ℝ (PhysicalTangent g q))
    (bF bF' : OrthonormalBasis (Fin r) ℝ F)
    (T : NativeTensor (n := n) (q := q) (F := F) (p := p)) :
    ‖readout g q bF T‖ = ‖coord bE bF' (physicalTensor g q T)‖ :=
  coord_norm_basis_independent (physicalONB g q) bE bF bF' (physicalTensor g q T)

private def basis_data_binding : Module.Basis (Fin n) ℝ (PhysicalTangent g q) := physicalBasis g q
private def onb_data_binding : OrthonormalBasis (Fin n) ℝ (PhysicalTangent g q) := physicalONB g q
private def tensor_data_binding : NativeTensor (n := n) (q := q) (F := F) (p := p) →ₗ[ℝ]
    PhysicalTensor g q (F := F) (p := p) := physicalTensorLinear g q
private def readout_data_binding (bF : OrthonormalBasis (Fin r) ℝ F) :
    NativeTensor (n := n) (q := q) (F := F) (p := p) →ₗ[ℝ]
      EuclideanSpace ℝ (Index n r p) := readout g q bF
run_cmd Lean.logInfo "PHYSICAL_TENSOR_READOUT:SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.PhysicalTensorReadout
