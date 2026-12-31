import KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-! Pointwise metric carrier built from the actual metric tensor. The native
norm is not identified with the physical norm. No Borel assertion is made. -/
noncomputable section
open Bundle Manifold
open scoped Manifold InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
run_cmd Lean.logInfo "PHYSICAL_TANGENT_METRIC:BEGIN_NOT_PASS"

namespace KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
variable (g : SmoothMetric (n := n) M) (q : M)

/-- A separate carrier: only the underlying vectors, not their norm, are copied. -/
structure PhysicalTangent (g : SmoothMetric (n := n) M) (q : M) where
  val : TangentSpace (𝓡 n) q

namespace PhysicalTangent

def equiv : PhysicalTangent g q ≃ TangentSpace (𝓡 n) q where
  toFun := val
  invFun := fun x => ⟨x⟩
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

instance : AddCommGroup (PhysicalTangent g q) := (equiv g q).addCommGroup

def addEquiv : PhysicalTangent g q ≃+ TangentSpace (𝓡 n) q where
  toEquiv := equiv g q
  map_add' := by intro x y; rfl

instance : Module ℝ (PhysicalTangent g q) := (addEquiv g q).module ℝ

def toNative : PhysicalTangent g q ≃ₗ[ℝ] TangentSpace (𝓡 n) q :=
  (addEquiv g q).linearEquiv ℝ

@[simp] theorem toNative_apply (x : PhysicalTangent g q) : toNative g q x = x.val := rfl
@[simp] theorem toNative_symm_apply (x : TangentSpace (𝓡 n) q) :
    (toNative g q).symm x = ⟨x⟩ := rfl

instance core : InnerProductSpace.Core ℝ (PhysicalTangent g q) where
  inner x y := g.tensor q x.val y.val
  conj_inner_symm x y := by simpa using (g.symmetric q y.val x.val)
  re_inner_nonneg x := by
    by_cases hx : x.val = 0
    · simp [hx]
    · exact le_of_lt (g.positive q x.val hx)
  add_left x y z := by
    change g.tensor q (x.val + y.val) z.val = _
    simp
  smul_left x y r := by
    change g.tensor q (r • x.val) y.val = r * g.tensor q x.val y.val
    simp
  definite x hx := by
    apply (equiv g q).injective
    change x.val = 0
    by_contra h
    exact (ne_of_gt (g.positive q x.val h)) hx

instance : NormedAddCommGroup (PhysicalTangent g q) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

instance : InnerProductSpace ℝ (PhysicalTangent g q) :=
  InnerProductSpace.ofCore _

@[simp] theorem inner_eq_g (x y : PhysicalTangent g q) :
    ⟪x, y⟫_ℝ = g.tensor q x.val y.val := rfl

theorem norm_sq_eq_g (x : PhysicalTangent g q) :
    ‖x‖ ^ 2 = g.tensor q x.val x.val := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_g]

run_cmd Lean.logInfo "PHYSICAL_TANGENT_METRIC:CORE_NOT_PASS"

instance physicalFinite : FiniteDimensional ℝ (PhysicalTangent g q) :=
  FiniteDimensional.of_injective (toNative g q).toLinearMap (toNative g q).injective

instance physicalComplete : CompleteSpace (PhysicalTangent g q) :=
  FiniteDimensional.complete ℝ (PhysicalTangent g q)

def toNativeCL : PhysicalTangent g q ≃L[ℝ] TangentSpace (𝓡 n) q :=
  (toNative g q).toContinuousLinearEquiv

@[simp] theorem toNativeCL_apply (x : PhysicalTangent g q) :
    toNativeCL g q x = x.val := rfl

@[simp] theorem toNativeCL_symm_apply (x : TangentSpace (𝓡 n) q) :
    (toNativeCL g q).symm x = ⟨x⟩ := rfl

run_cmd Lean.logInfo "PHYSICAL_TANGENT_METRIC:CONTINUOUS_EQUIV_NOT_PASS"

variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℕ}

abbrev NativeTensor := ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) F
abbrev PhysicalTensor := ContinuousMultilinearMap ℝ (fun _ : Fin p => PhysicalTangent g q) F

def physicalTensor (T : NativeTensor (n := n) (q := q) (F := F) (p := p)) :
    PhysicalTensor g q (F := F) (p := p) :=
  T.compContinuousLinearMap (fun _ => (toNativeCL g q).toContinuousLinearMap)

theorem physicalTensor_apply (T : NativeTensor (n := n) (q := q) (F := F) (p := p))
    (x : Fin p → PhysicalTangent g q) :
    physicalTensor g q T x = T (fun i => (x i).val) := rfl

theorem physicalTensor_full_value :
    (physicalTensor g q (F := F) (p := p)) =
      fun T => T.compContinuousLinearMap (fun _ => (toNativeCL g q).toContinuousLinearMap) := rfl

def nativeTensor (T : PhysicalTensor g q (F := F) (p := p)) :
    NativeTensor (n := n) (q := q) (F := F) (p := p) :=
  T.compContinuousLinearMap (fun _ => (toNativeCL g q).symm.toContinuousLinearMap)

theorem nativeTensor_apply (T : PhysicalTensor g q (F := F) (p := p))
    (x : Fin p → TangentSpace (𝓡 n) q) :
    nativeTensor g q T x = T (fun i => ⟨x i⟩) := rfl

theorem native_physical (T : NativeTensor (n := n) (q := q) (F := F) (p := p)) :
    nativeTensor g q (physicalTensor g q T) = T := by
  ext x
  rfl

theorem physical_native (T : PhysicalTensor g q (F := F) (p := p)) :
    physicalTensor g q (nativeTensor g q T) = T := by
  ext x
  rfl

/-- Whole values and typed bindings for the actual data and its instance graph. -/
theorem core_inner_full_value :
    (core g q).inner = (fun x y : PhysicalTangent g q => g.tensor q x.val y.val) := rfl

theorem toNative_full_value :
    ⇑(toNative g q) = (fun x : PhysicalTangent g q => x.val) := rfl

theorem toNative_symm_full_value :
    ⇑(toNative g q).symm = (fun x : TangentSpace (𝓡 n) q => (⟨x⟩ : PhysicalTangent g q)) := rfl

theorem toNativeCL_full_value :
    ⇑(toNativeCL g q) = (fun x : PhysicalTangent g q => x.val) := rfl

theorem toNativeCL_symm_full_value :
    ⇑(toNativeCL g q).symm = (fun x : TangentSpace (𝓡 n) q => (⟨x⟩ : PhysicalTangent g q)) := rfl

theorem nativeTensor_full_value :
    (nativeTensor g q (F := F) (p := p)) =
      fun T => T.compContinuousLinearMap (fun _ => (toNativeCL g q).symm.toContinuousLinearMap) := rfl

private def core_data_binding : InnerProductSpace.Core ℝ (PhysicalTangent g q) := core g q
private def add_data_binding : AddCommGroup (PhysicalTangent g q) := inferInstance
private def module_data_binding : Module ℝ (PhysicalTangent g q) := inferInstance
private def norm_group_data_binding : NormedAddCommGroup (PhysicalTangent g q) := inferInstance
private def norm_space_data_binding : NormedSpace ℝ (PhysicalTangent g q) := inferInstance
private def inner_space_data_binding : InnerProductSpace ℝ (PhysicalTangent g q) := inferInstance
private def finite_data_binding : FiniteDimensional ℝ (PhysicalTangent g q) := inferInstance
private def complete_data_binding : CompleteSpace (PhysicalTangent g q) := inferInstance
private def linear_equiv_data_binding : PhysicalTangent g q ≃ₗ[ℝ] TangentSpace (𝓡 n) q := toNative g q
private def continuous_equiv_data_binding : PhysicalTangent g q ≃L[ℝ] TangentSpace (𝓡 n) q := toNativeCL g q
run_cmd Lean.logInfo "PHYSICAL_TANGENT_METRIC:SOURCE_EOF_NOT_PASS"
end PhysicalTangent
end KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric





