import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Topology.Algebra.Module.Alternating.Basic
import TE09Reflection

noncomputable section
set_option autoImplicit false
open Function Module Matrix

namespace P018.TE09

section Shear
variable {E Q : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup Q] [Module ℝ Q]

/-- Adding a tangent vector depending linearly on the normal coordinate. -/
def upperShear (T : Q →ₗ[ℝ] E) : (E × Q) ≃ₗ[ℝ] (E × Q) where
  toFun p := (p.1 + T p.2, p.2)
  invFun p := (p.1 - T p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp [map_add, add_assoc, add_left_comm, add_comm]
  map_smul' r p := by ext <;> simp [map_smul, smul_add]

@[simp] theorem upperShear_apply (T : Q →ₗ[ℝ] E) (p : E × Q) :
    upperShear T p = (p.1 + T p.2, p.2) := rfl

theorem upperShear_matrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (b : Basis ι ℝ E) (c : Basis κ ℝ Q)
    (T : Q →ₗ[ℝ] E) :
    LinearMap.toMatrix (b.prod c) (b.prod c) (upperShear T).toLinearMap =
      Matrix.fromBlocks 1 (LinearMap.toMatrix c b T) 0 1 := by
  ext i j
  cases i <;> cases j <;>
    simp [LinearMap.toMatrix_apply, upperShear, Matrix.one_apply,
      Finsupp.single_apply, eq_comm]

theorem upperShear_det {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (b : Basis ι ℝ E) (c : Basis κ ℝ Q)
    (T : Q →ₗ[ℝ] E) : (upperShear T).toLinearMap.det = 1 := by
  rw [← LinearMap.det_toMatrix (b.prod c), upperShear_matrix b c T,
    Matrix.det_fromBlocks_zero₂₁]
  simp

end Shear

section TopForm
variable {E Q F ι κ τ : Type*}
  [AddCommGroup E] [Module ℝ E] [AddCommGroup Q] [Module ℝ Q]
  [AddCommGroup F] [Module ℝ F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]

theorem alternatingMap_on_linear_basis (form : E [⋀^ι]→ₗ[ℝ] ℝ)
    (b : Basis ι ℝ E) (L : E →ₗ[ℝ] E) :
    form (L ∘ b) = L.det * form b := by
  rw [form.eq_smul_basis_det b]
  change form b * b.det (L ∘ b) = L.det * (form b * b.det b)
  rw [b.det_comp L b, b.det_self]
  simp [mul_comm]

/-- Replacing a normal lift by any linear lift with the same normal coordinate preserves
the top form on the full tangent-plus-normal frame. No orthogonality is required of the new lift. -/
theorem topForm_lift_replacement
    (B : (E × Q) ≃ₗ[ℝ] F) (R : Q →ₗ[ℝ] F)
    (hR : ∀ q : Q, (B.symm (R q)).2 = q)
    (b : Basis ι ℝ E) (c : Basis κ ℝ Q) (reindex : (ι ⊕ κ) ≃ τ)
    (form : F [⋀^τ]→ₗ[ℝ] ℝ) :
    form (fun i => B (((b.prod c).reindex reindex i).1, 0) +
      R (((b.prod c).reindex reindex i).2)) =
      form (((b.prod c).map B).reindex reindex) := by
  let T : Q →ₗ[ℝ] E := (LinearMap.fst ℝ E Q).comp (B.symm.toLinearMap.comp R)
  let d : Basis τ ℝ (E × Q) := (b.prod c).reindex reindex
  let pulled : (E × Q) [⋀^τ]→ₗ[ℝ] ℝ := form.compLinearMap B.toLinearMap
  have hframe : ∀ p : E × Q, B (p.1, 0) + R p.2 = B (upperShear T p) := by
    intro p
    calc
      B (p.1, 0) + R p.2 = B (p.1, 0) + B (B.symm (R p.2)) := by rw [B.apply_symm_apply]
      _ = B ((p.1, 0) + B.symm (R p.2)) := (B.map_add _ _).symm
      _ = B (upperShear T p) := by
        congr 1
        ext <;> simp [T, hR]
  have hdet : (upperShear T).toLinearMap.det = 1 := upperShear_det b c T
  calc
    form (fun i => B ((d i).1, 0) + R ((d i).2)) =
        pulled ((upperShear T).toLinearMap ∘ d) := by
      change form (fun i => B ((d i).1, 0) + R ((d i).2)) =
        form (fun i => B (upperShear T (d i)))
      congr 1
      funext i
      exact hframe (d i)
    _ = pulled d := by
      rw [alternatingMap_on_linear_basis pulled d, hdet, one_mul]
    _ = form (((b.prod c).map B).reindex reindex) := rfl

/-- Projection form of lift independence, matching the actual physical-normal quotient API. -/
theorem topForm_lift_replacement_of_projection
    (B : (E × Q) ≃ₗ[ℝ] F) (projection : F →ₗ[ℝ] Q) (R : Q →ₗ[ℝ] F)
    (hB : ∀ p : E × Q, projection (B p) = p.2)
    (hR : ∀ q : Q, projection (R q) = q)
    (b : Basis ι ℝ E) (c : Basis κ ℝ Q) (reindex : (ι ⊕ κ) ≃ τ)
    (form : F [⋀^τ]→ₗ[ℝ] ℝ) :
    form (fun i => B (((b.prod c).reindex reindex i).1, 0) +
      R (((b.prod c).reindex reindex i).2)) =
      form (((b.prod c).map B).reindex reindex) := by
  apply topForm_lift_replacement B R _ b c reindex form
  intro q
  calc
    (B.symm (R q)).2 = projection (B (B.symm (R q))) := (hB _).symm
    _ = projection (R q) := by rw [B.apply_symm_apply]
    _ = q := hR q

end TopForm

end P018.TE09

#print axioms P018.TE09.topForm_lift_replacement_of_projection
