import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Finrank

noncomputable section
set_option autoImplicit false
set_option warningAsError false
open scoped TensorProduct
open Module

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT07RealSignatureAlgebra

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]

/-- All dimensions of subspaces on which a full real form has the selected sign. -/
def signDimensions (p : ℝ → Prop) (q : V → V → ℝ) : Set ℕ :=
  {n | ∃ U : Submodule ℝ V, Module.finrank ℝ U = n ∧
    ∀ v : U, v ≠ 0 → p (q v v)}

/-- The signature is taken over all subspaces of the full vector space. -/
def fullSignature (q : V → V → ℝ) : ℤ :=
  (sSup (signDimensions (0 < ·) q) : ℕ) - (sSup (signDimensions (· < 0) q) : ℕ)

/-- A full linear equivalence sends every definite subspace to one of exactly
its dimension; neither subspace nor sign is selected as an extra input. -/
theorem signDimensions_forward (p : ℝ → Prop) (qV : V → V → ℝ)
    (qW : W → W → ℝ) (e : V ≃ₗ[ℝ] W)
    (he : ∀ v w, qW (e v) (e w) = qV v w) :
    signDimensions p qV ⊆ signDimensions p qW := by
  rintro n ⟨U, hdim, hpos⟩
  refine ⟨U.map e.toLinearMap, (e.finrank_map_eq U).trans hdim, ?_⟩
  intro w hw
  obtain ⟨v, rfl⟩ := (e.submoduleMap U).surjective w
  have hv : v ≠ 0 := by
    intro h
    apply hw
    rw [h, map_zero]
  change p (qW (e (v : V)) (e (v : V)))
  rw [he]
  exact hpos v hv

/-- Congruence identifies the complete sets of definite dimensions. -/
theorem signDimensions_congr (p : ℝ → Prop) (qV : V → V → ℝ)
    (qW : W → W → ℝ) (e : V ≃ₗ[ℝ] W)
    (he : ∀ v w, qW (e v) (e w) = qV v w) :
    signDimensions p qW = signDimensions p qV := by
  apply Set.Subset.antisymm
  · apply signDimensions_forward p qW qV e.symm
    intro v w
    simpa using (he (e.symm v) (e.symm w)).symm
  · exact signDimensions_forward p qV qW e he

/-- Sylvester invariance in precisely the original sSup-of-dimensions convention. -/
theorem fullSignature_congr (qV : V → V → ℝ) (qW : W → W → ℝ)
    (e : V ≃ₗ[ℝ] W) (he : ∀ v w, qW (e v) (e w) = qV v w) :
    fullSignature qW = fullSignature qV := by
  unfold fullSignature
  rw [signDimensions_congr (0 < ·) qV qW e he,
    signDimensions_congr (· < 0) qV qW e he]

variable {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℤ M]

/-- Scalar extension is constructed by the universal tensor lift, in both
slots, from the integral bilinear form itself. -/
def realification (Q : LinearMap.BilinForm ℤ M) :
    LinearMap.BilinForm ℝ (ℝ ⊗[ℤ] M) :=
  LinearMap.liftBaseChange ℝ {
    toFun := fun x => ((Algebra.linearMap ℤ ℝ).comp (Q x)).liftBaseChange ℝ
    map_add' := by
      intro x y
      ext r z
      simp [LinearMap.liftBaseChange_tmul, mul_add]
    map_smul' := by
      intro r x
      ext s z
      simp [LinearMap.liftBaseChange_tmul, mul_comm, mul_left_comm]
  }

@[simp]
theorem realification_tmul (Q : LinearMap.BilinForm ℤ M) (a c : ℝ) (v w : M) :
    realification Q (a ⊗ₜ[ℤ] v) (c ⊗ₜ[ℤ] w) = a * c * (Q v w : ℝ) := by
  simp [realification, mul_assoc]

/-- The full scalar extension of an integral form, evaluated in the scalar
extension of an actual integral basis, is its original Gram sum. -/
theorem realified_basis_gram (b : Basis ι ℤ M) (Q : LinearMap.BilinForm ℤ M)
    (a c : ι → ℝ) :
    realification Q ((b.baseChange ℝ).equivFun.symm a)
        ((b.baseChange ℝ).equivFun.symm c) =
      ∑ i, ∑ j, a i * c j * (Q (b i) (b j) : ℝ) := by
  classical
  rw [Basis.equivFun_symm_apply, Basis.equivFun_symm_apply]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    Basis.baseChange_apply, realification_tmul, one_mul,
    smul_eq_mul, mul_one]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT07RealSignatureAlgebra
