import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Tactic.FinCases

open scoped ContDiff
open Module

namespace P018.TE09

abbrev ReflectionPlane := EuclideanSpace ℝ (Fin 2)

/-- Reflection in the second coordinate axis: the first coordinate changes sign. -/
noncomputable def planeReflection : ReflectionPlane ≃L[ℝ] ReflectionPlane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans
    ((ContinuousLinearEquiv.piCongrRight fun i : Fin 2 =>
      if i = 0 then (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ)
      else ContinuousLinearEquiv.refl ℝ ℝ).trans
        (EuclideanSpace.equiv (Fin 2) ℝ).symm)

theorem planeReflection_apply (u : ReflectionPlane) (i : Fin 2) :
    planeReflection u i = if i = 0 then -u i else u i := by
  by_cases hi : i = 0 <;>
    simp [planeReflection, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.piCongrRight_apply, hi]

@[simp] theorem planeReflection_apply_zero (u : ReflectionPlane) :
    planeReflection u 0 = -u 0 := by simp [planeReflection_apply]

@[simp] theorem planeReflection_apply_one (u : ReflectionPlane) :
    planeReflection u 1 = u 1 := by simp [planeReflection_apply]

@[simp] theorem planeReflection_apply_apply (u : ReflectionPlane) :
    planeReflection (planeReflection u) = u := by
  ext i
  by_cases hi : i = 0 <;> simp [planeReflection_apply, hi]

theorem planeReflection_involutive : Function.Involutive planeReflection :=
  planeReflection_apply_apply

@[simp] theorem planeReflection_symm : planeReflection.symm = planeReflection := by
  apply ContinuousLinearEquiv.ext
  funext u
  apply planeReflection.injective
  simp

@[simp] theorem planeReflection_basis_zero :
    planeReflection ((EuclideanSpace.basisFun (Fin 2) ℝ) 0) =
      -((EuclideanSpace.basisFun (Fin 2) ℝ) 0) := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

@[simp] theorem planeReflection_basis_one :
    planeReflection ((EuclideanSpace.basisFun (Fin 2) ℝ) 1) =
      (EuclideanSpace.basisFun (Fin 2) ℝ) 1 := by
  ext i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

theorem planeReflection_det : planeReflection.toContinuousLinearMap.det = -1 := by
  change LinearMap.det planeReflection.toLinearEquiv.toLinearMap = -1
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

theorem contDiff_planeReflection : ContDiff ℝ ∞ planeReflection :=
  planeReflection.toContinuousLinearMap.contDiff

theorem fderiv_planeReflection (u : ReflectionPlane) :
    fderiv ℝ planeReflection u = planeReflection.toContinuousLinearMap :=
  planeReflection.toContinuousLinearMap.fderiv

/-- A top-degree continuous alternating form transforms by the actual determinant. -/
theorem continuousAlternatingMap_on_linear_basis
    {E ι : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [Fintype ι] [DecidableEq ι]
    (form : E [⋀^ι]→L[ℝ] ℝ) (b : Basis ι ℝ E) (L : E →L[ℝ] E) :
    form (fun i => L (b i)) = L.det * form b := by
  change form.toAlternatingMap (L.toLinearMap ∘ b) = L.det * form.toAlternatingMap b
  rw [form.toAlternatingMap.eq_smul_basis_det b]
  change form b * b.det (L.toLinearMap ∘ b) = L.det * (form b * b.det b)
  rw [b.det_comp L.toLinearMap b, b.det_self]
  simp [mul_comm]

/-- A nonzero top-degree alternating form cannot vanish on a basis. -/
theorem continuousAlternatingMap_basis_ne_zero
    {E ι : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [Finite ι]
    (form : E [⋀^ι]→L[ℝ] ℝ) (b : Basis ι ℝ E) (hform : form ≠ 0) : form b ≠ 0 := by
  intro hzero
  apply hform
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  change form.toAlternatingMap = 0
  exact (form.toAlternatingMap.map_basis_eq_zero_iff b).mp hzero

theorem plane_topform_linear_change
    (form : ReflectionPlane [⋀^Fin 2]→L[ℝ] ℝ) (L : ReflectionPlane →L[ℝ] ReflectionPlane) :
    form (fun i => L ((EuclideanSpace.basisFun (Fin 2) ℝ) i)) =
      L.det * form (EuclideanSpace.basisFun (Fin 2) ℝ) :=
  continuousAlternatingMap_on_linear_basis form (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis L

theorem plane_topform_basis_ne_zero
    (form : ReflectionPlane [⋀^Fin 2]→L[ℝ] ℝ) (hform : form ≠ 0) :
    form (EuclideanSpace.basisFun (Fin 2) ℝ) ≠ 0 :=
  continuousAlternatingMap_basis_ne_zero form (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis hform

theorem plane_topform_reflection (form : ReflectionPlane [⋀^Fin 2]→L[ℝ] ℝ) :
    form (fun i => planeReflection ((EuclideanSpace.basisFun (Fin 2) ℝ) i)) =
      -form (EuclideanSpace.basisFun (Fin 2) ℝ) := by
  change form (fun i => planeReflection.toContinuousLinearMap
    ((EuclideanSpace.basisFun (Fin 2) ℝ) i)) = _
  rw [plane_topform_linear_change, planeReflection_det]
  simp

end P018.TE09

#print axioms P018.TE09.planeReflection_det
#print axioms P018.TE09.continuousAlternatingMap_on_linear_basis
#print axioms P018.TE09.plane_topform_basis_ne_zero
