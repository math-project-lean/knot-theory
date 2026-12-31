import KnotHolonomy.Dots.Development.ImmersedCobordism.ExceptionalSphereAreaForm

/-! # Intrinsic scalar ratio of actual top covectors

A temporary basis computes the scalar. The exact global covector equality and
uniqueness prove that its value is independent of every such choice.
-/
noncomputable section
open Manifold
open scoped Manifold
set_option maxHeartbeats 900000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def exceptionalSphereTangentBasis (s : BlowupSphere) :
    Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) s) :=
  Complex.orthonormalBasisOneI.toBasis

theorem exceptionalSphereAreaForm_basis_ne_zero (s : BlowupSphere) :
    exceptionalSphereAreaForm s (exceptionalSphereTangentBasis s) ≠ 0 := by
  apply (AlternatingMap.map_basis_ne_zero_iff (exceptionalSphereTangentBasis s)
    (exceptionalSphereAreaForm s).toAlternatingMap).mpr
  intro hz
  apply exceptionalSphereAreaForm_ne_zero s
  exact ContinuousAlternatingMap.toAlternatingMap_injective hz

def exceptionalSphereFormRatio (s : BlowupSphere)
    (α : (TangentSpace 𝓘(ℝ, ℂ) s) [⋀^Fin 2]→L[ℝ] ℝ) : ℝ :=
  α (exceptionalSphereTangentBasis s) /
    exceptionalSphereAreaForm s (exceptionalSphereTangentBasis s)

/-- Every actual top covector equals its ratio times the actual outward area form. -/
theorem exceptionalSphereFormRatio_smul (s : BlowupSphere)
    (α : (TangentSpace 𝓘(ℝ, ℂ) s) [⋀^Fin 2]→L[ℝ] ℝ) :
    α = exceptionalSphereFormRatio s α • exceptionalSphereAreaForm s := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  change α.toAlternatingMap = exceptionalSphereFormRatio s α • (exceptionalSphereAreaForm s).toAlternatingMap
  calc
    α.toAlternatingMap = α (exceptionalSphereTangentBasis s) • (exceptionalSphereTangentBasis s).det :=
      α.toAlternatingMap.eq_smul_basis_det (exceptionalSphereTangentBasis s)
    _ = exceptionalSphereFormRatio s α •
        (exceptionalSphereAreaForm s (exceptionalSphereTangentBasis s) • (exceptionalSphereTangentBasis s).det) := by
      rw [smul_smul, exceptionalSphereFormRatio, div_mul_cancel₀ _ (exceptionalSphereAreaForm_basis_ne_zero s)]
    _ = exceptionalSphereFormRatio s α • (exceptionalSphereAreaForm s).toAlternatingMap := by
      exact congrArg (fun f => exceptionalSphereFormRatio s α • f)
        ((exceptionalSphereAreaForm s).toAlternatingMap.eq_smul_basis_det (exceptionalSphereTangentBasis s)).symm

theorem exceptionalSphereFormRatio_unique (s : BlowupSphere)
    (α : (TangentSpace 𝓘(ℝ, ℂ) s) [⋀^Fin 2]→L[ℝ] ℝ) (c : ℝ)
    (h : α = c • exceptionalSphereAreaForm s) : exceptionalSphereFormRatio s α = c := by
  unfold exceptionalSphereFormRatio
  rw [h, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    mul_div_cancel_right₀ _ (exceptionalSphereAreaForm_basis_ne_zero s)]

/-- The ratio computed on any ordered pair is the same whenever its area is nonzero. -/
theorem exceptionalSphereFormRatio_any_frame (s : BlowupSphere)
    (α : (TangentSpace 𝓘(ℝ, ℂ) s) [⋀^Fin 2]→L[ℝ] ℝ)
    (v : Fin 2 → TangentSpace 𝓘(ℝ, ℂ) s) (hv : exceptionalSphereAreaForm s v ≠ 0) :
    α v / exceptionalSphereAreaForm s v = exceptionalSphereFormRatio s α := by
  have h := congrArg (fun L => L v) (exceptionalSphereFormRatio_smul s α)
  change α v = exceptionalSphereFormRatio s α * exceptionalSphereAreaForm s v at h
  rw [h, mul_div_cancel_right₀ _ hv]

theorem exceptionalSphereFormRatio_area (s : BlowupSphere) :
    exceptionalSphereFormRatio s (exceptionalSphereAreaForm s) = 1 :=
  div_self (exceptionalSphereAreaForm_basis_ne_zero s)

theorem exceptionalSphereFormRatio_smul_area (s : BlowupSphere) (c : ℝ) :
    exceptionalSphereFormRatio s (c • exceptionalSphereAreaForm s) = c :=
  exceptionalSphereFormRatio_unique s _ c rfl

theorem exceptionalSphereFormRatio_add (s : BlowupSphere)
    (α β : (TangentSpace 𝓘(ℝ, ℂ) s) [⋀^Fin 2]→L[ℝ] ℝ) :
    exceptionalSphereFormRatio s (α + β) = exceptionalSphereFormRatio s α + exceptionalSphereFormRatio s β := by
  simp only [exceptionalSphereFormRatio, ContinuousAlternatingMap.add_apply, add_div]

theorem exceptionalSphereFormRatio_smul_value (s : BlowupSphere) (c : ℝ)
    (α : (TangentSpace 𝓘(ℝ, ℂ) s) [⋀^Fin 2]→L[ℝ] ℝ) :
    exceptionalSphereFormRatio s (c • α) = c * exceptionalSphereFormRatio s α := by
  simp only [exceptionalSphereFormRatio, ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_div_assoc]

end KnotHolonomy.Dots.Development.ImmersedCobordism
