import KnotHolonomy.Dots.Development.ImmersedCobordism.ProperSourceSheetArea

/-! # Unique intrinsic ratio of actual proper-source two-covectors -/
noncomputable section
open Manifold
open scoped Manifold
set_option maxHeartbeats 900000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

variable (d : ImmersedDisk K)

def properSourceTangentBasis (x : PuncturedSource d) :
    Module.Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) x) := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

theorem properSourceReferenceArea_basis_ne_zero (x : PuncturedSource d) :
    properSourceReferenceArea d x (properSourceTangentBasis d x) ≠ 0 := by
  apply (AlternatingMap.map_basis_ne_zero_iff (properSourceTangentBasis d x)
    (properSourceReferenceArea d x).toAlternatingMap).mpr
  intro hz
  apply properSourceReferenceArea_ne_zero d x
  exact ContinuousAlternatingMap.toAlternatingMap_injective hz

def properSourceFormRatio (x : PuncturedSource d)
    (α : (TangentSpace (𝓡∂ 2) x) [⋀^Fin 2]→L[ℝ] ℝ) : ℝ :=
  α (properSourceTangentBasis d x) / properSourceReferenceArea d x (properSourceTangentBasis d x)

theorem properSourceFormRatio_smul (x : PuncturedSource d)
    (α : (TangentSpace (𝓡∂ 2) x) [⋀^Fin 2]→L[ℝ] ℝ) :
    α = properSourceFormRatio d x α • properSourceReferenceArea d x := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  change α.toAlternatingMap = properSourceFormRatio d x α • (properSourceReferenceArea d x).toAlternatingMap
  calc
    α.toAlternatingMap = α (properSourceTangentBasis d x) • (properSourceTangentBasis d x).det :=
      α.toAlternatingMap.eq_smul_basis_det (properSourceTangentBasis d x)
    _ = properSourceFormRatio d x α •
        (properSourceReferenceArea d x (properSourceTangentBasis d x) • (properSourceTangentBasis d x).det) := by
      rw [smul_smul, properSourceFormRatio, div_mul_cancel₀ _ (properSourceReferenceArea_basis_ne_zero d x)]
    _ = properSourceFormRatio d x α • (properSourceReferenceArea d x).toAlternatingMap := by
      exact congrArg (fun A => properSourceFormRatio d x α • A)
        ((properSourceReferenceArea d x).toAlternatingMap.eq_smul_basis_det (properSourceTangentBasis d x)).symm

theorem properSourceFormRatio_unique (x : PuncturedSource d)
    (α : (TangentSpace (𝓡∂ 2) x) [⋀^Fin 2]→L[ℝ] ℝ) (c : ℝ)
    (h : α = c • properSourceReferenceArea d x) : properSourceFormRatio d x α = c := by
  unfold properSourceFormRatio
  rw [h, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    mul_div_cancel_right₀ _ (properSourceReferenceArea_basis_ne_zero d x)]

theorem properSourceFormRatio_any_frame (x : PuncturedSource d)
    (α : (TangentSpace (𝓡∂ 2) x) [⋀^Fin 2]→L[ℝ] ℝ)
    (v : Fin 2 → TangentSpace (𝓡∂ 2) x) (hv : properSourceReferenceArea d x v ≠ 0) :
    α v / properSourceReferenceArea d x v = properSourceFormRatio d x α := by
  have h := congrArg (fun A => A v) (properSourceFormRatio_smul d x α)
  change α v = properSourceFormRatio d x α * properSourceReferenceArea d x v at h
  rw [h, mul_div_cancel_right₀ _ hv]

theorem properSourceFormRatio_volume (x : PuncturedSource d) :
    properSourceFormRatio d x (properSourceReferenceArea d x) = 1 :=
  div_self (properSourceReferenceArea_basis_ne_zero d x)

theorem properSourceFormRatio_smul_volume (x : PuncturedSource d) (c : ℝ) :
    properSourceFormRatio d x (c • properSourceReferenceArea d x) = c :=
  properSourceFormRatio_unique d x _ c rfl

end KnotHolonomy.Dots.Development.ImmersedCobordism
