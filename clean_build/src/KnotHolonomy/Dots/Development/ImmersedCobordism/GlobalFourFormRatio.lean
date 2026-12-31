import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalVolumeRegularity

/-! # Unique intrinsic scalar ratio of actual global top covectors -/
noncomputable section
open Manifold
open scoped Manifold
set_option maxHeartbeats 900000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

variable (d : ImmersedDisk K)

def globalBlowupTangentFourBasis (x : GlobalBlowup d) :
    Module.Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) x) := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

theorem globalReferenceFourVolume_basis_ne_zero (x : GlobalBlowup d) :
    globalReferenceFourVolume d x (globalBlowupTangentFourBasis d x) ≠ 0 := by
  apply (AlternatingMap.map_basis_ne_zero_iff (globalBlowupTangentFourBasis d x)
    (globalReferenceFourVolume d x).toAlternatingMap).mpr
  intro hz
  apply globalReferenceFourVolume_ne_zero d x
  exact ContinuousAlternatingMap.toAlternatingMap_injective hz

def globalBlowupFourFormRatio (x : GlobalBlowup d)
    (α : (TangentSpace (𝓡∂ 4) x) [⋀^Fin 4]→L[ℝ] ℝ) : ℝ :=
  α (globalBlowupTangentFourBasis d x) / globalReferenceFourVolume d x (globalBlowupTangentFourBasis d x)

theorem globalBlowupFourFormRatio_smul (x : GlobalBlowup d)
    (α : (TangentSpace (𝓡∂ 4) x) [⋀^Fin 4]→L[ℝ] ℝ) :
    α = globalBlowupFourFormRatio d x α • globalReferenceFourVolume d x := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  change α.toAlternatingMap = globalBlowupFourFormRatio d x α • (globalReferenceFourVolume d x).toAlternatingMap
  calc
    α.toAlternatingMap = α (globalBlowupTangentFourBasis d x) • (globalBlowupTangentFourBasis d x).det :=
      α.toAlternatingMap.eq_smul_basis_det (globalBlowupTangentFourBasis d x)
    _ = globalBlowupFourFormRatio d x α •
        (globalReferenceFourVolume d x (globalBlowupTangentFourBasis d x) • (globalBlowupTangentFourBasis d x).det) := by
      rw [smul_smul, globalBlowupFourFormRatio, div_mul_cancel₀ _ (globalReferenceFourVolume_basis_ne_zero d x)]
    _ = globalBlowupFourFormRatio d x α • (globalReferenceFourVolume d x).toAlternatingMap := by
      exact congrArg (fun A => globalBlowupFourFormRatio d x α • A)
        ((globalReferenceFourVolume d x).toAlternatingMap.eq_smul_basis_det (globalBlowupTangentFourBasis d x)).symm

theorem globalBlowupFourFormRatio_unique (x : GlobalBlowup d)
    (α : (TangentSpace (𝓡∂ 4) x) [⋀^Fin 4]→L[ℝ] ℝ) (c : ℝ)
    (h : α = c • globalReferenceFourVolume d x) : globalBlowupFourFormRatio d x α = c := by
  unfold globalBlowupFourFormRatio
  rw [h, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    mul_div_cancel_right₀ _ (globalReferenceFourVolume_basis_ne_zero d x)]

theorem globalBlowupFourFormRatio_any_frame (x : GlobalBlowup d)
    (α : (TangentSpace (𝓡∂ 4) x) [⋀^Fin 4]→L[ℝ] ℝ)
    (v : Fin 4 → TangentSpace (𝓡∂ 4) x) (hv : globalReferenceFourVolume d x v ≠ 0) :
    α v / globalReferenceFourVolume d x v = globalBlowupFourFormRatio d x α := by
  have h := congrArg (fun A => A v) (globalBlowupFourFormRatio_smul d x α)
  change α v = globalBlowupFourFormRatio d x α * globalReferenceFourVolume d x v at h
  rw [h, mul_div_cancel_right₀ _ hv]

theorem globalBlowupFourFormRatio_volume (x : GlobalBlowup d) :
    globalBlowupFourFormRatio d x (globalReferenceFourVolume d x) = 1 :=
  div_self (globalReferenceFourVolume_basis_ne_zero d x)

theorem globalBlowupFourFormRatio_smul_volume (x : GlobalBlowup d) (c : ℝ) :
    globalBlowupFourFormRatio d x (c • globalReferenceFourVolume d x) = c :=
  globalBlowupFourFormRatio_unique d x _ c rfl

end KnotHolonomy.Dots.Development.ImmersedCobordism
