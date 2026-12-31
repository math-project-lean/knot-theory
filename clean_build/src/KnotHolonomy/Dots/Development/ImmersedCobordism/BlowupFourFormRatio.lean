import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupFourVolumeChartLaw

/-! # Unique intrinsic scalar ratio of actual local top covectors -/
noncomputable section
open Manifold
open scoped Manifold
set_option maxHeartbeats 900000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def localBlowupTangentFourBasis (x : LocalBlowup) :
    Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, ℂ × ℂ) x) := complexPairRealBasis

theorem canonicalLocalBlowupVolume_basis_ne_zero (x : LocalBlowup) :
    canonicalLocalBlowupVolume x (localBlowupTangentFourBasis x) ≠ 0 := by
  apply (AlternatingMap.map_basis_ne_zero_iff (localBlowupTangentFourBasis x)
    (canonicalLocalBlowupVolume x).toAlternatingMap).mpr
  intro hz
  apply canonicalLocalBlowupVolume_ne_zero x
  exact ContinuousAlternatingMap.toAlternatingMap_injective hz

def localBlowupFourFormRatio (x : LocalBlowup)
    (α : (TangentSpace 𝓘(ℝ, ℂ × ℂ) x) [⋀^Fin 4]→L[ℝ] ℝ) : ℝ :=
  α (localBlowupTangentFourBasis x) / canonicalLocalBlowupVolume x (localBlowupTangentFourBasis x)

theorem localBlowupFourFormRatio_smul (x : LocalBlowup)
    (α : (TangentSpace 𝓘(ℝ, ℂ × ℂ) x) [⋀^Fin 4]→L[ℝ] ℝ) :
    α = localBlowupFourFormRatio x α • canonicalLocalBlowupVolume x := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  change α.toAlternatingMap = localBlowupFourFormRatio x α • (canonicalLocalBlowupVolume x).toAlternatingMap
  calc
    α.toAlternatingMap = α (localBlowupTangentFourBasis x) • (localBlowupTangentFourBasis x).det :=
      α.toAlternatingMap.eq_smul_basis_det (localBlowupTangentFourBasis x)
    _ = localBlowupFourFormRatio x α •
        (canonicalLocalBlowupVolume x (localBlowupTangentFourBasis x) • (localBlowupTangentFourBasis x).det) := by
      rw [smul_smul, localBlowupFourFormRatio, div_mul_cancel₀ _ (canonicalLocalBlowupVolume_basis_ne_zero x)]
    _ = localBlowupFourFormRatio x α • (canonicalLocalBlowupVolume x).toAlternatingMap := by
      exact congrArg (fun A => localBlowupFourFormRatio x α • A)
        ((canonicalLocalBlowupVolume x).toAlternatingMap.eq_smul_basis_det (localBlowupTangentFourBasis x)).symm

theorem localBlowupFourFormRatio_unique (x : LocalBlowup)
    (α : (TangentSpace 𝓘(ℝ, ℂ × ℂ) x) [⋀^Fin 4]→L[ℝ] ℝ) (c : ℝ)
    (h : α = c • canonicalLocalBlowupVolume x) : localBlowupFourFormRatio x α = c := by
  unfold localBlowupFourFormRatio
  rw [h, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    mul_div_cancel_right₀ _ (canonicalLocalBlowupVolume_basis_ne_zero x)]

theorem localBlowupFourFormRatio_any_frame (x : LocalBlowup)
    (α : (TangentSpace 𝓘(ℝ, ℂ × ℂ) x) [⋀^Fin 4]→L[ℝ] ℝ)
    (v : Fin 4 → TangentSpace 𝓘(ℝ, ℂ × ℂ) x) (hv : canonicalLocalBlowupVolume x v ≠ 0) :
    α v / canonicalLocalBlowupVolume x v = localBlowupFourFormRatio x α := by
  have h := congrArg (fun A => A v) (localBlowupFourFormRatio_smul x α)
  change α v = localBlowupFourFormRatio x α * canonicalLocalBlowupVolume x v at h
  rw [h, mul_div_cancel_right₀ _ hv]

theorem localBlowupFourFormRatio_volume (x : LocalBlowup) :
    localBlowupFourFormRatio x (canonicalLocalBlowupVolume x) = 1 :=
  div_self (canonicalLocalBlowupVolume_basis_ne_zero x)

theorem localBlowupFourFormRatio_smul_volume (x : LocalBlowup) (c : ℝ) :
    localBlowupFourFormRatio x (c • canonicalLocalBlowupVolume x) = c :=
  localBlowupFourFormRatio_unique x _ c rfl

end KnotHolonomy.Dots.Development.ImmersedCobordism
