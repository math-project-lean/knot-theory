import KnotHolonomy.Dots.Development.FlatCorrespondence.CircleAngularCovector

/-! The actual retained longitudinal covector changes only by the real
longitude phase difference. Its original period is not assumed to vanish. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set Topology Manifold Bundle
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {S : Type*} (t0 : S) (α : S → ℝ)
  (β0 : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)

/-- The original smooth base-circle form survives, with the exact phase
difference subtracted in its genuine native angular covector. -/
def collarUpdatedLongitude (t : S) (s : Circle) : TangentSpace (𝓡 1) s →L[ℝ] ℝ :=
  β0 s - ((α t - α t0) / (2 * Real.pi)) • circleNativeAngularForm s

@[simp] theorem collarUpdatedLongitude_initial (s : Circle) :
    collarUpdatedLongitude t0 α β0 t0 s = β0 s := by
  simp [collarUpdatedLongitude]

theorem collarUpdatedLongitude_apply (t : S) (s : Circle) (u : TangentSpace (𝓡 1) s) :
    collarUpdatedLongitude t0 α β0 t s u =
      β0 s u - (α t - α t0) / (2 * Real.pi) * circleNativeAngularForm s u := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E H')
  [TopologicalSpace S] [ChartedSpace H' S]

/-- Genuine joint smoothness on the original circle tangent bundle and the
actual parameter manifold, with the initial longitudinal remainder retained. -/
theorem collarUpdatedLongitude_joint_contMDiff
    (hα : ContMDiff J 𝓘(ℝ, ℝ) ∞ α)
    (hβ : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => β0 z.proj z.2)) :
    ContMDiff ((𝓡 1).tangent.prod J) 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle × S =>
        collarUpdatedLongitude t0 α β0 z.2 z.1.proj z.1.2) := by
  exact (hβ.comp contMDiff_fst).sub
    ((((hα.comp contMDiff_snd).sub contMDiff_const).div_const _).mul
      (circleNativeAngularForm_contMDiff.comp contMDiff_fst))

end KnotHolonomy.Dots.Development.FlatCorrespondence
