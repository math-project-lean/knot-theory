import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupPhysicalAngularForm

/-! # Genuine pullback of the sphere area form to the actual local blow-up -/
noncomputable section
open Set Function Manifold
open scoped ContDiff Manifold
set_option maxHeartbeats 900000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

abbrev LocalBlowupTwoForm :=
  ∀ x : LocalBlowup, (TangentSpace 𝓘(ℝ, ℂ × ℂ) x) [⋀^Fin 2]→L[ℝ] ℝ

def localBlowupBaseAreaForm (x : LocalBlowup) :
    (TangentSpace 𝓘(ℝ, ℂ × ℂ) x) [⋀^Fin 2]→L[ℝ] ℝ :=
  (exceptionalSphereAreaForm (localBlowupSphere x)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) localBlowupSphere x)

def localBlowupFormExceptionalPullback (α : LocalBlowupTwoForm) (s : BlowupSphere) :
    (TangentSpace 𝓘(ℝ, ℂ) s) [⋀^Fin 2]→L[ℝ] ℝ :=
  (α (exceptionalPoint s)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) exceptionalPoint s)

theorem localBlowupBaseAreaForm_exceptional (s : BlowupSphere) :
    localBlowupFormExceptionalPullback localBlowupBaseAreaForm s = exceptionalSphereAreaForm s := by
  have he : localBlowupSphere ∘ exceptionalPoint = (id : BlowupSphere → BlowupSphere) := rfl
  have hd := mfderiv_comp s ((localBlowupSphere_smooth (exceptionalPoint s)).mdifferentiableAt (by simp))
    ((exceptionalPoint_isSmoothEmbedding.contMDiff s).mdifferentiableAt (by simp))
  rw [he, mfderiv_id] at hd
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [localBlowupFormExceptionalPullback, localBlowupBaseAreaForm,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change exceptionalSphereAreaForm s
    (fun i => (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) localBlowupSphere (exceptionalPoint s))
      ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) exceptionalPoint s) (v i))) = _
  congr 1
  funext i
  exact (congrArg (fun L => L (v i)) hd).symm

end KnotHolonomy.Dots.Development.ImmersedCobordism
