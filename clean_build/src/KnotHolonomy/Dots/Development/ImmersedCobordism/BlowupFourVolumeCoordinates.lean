import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupCompactFormClosed
import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupCanonicalMeasureTransition

/-! # Actual oriented determinant and canonical local volume covectors -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism


def complexPairRealBasis : Module.Basis (Fin 4) ℝ (ℂ × ℂ) :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map complexCoordinates.toLinearEquiv

theorem complexPairRealBasis_repr (z : ℂ × ℂ) (i : Fin 4) :
    complexPairRealBasis.repr z i = complexFour z i := rfl


theorem complexPairRealBasis_det (v : Fin 4 → ℂ × ℂ) :
    complexPairRealBasis.det v = Matrix.det (fun i j => complexFour (v j) i) := by
  rw [Module.Basis.det_apply]
  congr 1

def complexPairVolume : (ℂ × ℂ) [⋀^Fin 4]→L[ℝ] ℝ :=
  { complexPairRealBasis.det with
    cont := by
      change Continuous (fun v : Fin 4 → ℂ × ℂ => complexPairRealBasis.det v)
      simp_rw [complexPairRealBasis_det]
      apply Continuous.matrix_det
      fun_prop }

theorem complexPairVolume_apply (v : Fin 4 → ℂ × ℂ) :
    complexPairVolume v = Matrix.det (fun i j => complexFour (v j) i) := complexPairRealBasis_det v

theorem complexPairVolume_basis : complexPairVolume complexPairRealBasis = 1 :=
  complexPairRealBasis.det_self

theorem complexPairVolume_map (L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)) (v : Fin 4 → ℂ × ℂ) :
    complexPairVolume (L ∘ v) = LinearMap.det L.toLinearMap * complexPairVolume v :=
  complexPairRealBasis.det_comp L.toLinearMap v

abbrev LocalBlowupFourForm :=
  ∀ x : LocalBlowup, (TangentSpace 𝓘(ℝ, ℂ × ℂ) x) [⋀^Fin 4]→L[ℝ] ℝ

def localBlowupFourFormChart (α : LocalBlowupFourForm) (φ : (ℂ × ℂ) → LocalBlowup) (v : ℂ × ℂ) :
    (ℂ × ℂ) [⋀^Fin 4]→L[ℝ] ℝ :=
  (α (φ v)).compContinuousLinearMap (localBlowupChartTangent φ v)

def localBlowupChartVolume (e : OpenPartialHomeomorph LocalBlowup (ℂ × ℂ)) (x : LocalBlowup) :
    (TangentSpace 𝓘(ℝ, ℂ × ℂ) x) [⋀^Fin 4]→L[ℝ] ℝ :=
  canonicalBlowupDensity (e x) • complexPairVolume.compContinuousLinearMap (mvfderiv 𝓘(ℝ, ℂ × ℂ) e x)

/-- The pointwise selected native chart is the same two-chart convention as the old atlas. -/
def canonicalLocalBlowupVolume (x : LocalBlowup) :
    (TangentSpace 𝓘(ℝ, ℂ × ℂ) x) [⋀^Fin 4]→L[ℝ] ℝ :=
  if blowupHeight (localBlowupSphere x) ≠ -1 then localBlowupChartVolume northBlowupChart x
  else localBlowupChartVolume southBlowupChart x

theorem localBlowupVector_chart_derivative (f : LocalBlowup → ℂ × ℂ)
    (φ : (ℂ × ℂ) → LocalBlowup) (v h : ℂ × ℂ)
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) f (φ v))
    (hφ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) φ v) :
    mvfderiv 𝓘(ℝ, ℂ × ℂ) f (φ v) (localBlowupChartTangent φ v h) = fderiv ℝ (f ∘ φ) v h := by
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) v
  have hc := congrArg (fun L => L (e.symm h)) (mvfderiv_comp v hf hφ)
  rw [mvfderiv_eq_fderiv] at hc
  have hid : e.toContinuousLinearMap (e.symm h) = h := e.apply_symm_apply h
  change (fderiv ℝ (f ∘ φ) v) (e.toContinuousLinearMap (e.symm h)) =
    (mvfderiv 𝓘(ℝ, ℂ × ℂ) f (φ v))
      ((mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) φ v) (e.symm h)) at hc
  rw [hid] at hc
  exact hc.symm

theorem localBlowupChartVolume_chart (e : OpenPartialHomeomorph LocalBlowup (ℂ × ℂ))
    (φ : (ℂ × ℂ) → LocalBlowup) (v : ℂ × ℂ)
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) e (φ v))
    (hφ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) φ v) :
    localBlowupFourFormChart (localBlowupChartVolume e) φ v =
      (canonicalBlowupDensity (e (φ v)) * LinearMap.det (fderiv ℝ (e ∘ φ) v).toLinearMap) • complexPairVolume := by
  apply ContinuousAlternatingMap.ext
  intro t
  simp only [localBlowupFourFormChart, localBlowupChartVolume,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]
  have he : (mvfderiv 𝓘(ℝ, ℂ × ℂ) e (φ v)) ∘ localBlowupChartTangent φ v ∘ t =
      (fderiv ℝ (e ∘ φ) v) ∘ t := by
    funext i
    exact localBlowupVector_chart_derivative e φ v (t i) hf hφ
  rw [he, complexPairVolume_map]
  ring

end KnotHolonomy.Dots.Development.ImmersedCobordism
