import KnotHolonomy.Dots.Development.SphereIntegration.TubeProductConeCometric
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeConeMetric
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeIntrinsicCotangent

/-! Fresh reconstruction of the intrinsic inverse metric on the true inner
tube. The inverse differential is a proved equivalence of actual tangent spaces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection

/-- The actual inverse-tube derivative, with its inverse proved by dimension and injectivity. -/
def nativeTubeInverseDerivativeEquiv (K : Representative) {p : Complement K}
    (hp : p ∈ puncturedTube K) :
    TangentSpace (𝓡 3) p ≃L[ℝ] TangentSpace sourceModel (tubeInverse K p) :=
  (LinearMap.linearEquivOfInjective
    (mfderiv (𝓡 3) sourceModel (tubeInverse K) p).toLinearMap
    (tubeInverse_mfderiv_injective K hp)
    (by
      change finrank ℝ (EuclideanSpace ℝ (Fin 3)) =
        finrank ℝ (EuclideanSpace ℝ (Fin 1) × E2)
      simp [E2])).toContinuousLinearEquiv

@[simp] theorem nativeTubeInverseDerivativeEquiv_apply (K : Representative) {p : Complement K}
    (hp : p ∈ puncturedTube K) (u : TangentSpace (𝓡 3) p) :
    nativeTubeInverseDerivativeEquiv K hp u = mfderiv (𝓡 3) sourceModel (tubeInverse K) p u := rfl

/-- A native covector expressed on the genuine source tangent space. -/
def nativeTubeCovectorPullback (K : Representative) {p : Complement K}
    (hp : p ∈ puncturedTube K) (a : TangentSpace (𝓡 3) p →L[ℝ] ℝ) :
    TangentSpace sourceModel (tubeInverse K p) →L[ℝ] ℝ :=
  a.comp (nativeTubeInverseDerivativeEquiv K hp).symm.toContinuousLinearMap

/-- The actual native sharp is transported to the explicit product-cone sharp. -/
theorem nativeTubeSharp_transport (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {p : Complement K} (hp : p ∈ puncturedTube K)
    (hr : ‖(tubeInverse K p).2‖ ≤ innerRadius K)
    (a : TangentSpace (𝓡 3) p →L[ℝ] ℝ) :
    patchedConeSharp K nu z₀ p a = (nativeTubeInverseDerivativeEquiv K hp).symm
      (tubeProductConeSharp K nu (tubeInverse K p) (nativeTubeCovectorPullback K hp a)) := by
  apply patchedConeFlat_injective K hnu z₀ p
  rw [patchedConeFlat_sharp K hnu]
  ext u
  rw [patchedConeFlat_apply, patchedConeInner_near K nu hp hr]
  unfold nativeTubeConeInner
  change a u = tubeProductConeTensor K nu (tubeInverse K p)
    (nativeTubeInverseDerivativeEquiv K hp
      ((nativeTubeInverseDerivativeEquiv K hp).symm
        (tubeProductConeSharp K nu (tubeInverse K p) (nativeTubeCovectorPullback K hp a))))
    (nativeTubeInverseDerivativeEquiv K hp u)
  rw [ContinuousLinearEquiv.apply_symm_apply,
    tubeProductConeTensor_sharp K hnu (tubeInverse_normal_ne_zero K hp)]
  change a u = a ((nativeTubeInverseDerivativeEquiv K hp).symm
    (nativeTubeInverseDerivativeEquiv K hp u))
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- Exact native inner cometric, including the actual speed and normal cone duality. -/
theorem patchedConeCometric_inner_pullback (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {p : Complement K} (hp : p ∈ puncturedTube K)
    (hr : ‖(tubeInverse K p).2‖ ≤ innerRadius K)
    (a b : TangentSpace (𝓡 3) p →L[ℝ] ℝ) :
    patchedConeCometric K nu z₀ p a b = tubeProductConeCometric K nu (tubeInverse K p)
      (nativeTubeCovectorPullback K hp a) (nativeTubeCovectorPullback K hp b) := by
  rw [patchedConeCometric_eq_apply_sharp, nativeTubeSharp_transport K hnu z₀ hp hr,
    tubeProductConeCometric_eq_apply_sharp]
  rfl

end KnotHolonomy.Dots.Development.SphereIntegration
