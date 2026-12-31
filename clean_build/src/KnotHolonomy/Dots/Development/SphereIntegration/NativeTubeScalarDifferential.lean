import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeCometric

/-! Fresh actual scalar differential transport. The scalar target is ℝ and
its derivative is mvfderiv, so no scalar tangent representative is substituted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold
open scoped Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection

/-- A source scalar pulled to the complement by the literal inverse tube map.
Differential assertions are restricted to the genuine punctured tube. -/
def nativeTubeScalar (K : Representative) (f : Source → ℝ) (p : Complement K) : ℝ :=
  f (tubeInverse K p)

/-- The true scalar chain rule in native tangent carriers. -/
theorem nativeTubeScalar_mvfderiv (K : Representative) {p : Complement K}
    (hp : p ∈ puncturedTube K) {f : Source → ℝ}
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ, ℝ) f (tubeInverse K p)) :
    mvfderiv (𝓡 3) (nativeTubeScalar K f) p =
      (mvfderiv sourceModel f (tubeInverse K p)).comp
        (mfderiv (𝓡 3) sourceModel (tubeInverse K) p) :=
  mvfderiv_comp p hf ((tubeInverse_contMDiffAt K hp).mdifferentiableAt (by simp))

/-- Pulling the actual scalar derivative back recovers exactly the source derivative. -/
theorem nativeTubeScalar_differential_pullback (K : Representative) {p : Complement K}
    (hp : p ∈ puncturedTube K) {f : Source → ℝ}
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ, ℝ) f (tubeInverse K p)) :
    nativeTubeCovectorPullback K hp (mvfderiv (𝓡 3) (nativeTubeScalar K f) p) =
      mvfderiv sourceModel f (tubeInverse K p) := by
  ext u
  rw [nativeTubeScalar_mvfderiv K hp hf]
  change mvfderiv sourceModel f (tubeInverse K p)
    (nativeTubeInverseDerivativeEquiv K hp ((nativeTubeInverseDerivativeEquiv K hp).symm u)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

/-- Exact scalar inverse-metric transport on the true inner product-cone region. -/
theorem patchedConeCometric_tubeScalar (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {p : Complement K} (hp : p ∈ puncturedTube K)
    (hr : ‖(tubeInverse K p).2‖ ≤ innerRadius K) {f g : Source → ℝ}
    (hf : MDifferentiableAt sourceModel 𝓘(ℝ, ℝ) f (tubeInverse K p))
    (hg : MDifferentiableAt sourceModel 𝓘(ℝ, ℝ) g (tubeInverse K p)) :
    patchedConeCometric K nu z₀ p (mvfderiv (𝓡 3) (nativeTubeScalar K f) p)
      (mvfderiv (𝓡 3) (nativeTubeScalar K g) p) =
      tubeProductConeCometric K nu (tubeInverse K p)
        (mvfderiv sourceModel f (tubeInverse K p)) (mvfderiv sourceModel g (tubeInverse K p)) := by
  rw [patchedConeCometric_inner_pullback K hnu z₀ hp hr,
    nativeTubeScalar_differential_pullback K hp hf, nativeTubeScalar_differential_pullback K hp hg]

end KnotHolonomy.Dots.Development.SphereIntegration
