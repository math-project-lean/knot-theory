import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCoframe

/-! Explicit Hilbert-coordinate realization of actual native real covectors.
Only the new coefficient target is Euclidean; the inherited native covector
operator norm and all shared instances stay unchanged. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Metric Manifold
open scoped Matrix Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

/-- Genuine Euclidean L2 coordinate target of the constructed orthonormal coframe. -/
def patchedConeCovectorL2Coordinates (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) (a : TangentSpace (𝓡 3) p →L[ℝ] ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i => a (patchedConeFrame K nu z₀ p i))

theorem patchedConeCovectorL2Coordinates_inner (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (a b : TangentSpace (𝓡 3) p →L[ℝ] ℝ) :
    ⟪patchedConeCovectorL2Coordinates K nu z₀ p a,
      patchedConeCovectorL2Coordinates K nu z₀ p b⟫_ℝ = patchedConeCometric K nu z₀ p a b := by
  rw [patchedConeCometric_eq_frame_sum K hnu]
  simp [patchedConeCovectorL2Coordinates, PiLp.inner_apply, mul_comm]

theorem patchedConeCovectorL2Coordinates_norm_sq (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (a : TangentSpace (𝓡 3) p →L[ℝ] ℝ) :
    ‖patchedConeCovectorL2Coordinates K nu z₀ p a‖ ^ 2 = patchedConeCometric K nu z₀ p a a := by
  rw [← real_inner_self_eq_norm_sq, patchedConeCovectorL2Coordinates_inner K hnu]

/-- Different implementation anchors give the same genuine pointwise norm.
This is a metric-coordinate fact, not an analytic-domain or invariant independence claim. -/
theorem patchedConeCovectorL2Coordinates_norm_sq_anchor_independent (K : Representative)
    {nu : ℝ} (hnu : nu ≠ 0) (z₀ z₁ : Circle) (p : Complement K)
    (a : TangentSpace (𝓡 3) p →L[ℝ] ℝ) :
    ‖patchedConeCovectorL2Coordinates K nu z₀ p a‖ ^ 2 =
      ‖patchedConeCovectorL2Coordinates K nu z₁ p a‖ ^ 2 := by
  rw [patchedConeCovectorL2Coordinates_norm_sq K hnu, patchedConeCovectorL2Coordinates_norm_sq K hnu,
    patchedConeCometric_anchor_independent K hnu z₀ z₁ p a a]

end KnotHolonomy.Dots.Development.SphereIntegration
