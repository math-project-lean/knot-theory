import KnotHolonomy.Dots.Development.ReferenceConnection.RadialComplement
import KnotHolonomy.Dots.Development.SmoothTorusDescent.Transport

/-! Existing normalized parallel transport solves the actual global reference
form along the genuine small-radius curves in the actual knot complement.
Both the path tangent and connection pullback use actual manifold derivatives. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Function Filter Set Topology Manifold

namespace KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.SmoothTorusDescent

/-- An actual curve in the fixed complement at a fixed small normal radius. -/
def radialLiftedCurve (K : Representative) (r : ℝ) (hr : 0 < r) (hrR : r < tubeRadius K)
    (γ : ℝ → Plane) : ℝ → Complement K :=
  radialTubePoint K r hr hrR ∘ (planeToTorus ∘ γ)

theorem radialLiftedCurve_contMDiff (K : Representative) (r : ℝ)
    (hr : 0 < r) (hrR : r < tubeRadius K) (γ : ℝ → Plane) (hγ : ContDiff ℝ ∞ γ) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (radialLiftedCurve K r hr hrR γ) :=
  (radialTubePoint_contMDiff K r hr hrR).comp (planeToTorus_contMDiff.comp hγ.contMDiff)

/-- The tangent of the actual complement curve is the true derivative of the radial torus map. -/
theorem radialLiftedCurve_mfderiv (K : Representative) (r : ℝ)
    (hr : 0 < r) (hrR : r < tubeRadius K) (γ : ℝ → Plane) {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (radialLiftedCurve K r hr hrR γ) t =
      (mfderiv torusModel (𝓡 3) (radialTubePoint K r hr hrR) (planeToTorus (γ t))).comp
        (mfderiv 𝓘(ℝ, ℝ) torusModel (planeToTorus ∘ γ) t) := by
  have hp := ((planeToTorus_contMDiff (γ t)).mdifferentiableAt (by simp)).comp t hγ.mdifferentiableAt
  exact mfderiv_comp t
    ((radialTubePoint_contMDiff K r hr hrR (planeToTorus (γ t))).mdifferentiableAt (by simp)) hp

/-- Exact evaluation of the global reference on actual near-tube path tangents. -/
theorem referenceConnection_radialLiftedCurve (K : Representative) (omega r : ℝ)
    (hr : 0 < r) (hrR : r < tubeRadius K) (hinner : r ≤ innerRadius K)
    (γ : ℝ → Plane) {t : ℝ} (hγ : DifferentiableAt ℝ γ t)
    (u : TangentSpace 𝓘(ℝ, ℝ) t) :
    referenceConnection K omega (radialLiftedCurve K r hr hrR γ t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (radialLiftedCurve K r hr hrR γ) t u) =
        torusConnection omega 0 (planeToTorus (γ t))
          (mfderiv 𝓘(ℝ, ℝ) torusModel (planeToTorus ∘ γ) t u) := by
  rw [radialLiftedCurve_mfderiv K r hr hrR γ hγ]
  exact congrArg (fun L => L (mfderiv 𝓘(ℝ, ℝ) torusModel (planeToTorus ∘ γ) t u))
    (referenceConnection_radialPullback K omega r hr hrR hinner (planeToTorus (γ t)))

/-- The frozen actual normalized transport solves the genuine reference-form ODE
on these curves in the actual open knot complement. -/
theorem normalizedTransport_reference_parallel_equation (K : Representative) (omega r : ℝ)
    (hr : 0 < r) (hrR : r < tubeRadius K) (hinner : r ≤ innerRadius K)
    (γ : ℝ → Plane) (hγ : Differentiable ℝ γ) (t₀ t : ℝ) :
    deriv (fun s => (normalizedTransport omega 0 (γ t₀) (γ s) : Matrix2)) t +
      referenceConnection K omega (radialLiftedCurve K r hr hrR γ t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (radialLiftedCurve K r hr hrR γ) t
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)) *
        (normalizedTransport omega 0 (γ t₀) (γ t) : Matrix2) = 0 := by
  rw [referenceConnection_radialLiftedCurve K omega r hr hrR hinner γ (hγ t)]
  exact normalizedTransport_torus_parallel_equation omega 0 γ hγ t₀ t

/-- Actual identity-initial uniqueness for the reference-form ODE along these complement curves. -/
theorem normalizedTransport_reference_unique_solution (K : Representative) (omega r : ℝ)
    (hr : 0 < r) (hrR : r < tubeRadius K) (hinner : r ≤ innerRadius K)
    (γ : ℝ → Plane) (U : ℝ → Matrix2) (hγ : Differentiable ℝ γ) (hU : Differentiable ℝ U)
    (hODE : ∀ t : ℝ, deriv U t +
      referenceConnection K omega (radialLiftedCurve K r hr hrR γ t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (radialLiftedCurve K r hr hrR γ) t
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1)) * U t = 0)
    (t₀ : ℝ) (hinit : U t₀ = 1) (t : ℝ) :
    U t = (normalizedTransport omega 0 (γ t₀) (γ t) : Matrix2) := by
  apply normalizedTransport_torus_unique_solution omega 0 γ U hγ hU _ t₀ hinit t
  intro s
  have hs := hODE s
  rw [referenceConnection_radialLiftedCurve K omega r hr hrR hinner γ (hγ s)] at hs
  exact hs

end KnotHolonomy.Dots.Development.ReferenceConnection
