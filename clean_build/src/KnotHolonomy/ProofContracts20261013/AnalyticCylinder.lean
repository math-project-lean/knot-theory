import KnotHolonomy.ProofContracts20261013.AnalyticPath
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! A literal unweighted p=2 time-weak graph on the fixed native Y.
This is not yet the weighted/zero-mode Fredholm realization. Its set graph is
explicit; linearity, derivative uniqueness, closedness and final end conditions
are obligations, not record fields. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff SchwartzMap InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofContracts20261013.AnalyticCylinder
open KnotHolonomy.Handoff20261011
open ActualTargetBirthInputs TargetConvention
open KnotHolonomy.Dots.Development
open SingularAnalysis SingularAnalysis.FixedCone SphereIntegration
open AnalyticTarget AnalyticPath

abbrev TargetY (m : ℕ) := Y (targetRepresentative m) (targetConeIndex m : ℝ)

/-- Weak derivative against actual scalar compact smooth tests and every H vector.
Both functions are the original L2(time;H) classes, tested through Bochner scalars. -/
def TimeWeakDerivative (m : ℕ) (u v : TargetY m) : Prop :=
  ∀ phi : 𝓢(ℝ, ℝ), HasCompactSupport (phi : ℝ → ℝ) →
    ∀ h : TargetH m,
      (∫ t : ℝ, deriv (phi : ℝ → ℝ) t * ⟪u t, h⟫_ℝ) =
        -(∫ t : ℝ, phi t * ⟪v t, h⟫_ℝ)

/-- The actual unweighted graph of d/dt + T(t), before proving graph properties. -/
def UnweightedCylinderGraph (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) :
    Set (TargetY m × TargetY m) :=
  {uw | ∃ v : TargetY m, TimeWeakDerivative m uw.1 v ∧
    ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
      ∃ hu : uw.1 t ∈ (RadialCutoffMinimal m hm z₀ lambda chi t).domain,
        RadialCutoffMinimal m hm z₀ lambda chi t ⟨uw.1 t, hu⟩ = uw.2 t - v t}

/-- The actual first-time weak domain induced by this graph, without renorming Y. -/
def UnweightedCylinderDomain (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) : Set (TargetY m) :=
  {u | ∃ w : TargetY m, (u, w) ∈ UnweightedCylinderGraph m hm z₀ lambda chi}

/-- Ordinary real Hilbert adjoint relation, not an assumed cokernel formula. -/
def UnweightedCylinderAdjointGraph (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) :
    Set (TargetY m × TargetY m) :=
  {vz | ∀ uw ∈ UnweightedCylinderGraph m hm z₀ lambda chi,
    ⟪uw.2, vz.1⟫_ℝ = ⟪uw.1, vz.2⟫_ℝ}

end KnotHolonomy.ProofContracts20261013.AnalyticCylinder
