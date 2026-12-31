import KnotHolonomy.ProofContracts20261013.AnalyticRetainedCylinder
import KnotHolonomy.ProofContracts20261013.AnalyticReference

/-! Actual first-order graph index, not an arbitrarily named instanton grade.
Final honest ASD grading identification belongs to the shared cone/lift bridge. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofContracts20261013.AnalyticIndex
open KnotHolonomy.Handoff20261011
open ActualTargetBirthInputs TargetConvention
open KnotHolonomy.Dots.Development
open SingularAnalysis SingularAnalysis.FixedCone SphereIntegration
open AnalyticTarget AnalyticPath AnalyticCylinder AnalyticRetainedPath AnalyticRetainedCylinder
open AnalyticReference

/-- The actual unbounded operator kernel minus the ordinary adjoint kernel. -/
def PartialMapIndex (m : ℕ)
    (P : LinearPMap (RingHom.id ℝ) (TargetY m) (TargetY m)) : ℤ :=
  (Module.finrank ℝ P.toFun.ker : ℤ) - (Module.finrank ℝ P.adjoint.toFun.ker : ℤ)

/-- 06.04 second endpoint: the same interval gap for the retained flat R_lambda.
It is not supplied by the full nonabelian endpoint's gap. -/
def RetainedReferenceUniformGap : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle) (lambda₁ : birthTargetResidueInterval m),
    birthTargetLowerResidue m < lambda₁.val →
    ∃ δ : ℝ, 0 < δ ∧ ∀ lambda : birthTargetResidueInterval m,
      lambda₁.val ≤ lambda.val → ∀ u : (ReferenceMinimal m hm z₀ lambda).domain,
        (∀ v : (ReferenceMinimal m hm z₀ lambda).domain,
          ReferenceMinimal m hm z₀ lambda v = 0 →
            ⟪(u : TargetH m), (v : TargetH m)⟫_ℝ = 0) →
        δ * ‖(u : TargetH m)‖ ≤ ‖ReferenceMinimal m hm z₀ lambda u‖

/-- The actual graph realization and finite-dimensional/closed-range obligations
are a concrete output predicate, never an assumed structure field. -/
def RealizesWeightedFredholm (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) (chi h : ℝ → ℝ) (epsilon : ℝ)
    (P : LinearPMap (RingHom.id ℝ) (TargetY m) (TargetY m)) : Prop :=
  (P.graph : Set (TargetY m × TargetY m)) =
      WeightedCylinderGraph m hm z₀ lambda chi epsilon h ∧
    IsClosed (P.graph : Set (TargetY m × TargetY m)) ∧
    Dense (P.domain : Set (TargetY m)) ∧ IsClosed (Set.range P) ∧
    FiniteDimensional ℝ P.toFun.ker ∧ FiniteDimensional ℝ P.adjoint.toFun.ker

/-- 06.08: one small positive weight and one actual index on a strict chamber.
Both endpoint uniform gaps must be supplied. No crossing of birth is asserted. -/
def UniformChamberFredholmIndex : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle) (lambda₁ : birthTargetResidueInterval m)
    (chi h : ℝ → ℝ),
    birthTargetLowerResidue m < lambda₁.val → CutoffConditions chi → WeightProfile h →
      ∃ epsilon₀ : ℝ, 0 < epsilon₀ ∧ ∀ epsilon : ℝ,
        0 < epsilon → epsilon < epsilon₀ → ∃ index : ℤ,
          ∀ lambda : birthTargetResidueInterval m, lambda₁.val ≤ lambda.val →
            ∃ P : LinearPMap (RingHom.id ℝ) (TargetY m) (TargetY m),
              RealizesWeightedFredholm m hm z₀ lambda chi h epsilon P ∧
              PartialMapIndex m P = index

/-- 06.09 first-order numerical output: the actual constructed weighted cylinder
has index in [-3,3]. This goal includes its realization, not a vacuous forall-P.
Calling this integer the honest instanton grade requires 09.01 and the same lift. -/
def ActualFirstOrderIndexBound : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle) (lambda : birthTargetResidueInterval m)
    (chi h : ℝ → ℝ),
    birthTargetLowerResidue m < lambda.val → CutoffConditions chi → WeightProfile h →
      ∃ epsilon₀ : ℝ, 0 < epsilon₀ ∧ ∀ epsilon : ℝ,
        0 < epsilon → epsilon < epsilon₀ →
          ∃ P : LinearPMap (RingHom.id ℝ) (TargetY m) (TargetY m),
            RealizesWeightedFredholm m hm z₀ lambda chi h epsilon P ∧
            -3 ≤ PartialMapIndex m P ∧ PartialMapIndex m P ≤ 3

end KnotHolonomy.ProofContracts20261013.AnalyticIndex
