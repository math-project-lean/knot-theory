import KnotHolonomy.ProofContracts20261013.AnalyticCylinder
import KnotHolonomy.ProofContracts20261013.AnalyticRetainedPath

/-! Public time-weak and weighted graph on the retained-flat path.
The positive two-end weight gives -wprime in BOTH conjugated operators;
the formal adjoint changes the time derivative sign only. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff SchwartzMap InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofContracts20261013.AnalyticRetainedCylinder
open KnotHolonomy.Handoff20261011
open ActualTargetBirthInputs TargetConvention
open KnotHolonomy.Dots.Development
open SingularAnalysis SingularAnalysis.FixedCone SphereIntegration
open AnalyticTarget AnalyticPath AnalyticRetainedPath AnalyticCylinder

def WeightProfile (h : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ h ∧ (∀ t : ℝ, t ≤ -1 → h t = -t) ∧
    (∀ t : ℝ, 1 ≤ t → h t = t) ∧ ∀ t : ℝ, |deriv h t| ≤ 1

/-- w=epsilon*h is the positive two-end exponent; this is its actual derivative. -/
def WeightDerivative (epsilon : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ := epsilon * deriv h t

/-- P_w u = du/dt + T(t)u - wprime*u, in the unchanged actual Y. -/
def WeightedCylinderGraph (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ)
    (epsilon : ℝ) (h : ℝ → ℝ) : Set (TargetY m × TargetY m) :=
  {uw | ∃ v : TargetY m, TimeWeakDerivative m uw.1 v ∧
    ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
      ∃ hu : uw.1 t ∈ (RetainedCutoffMinimal m hm z₀ lambda chi t).domain,
        RetainedCutoffMinimal m hm z₀ lambda chi t ⟨uw.1 t, hu⟩ =
          uw.2 t - v t + WeightDerivative epsilon h t • uw.1 t}

def WeightedCylinderDomain (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ)
    (epsilon : ℝ) (h : ℝ → ℝ) : Set (TargetY m) :=
  {u | ∃ w : TargetY m, (u, w) ∈ WeightedCylinderGraph m hm z₀ lambda chi epsilon h}

/-- Ordinary adjoint relation in unweighted Y after conjugation. -/
def WeightedAdjointGraph (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ)
    (epsilon : ℝ) (h : ℝ → ℝ) : Set (TargetY m × TargetY m) :=
  {vz | ∀ uw ∈ WeightedCylinderGraph m hm z₀ lambda chi epsilon h,
    ⟪uw.2, vz.1⟫_ℝ = ⟪uw.1, vz.2⟫_ℝ}

/-- Candidate literal formal graph -du/dt + T(t)u - wprime*u.
Equality with WeightedAdjointGraph is a theorem obligation. -/
def WeightedFormalAdjointGraph (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ)
    (epsilon : ℝ) (h : ℝ → ℝ) : Set (TargetY m × TargetY m) :=
  {uw | ∃ v : TargetY m, TimeWeakDerivative m uw.1 v ∧
    ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
      ∃ hu : uw.1 t ∈ (RetainedCutoffMinimal m hm z₀ lambda chi t).domain,
        RetainedCutoffMinimal m hm z₀ lambda chi t ⟨uw.1 t, hu⟩ =
          uw.2 t + v t + WeightDerivative epsilon h t • uw.1 t}

def WeightedAdjointIdentification : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle) (lambda : birthTargetResidueInterval m)
    (chi h : ℝ → ℝ) (epsilon : ℝ),
    CutoffConditions chi → WeightProfile h → 0 < epsilon →
      WeightedAdjointGraph m hm z₀ lambda chi epsilon h =
        WeightedFormalAdjointGraph m hm z₀ lambda chi epsilon h

/-- 06.06: construct a densely defined closed actual partial map with EXACT graph.
No arbitrary domain type or asserted graph properties are supplied as inputs. -/
def WeightedClosedRealization : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle) (lambda : birthTargetResidueInterval m)
    (chi h : ℝ → ℝ) (epsilon : ℝ),
    CutoffConditions chi → WeightProfile h → 0 < epsilon →
      ∃ P : LinearPMap (RingHom.id ℝ) (TargetY m) (TargetY m),
        (P.graph : Set (TargetY m × TargetY m)) =
          WeightedCylinderGraph m hm z₀ lambda chi epsilon h ∧
        IsClosed (P.graph : Set (TargetY m × TargetY m)) ∧ Dense (P.domain : Set (TargetY m))

/-- 06.08 pointwise first-order Fredholm goal. Actual small epsilon is an OUTPUT.
The original graph, range, kernel and ordinary adjoint kernel are used verbatim.
Uniform index transport and order comparison are additional, separate outputs. -/
def PointwiseSmallWeightFredholm : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle) (lambda : birthTargetResidueInterval m)
    (chi h : ℝ → ℝ), CutoffConditions chi → WeightProfile h →
      ∃ epsilon₀ : ℝ, 0 < epsilon₀ ∧ ∀ epsilon : ℝ,
        0 < epsilon → epsilon < epsilon₀ →
          ∃ P : LinearPMap (RingHom.id ℝ) (TargetY m) (TargetY m),
            (P.graph : Set (TargetY m × TargetY m)) =
              WeightedCylinderGraph m hm z₀ lambda chi epsilon h ∧
            IsClosed (P.graph : Set (TargetY m × TargetY m)) ∧
            Dense (P.domain : Set (TargetY m)) ∧
            IsClosed (Set.range P) ∧
            FiniteDimensional ℝ P.toFun.ker ∧ FiniteDimensional ℝ P.adjoint.toFun.ker

end KnotHolonomy.ProofContracts20261013.AnalyticRetainedCylinder
