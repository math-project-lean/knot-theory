import KnotHolonomy.ProofContracts20261013.AnalyticRetainedCylinder

/-! Exact H1(time;H) intersection L2(time;D) described by its two actual weak
outputs. This fixes the carrier relation before proving the closed-submodule
and norm-equivalence construction. No arbitrary Banach space is a parameter. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofContracts20261013.AnalyticCylinderDomain
open KnotHolonomy.Handoff20261011
open ActualTargetBirthInputs TargetConvention
open KnotHolonomy.Dots.Development
open SingularAnalysis SingularAnalysis.FixedCone SphereIntegration
open AnalyticTarget AnalyticPath AnalyticCylinder AnalyticRetainedCylinder

/-- Actual value, actual weak time derivative, actual baseline spatial output. -/
def FirstCylinderJetRelation (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle)
    (u dt spatial : TargetY m) : Prop :=
  TimeWeakDerivative m u dt ∧ ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
    (u t, spatial t) ∈ (BaselineT m hm z₀).graph

def FirstCylinderJetSet (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle) :
    Set (TargetY m × TargetY m × TargetY m) :=
  {u | FirstCylinderJetRelation m hm z₀ u.1 u.2.1 u.2.2}

def FirstCylinderDomain (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle) : Set (TargetY m) :=
  {u | ∃ dt spatial : TargetY m, FirstCylinderJetRelation m hm z₀ u dt spatial}

/-- Closedness/linearity and the complete inherited maximum norm are outputs. -/
def FirstCylinderClosedJet : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle),
    ∃ J : ClosedSubmodule ℝ (TargetY m × TargetY m × TargetY m),
      (J : Set (TargetY m × TargetY m × TargetY m)) = FirstCylinderJetSet m hm z₀

/-- 06.06 actual first domain and graph-norm equivalence for the retained path.
The time/spatial controls are proved from the weighted output plus value, and
conversely. The literal relation uses the already fixed original baseline. -/
def WeightedFirstDomainIdentification : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle) (lambda : birthTargetResidueInterval m)
    (chi h : ℝ → ℝ) (epsilon : ℝ),
    CutoffConditions chi → WeightProfile h → 0 < epsilon →
      WeightedCylinderDomain m hm z₀ lambda chi epsilon h = FirstCylinderDomain m hm z₀ ∧
      ∃ C : ℝ, 0 < C ∧ ∀ u dt spatial w : TargetY m,
        FirstCylinderJetRelation m hm z₀ u dt spatial →
        (u, w) ∈ WeightedCylinderGraph m hm z₀ lambda chi epsilon h →
          max ‖u‖ (max ‖dt‖ ‖spatial‖) ≤ C * max ‖u‖ ‖w‖ ∧
          max ‖u‖ ‖w‖ ≤ C * max ‖u‖ (max ‖dt‖ ‖spatial‖)

end KnotHolonomy.ProofContracts20261013.AnalyticCylinderDomain
