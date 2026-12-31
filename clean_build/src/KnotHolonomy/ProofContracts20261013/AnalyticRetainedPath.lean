import KnotHolonomy.ProofContracts20261013.AnalyticPath

/-! Public intended path for task024: the SAME retained flat R_lambda and A_lambda.
Raw radial comparison helpers remain separate. This choice does not assert the
honest CS value, preferred-longitude phase or absolute grading normalization. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofContracts20261013.AnalyticRetainedPath
open KnotHolonomy.Handoff20261011
open ActualTargetBirthInputs TargetConvention
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open FixedConeBridge FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection
open AnalyticTarget AnalyticPath

/-- Public path: left A_lambda; right R_lambda=(lambda/a)D.form, same retained D. -/
def RetainedCutoffConnection (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (t : ℝ) :=
  nativeAffineConnection (targetRepresentative m) (RetainedFlatEndpoint m hm lambda)
    (targetFullResidueForm m hm lambda) (1 - chi t)

def RetainedCutoffMinimal (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (t : ℝ) :=
  minimalHessian (targetRepresentative m) (targetConeIndex_pos m hm) z₀
    (RetainedCutoffConnection m hm lambda chi t)
    (nativeAffineConnection_mem_su2 (targetRepresentative m) (RetainedFlatEndpoint m hm lambda)
      (targetFullResidueForm m hm lambda)
      (targetReferenceForm_mem_su2 m hm lambda.val)
      (targetFullResidueForm_mem_su2 m hm lambda) (1 - chi t))
    (nativeAffineConnection_contMDiff (targetRepresentative m) (RetainedFlatEndpoint m hm lambda)
      (targetFullResidueForm m hm lambda)
      (targetReferenceForm_contMDiff m hm lambda.val)
      (targetFullResidueForm_contMDiff m hm lambda) (1 - chi t))

def FullRetainedCoefficientBound : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle) (lambda : birthTargetResidueInterval m),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Complement (targetRepresentative m),
      ‖nativeDifferenceCoefficient (targetRepresentative m)
        (RetainedFlatEndpoint m hm lambda) (targetFullResidueForm m hm lambda)
        (targetReferenceForm_mem_su2 m hm lambda.val)
        (targetFullResidueForm_mem_su2 m hm lambda)
        (targetReferenceForm_contMDiff m hm lambda.val)
        (targetFullResidueForm_contMDiff m hm lambda)
        (targetConeIndex m : ℝ) z₀ x‖ ≤ C

def RetainedPathCommonDomain : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle) (lambda : birthTargetResidueInterval m)
    (chi : ℝ → ℝ) (t : ℝ),
    (RetainedCutoffMinimal m hm z₀ lambda chi t).domain = (BaselineT m hm z₀).domain

/-- Exact fixed-graph realization, uniform time-parameter continuity and birth
contraction. Every operator and estimate is an OUTPUT, not a field of input data. -/
def RetainedPathContinuityAndContraction : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle) (chi : ℝ → ℝ), CutoffConditions chi →
    ∃ F : birthTargetResidueInterval m → ℝ → (BaselineGraph m hm z₀ →L[ℝ] TargetH m),
      (∀ (lambda : birthTargetResidueInterval m) (t : ℝ) (u : BaselineGraph m hm z₀),
        (BaselineGraphValue m hm z₀ u, F lambda t u) ∈
          (RetainedCutoffMinimal m hm z₀ lambda chi t).graph) ∧
      (∀ lambda, ContDiff ℝ 1 (F lambda)) ∧
      (∀ (lambda₀ : birthTargetResidueInterval m) (epsilon : ℝ), 0 < epsilon →
        ∃ delta : ℝ, 0 < delta ∧ ∀ (lambda : birthTargetResidueInterval m),
          |lambda.val - lambda₀.val| < delta →
            ∀ t : ℝ, ‖F lambda t - F lambda₀ t‖ < epsilon) ∧
      (∀ epsilon : ℝ, 0 < epsilon → ∃ delta : ℝ, 0 < delta ∧
        ∀ lambda : birthTargetResidueInterval m,
          |lambda.val - birthTargetLowerResidue m| < delta →
            ∀ t : ℝ, ‖F lambda t - nativeGraphOutput (targetRepresentative m)
              (targetConeIndex_pos m hm) z₀ (targetBaseline m hm).form
              (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth‖ < epsilon)

end KnotHolonomy.ProofContracts20261013.AnalyticRetainedPath
