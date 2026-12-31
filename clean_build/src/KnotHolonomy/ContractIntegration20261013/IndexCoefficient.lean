import KnotHolonomy.ProofContracts20261013.AnalyticRetainedPath

/-!
06.02 full output contract on the unchanged actual retained family.
The coefficient is the regular A_lambda-R_lambda difference in the original
patched-cone norm. All bound/modulus/continuity statements are outputs to prove.
No estimate, honest lift, cylinder theorem or ASD admissibility is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractIntegration20261013.IndexCoefficient
open KnotHolonomy.Handoff20261011
open ActualTargetBirthInputs TargetConvention
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open FixedConeBridge FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ProofContracts20261013
open AnalyticTarget AnalyticPath AnalyticRetainedPath

/-- The actual regular difference coefficient on the retained R_lambda endpoint. -/
def RetainedDifferenceCoefficient (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) :=
  nativeDifferenceCoefficient (targetRepresentative m)
    (RetainedFlatEndpoint m hm lambda) (targetFullResidueForm m hm lambda)
    (targetReferenceForm_mem_su2 m hm lambda.val)
    (targetFullResidueForm_mem_su2 m hm lambda)
    (targetReferenceForm_contMDiff m hm lambda.val)
    (targetFullResidueForm_contMDiff m hm lambda)
    (targetConeIndex m : ℝ) z₀

/-- One actual coefficient bound for the entire original closed interval. -/
def FullRetainedCoefficientUniformBound : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lambda : birthTargetResidueInterval m,
      ∀ᵐ x ∂patchedConeMeasure (targetRepresentative m) (targetConeIndex m : ℝ),
        ‖RetainedDifferenceCoefficient m hm z₀ lambda x‖ ≤ C

/-- Uniform actual coefficient modulus in the unchanged spatial cone measure. -/
def FullRetainedCoefficientUniformModulus : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle),
    ∀ epsilon : ℝ, 0 < epsilon → ∃ delta : ℝ, 0 < delta ∧
      ∀ lambda mu : birthTargetResidueInterval m,
        |mu.val - lambda.val| < delta →
          ∀ᵐ x ∂patchedConeMeasure (targetRepresentative m) (targetConeIndex m : ℝ),
            ‖RetainedDifferenceCoefficient m hm z₀ mu x -
              RetainedDifferenceCoefficient m hm z₀ lambda x‖ ≤ epsilon

/-- 06.02 output; the existing graph-only contract remains an unchanged subcontract. -/
def Output : Prop := FullGraphContinuity ∧
  FullRetainedCoefficientUniformBound ∧ FullRetainedCoefficientUniformModulus

/-- Empty list of unfinished supplier assumptions. This definition is not a proof. -/
def Contract : Prop := Output

end KnotHolonomy.ContractIntegration20261013.IndexCoefficient
