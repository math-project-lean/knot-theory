import KnotHolonomy.ProofContracts20261013.AnalyticTarget
import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeCutoffGraphFamily

/-! Literal radial and retained-flat endpoints are distinct definitions.
This fixes a real connection path given the same cutoff function. It does not
construct the honest CS lift or identify its grading normalization. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofContracts20261013.AnalyticPath
open KnotHolonomy.Handoff20261011
open ActualTargetBirthInputs TargetConvention
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open FixedConeBridge FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection
open AnalyticTarget

abbrev RadialEndpoint (m : ℕ) (lambda : birthTargetResidueInterval m) :=
  referenceConnection (targetRepresentative m) lambda.val

abbrev RetainedFlatEndpoint (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) := targetReferenceForm m hm lambda.val

/-- A fixed cutoff is shared as the same function across all consumers.
The condition is data needed to prove the endpoint formula, not an analytic result. -/
def CutoffConditions (chi : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 chi ∧
    (∀ t : ℝ, t ≤ -1 → chi t = 0) ∧
    (∀ t : ℝ, 1 ≤ t → chi t = 1)

/-- Left endpoint A_lambda, right endpoint Theta_lambda. R_lambda is NOT substituted. -/
def RadialCutoffConnection (m : ℕ) (hm : 2 ≤ m)
    (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (t : ℝ) :=
  nativeAffineConnection (targetRepresentative m) (RadialEndpoint m lambda)
    (targetFullResidueForm m hm lambda) (1 - chi t)

/-- The ORIGINAL minimal closure on the same actual Hilbert space for each time. -/
def RadialCutoffMinimal (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (t : ℝ) :=
  minimalHessian (targetRepresentative m) (targetConeIndex_pos m hm) z₀
    (RadialCutoffConnection m hm lambda chi t)
    (nativeAffineConnection_mem_su2 (targetRepresentative m) (RadialEndpoint m lambda)
      (targetFullResidueForm m hm lambda)
      (referenceConnection_mem_su2 (targetRepresentative m) lambda.val)
      (targetFullResidueForm_mem_su2 m hm lambda) (1 - chi t))
    (nativeAffineConnection_contMDiff (targetRepresentative m) (RadialEndpoint m lambda)
      (targetFullResidueForm m hm lambda)
      (referenceConnection_contMDiff (targetRepresentative m) lambda.val)
      (targetFullResidueForm_contMDiff m hm lambda) (1 - chi t))

/-- 06.05 actual endpoint coefficient bound is an OUTPUT on retained full beta. -/
def FullRadialCoefficientBound : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle) (lambda : birthTargetResidueInterval m),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Complement (targetRepresentative m),
      ‖nativeDifferenceCoefficient (targetRepresentative m)
        (RadialEndpoint m lambda) (targetFullResidueForm m hm lambda)
        (referenceConnection_mem_su2 (targetRepresentative m) lambda.val)
        (targetFullResidueForm_mem_su2 m hm lambda)
        (referenceConnection_contMDiff (targetRepresentative m) lambda.val)
        (targetFullResidueForm_contMDiff m hm lambda)
        (targetConeIndex m : ℝ) z₀ x‖ ≤ C

/-- Actual common-domain identification of this exact connection path. -/
def RadialPathCommonDomain : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle) (lambda : birthTargetResidueInterval m)
    (chi : ℝ → ℝ) (t : ℝ),
    (RadialCutoffMinimal m hm z₀ lambda chi t).domain = (BaselineT m hm z₀).domain

end KnotHolonomy.ProofContracts20261013.AnalyticPath
