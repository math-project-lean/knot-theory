import KnotHolonomy.ProofContracts20261013.AnalyticTarget
import KnotHolonomy.ProofContracts20261013.AnalyticOriginal
import KnotHolonomy.Handoff20261011.ActualTargetBirthFullCohomology
import KnotHolonomy.Handoff20261011.ActualTargetBirthAbelianChamber

/-! Literal scalar/kernel/Hodge carriers and representative-compatible goals.
An arbitrary finite-dimensional vector-space equivalence is not sufficient:
the proposed maps are tied to the actual smooth representative and basepoint. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofContracts20261013.AnalyticReference
open KnotHolonomy.Handoff20261011
open ActualTargetBirthInputs TargetConvention BirthMeridionalDeRham
open BirthOriginalCompactPhysicalCore NativeDegreeZeroL2
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open FlatCorrespondence GaugeGeometry ManifoldConnections SphereIntegration
open RepresentationDeformation
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection
open AnalyticTarget AnalyticOriginal
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

/-- Actual retained flat R_lambda, with the original literal minimal closure. -/
abbrev ReferenceMinimal (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) :=
  minimalHessian (targetRepresentative m) (targetConeIndex_pos m hm) z₀
    (targetReferenceForm m hm lambda.val) (targetReferenceForm_mem_su2 m hm lambda.val)
    (targetReferenceForm_contMDiff m hm lambda.val)

abbrev ReferenceHolonomy (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) :=
  complementFlatHolonomy (targetRepresentative m) (targetReferenceForm m hm lambda.val)
    (targetReferenceForm_mem_su2 m hm lambda.val) (targetReferenceForm_contMDiff m hm lambda.val)
    (targetReferenceForm_flat m hm lambda.val) (targetBasepoint m)

abbrev ReferenceMeridionalSpace (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m) :=
  originalNativeMeridionalDeRham (targetRepresentative m) (targetReferenceForm m hm lambda.val)
    (targetReferenceForm_mem_su2 m hm lambda.val) (targetReferenceForm_contMDiff m hm lambda.val)
    (targetReferenceForm_flat m hm lambda.val)
    (targetBasepoint m) (targetReferencePaths m) (targetBasedMeridian m)

/-- The actual kernel as a submodule of the old H, through its injective domain inclusion. -/
def ReferenceKernelValues (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) : Submodule ℝ (TargetH m) :=
  (ReferenceMinimal m hm z₀ lambda).toFun.ker.map
    (ReferenceMinimal m hm z₀ lambda).domain.subtype

/-- Fixed degree-zero part of that actual kernel. -/
def ReferenceScalarKernel (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) : Submodule ℝ (TargetH m) :=
  ReferenceKernelValues m hm z₀ lambda ⊓
    LinearMap.ker ((nativeDegreeZeroH (targetRepresentative m) (targetConeIndex m : ℝ) -
      ContinuousLinearMap.id ℝ (TargetH m)).toLinearMap)

/-- 05.05: scalar equivalence is pinned by actual smooth parallel sections and
basepoint evaluation after the fixed faithful color conversion. -/
def ReferenceScalarKernelH0Comparison : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle) (lambda : birthTargetResidueInterval m),
    let K := targetRepresentative m
    let nu : ℝ := targetConeIndex m
    let A := targetReferenceForm m hm lambda.val
    let hA := targetReferenceForm_mem_su2 m hm lambda.val
    let hreg := targetReferenceForm_contMDiff m hm lambda.val
    ∃ e : ReferenceScalarKernel m hm z₀ lambda ≃ₗ[ℝ]
      groupCohomology.H0 (adjointRep (ReferenceHolonomy m hm lambda)),
      ∀ u : ReferenceScalarKernel m hm z₀ lambda,
        ∃ σ : ConeSmoothSection K HilbertSU2,
          ∃ hσ : NativeMemL2 K nu z₀ (smoothNativeField K (σ, 0)),
            toH K nu z₀ (smoothNativeField K (σ, 0)) hσ = (u : TargetH m) ∧
            nativeSmoothD0 (hilbertNativeAdjointConnection (𝓡 3) A hA)
              (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) σ = 0 ∧
            (((groupCohomology.H0Iso (adjointRep (ReferenceHolonomy m hm lambda))).toLinearEquiv
              (e u) : su2) = toActual (σ (targetBasepoint m)))

/-- 05.06: literal kernel-to-original-H0/meridional quotient Hodge correspondence.
Both components are identified on the SAME original smooth native representative. -/
def ReferenceOriginalHodge : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle) (lambda : birthTargetResidueInterval m),
    let K := targetRepresentative m
    let nu : ℝ := targetConeIndex m
    let A := targetReferenceForm m hm lambda.val
    let hA := targetReferenceForm_mem_su2 m hm lambda.val
    let hreg := targetReferenceForm_contMDiff m hm lambda.val
    let T := ReferenceMinimal m hm z₀ lambda
    ∃ e : T.toFun.ker ≃ₗ[ℝ]
      (groupCohomology.H0 (adjointRep (ReferenceHolonomy m hm lambda)) ×
        ReferenceMeridionalSpace m hm lambda),
      ∀ u : T.toFun.ker,
        ∃ U : SmoothExtended K,
          ∃ hU : NativeMemL2 K nu z₀ (smoothNativeField K U),
          ∃ B : complementOriginalClosedOneForms K A hA,
            toH K nu z₀ (smoothNativeField K U) hU = ((u : T.domain) : TargetH m) ∧
            (originalPhysicalExtended K B.val).2 = U.2 ∧
            ((e u).2 : ComplementOriginalNativeDeRhamH1 K A hA hreg) =
              (complementOriginalExactOneForms K A hA hreg).mkQ B ∧
            (((groupCohomology.H0Iso (adjointRep (ReferenceHolonomy m hm lambda))).toLinearEquiv
              (e u).1 : su2) = toActual (U.1 (targetBasepoint m)))


end KnotHolonomy.ProofContracts20261013.AnalyticReference
