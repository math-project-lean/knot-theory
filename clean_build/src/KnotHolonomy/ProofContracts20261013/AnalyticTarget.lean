import KnotHolonomy.Handoff20261011.ActualTargetFullFiniteKernel

/-! Public goals on the existing target cone, L2 and literal minimal graph.
These definitions do not prove any goal. No ASD cone identification is made. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofContracts20261013.AnalyticTarget
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open FixedConeBridge KnotHolonomy.Analysis.SU2AngularConnection

abbrev TargetH (m : ℕ) := H (targetRepresentative m) (targetConeIndex m : ℝ)

abbrev BaselineT (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle) :=
  minimalHessian (targetRepresentative m) (targetConeIndex_pos m hm) z₀
    (targetBaseline m hm).form (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth

abbrev BaselineGraph (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle) :=
  NativeGraphDomain (targetRepresentative m) (targetConeIndex_pos m hm) z₀
    (targetBaseline m hm).form (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth

abbrev BaselineGraphValue (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle) :=
  nativeGraphValue (targetRepresentative m) (targetConeIndex_pos m hm) z₀
    (targetBaseline m hm).form (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth

/-- 06.02: the same original graph, actual full minimal graph, operator norm topology.
The family is an output to construct, not an assumed carrier or proof field. -/
def FullGraphContinuity : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle),
    ∃ F : birthTargetResidueInterval m → (BaselineGraph m hm z₀ →L[ℝ] TargetH m),
      (∀ (lambda : birthTargetResidueInterval m) (u : BaselineGraph m hm z₀),
        (BaselineGraphValue m hm z₀ u, F lambda u) ∈
          (targetFullMinimalHessian m hm z₀ lambda).graph) ∧
      Continuous F

/-- 06.04: a genuine uniform bound after a fixed strict lower cutoff.
The norm of u is the original value norm; graph norms are not substituted. -/
def FullUniformGap : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle)
    (lambda₁ : birthTargetResidueInterval m),
    birthTargetLowerResidue m < lambda₁.val →
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (lambda : birthTargetResidueInterval m), lambda₁.val ≤ lambda.val →
        ∀ u : (targetFullMinimalHessian m hm z₀ lambda).domain,
          (∀ v : (targetFullMinimalHessian m hm z₀ lambda).domain,
            targetFullMinimalHessian m hm z₀ lambda v = 0 →
              ⟪(u : TargetH m), (v : TargetH m)⟫_ℝ = 0) →
          δ * ‖(u : TargetH m)‖ ≤ ‖targetFullMinimalHessian m hm z₀ lambda u‖

/-- 05.06 birth part only; a Prop, not a dimension theorem. -/
def BaselineKernelDimensionThree : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle),
    Module.finrank ℝ (BaselineT m hm z₀).toFun.ker = 3

/-- 05.06 full positive part only; the endpoint b is included. -/
def PositiveFullKernelDimensionZero : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m),
    birthTargetLowerResidue m < lambda.val →
      Module.finrank ℝ (targetFullMinimalHessian m hm z₀ lambda).toFun.ker = 0

end KnotHolonomy.ProofContracts20261013.AnalyticTarget
