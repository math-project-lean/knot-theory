import KnotHolonomy.Handoff20261011.ActualTargetFullDomain
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeGraphDomain

/-!
Shared genuine spatial carriers at an explicitly selected cone integer.
These declarations keep the same actual target family, patched-cone measure,
minimal compact closure and ordinary adjoint. They do not identify this integer
with targetConeIndex, supply Hodge/Fredholm results at a new cone, or assert the
higher-order/ASD threshold theorems. KnownConeConstraints is only arithmetic.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofContracts20261013.ConeSpatial
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open FlatCorrespondence SingularAnalysis SingularAnalysis.FixedCone
open SU2HilbertTrace SU2OneForm FixedConeBridge FixedConeFamilyBridge
open KnotHolonomy.Analysis.SU2AngularConnection

/-- The existing literal native L2 with the explicitly selected cone measure. -/
abbrev HilbertAt (m nu : ℕ) := H (targetRepresentative m) (nu : ℝ)

/-- Same selected full connection, at a specified cone; no change of gauge. -/
def MinimalAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ))
    (z₀ : Circle) (lambda : birthTargetResidueInterval m) :
    LinearPMap (RingHom.id ℝ) (HilbertAt m nu) (HilbertAt m nu) :=
  minimalHessian (targetRepresentative m) hnu z₀
    (targetFullResidueForm m hm lambda)
    (targetFullResidueForm_mem_su2 m hm lambda)
    (targetFullResidueForm_contMDiff m hm lambda)

/-- Ordinary maximal adjoint realization on that identical native carrier. -/
def MaximalAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ))
    (z₀ : Circle) (lambda : birthTargetResidueInterval m) :
    LinearPMap (RingHom.id ℝ) (HilbertAt m nu) (HilbertAt m nu) :=
  maximalHessian (targetRepresentative m) hnu z₀
    (targetFullResidueForm m hm lambda)
    (targetFullResidueForm_mem_su2 m hm lambda)
    (targetFullResidueForm_contMDiff m hm lambda)

/-- Closed native graph with its existing maximum graph norm. -/
abbrev GraphAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ))
    (z₀ : Circle) (lambda : birthTargetResidueInterval m) :=
  NativeGraphDomain (targetRepresentative m) hnu z₀
    (targetFullResidueForm m hm lambda)
    (targetFullResidueForm_mem_su2 m hm lambda)
    (targetFullResidueForm_contMDiff m hm lambda)

/-- A genuine theorem obligation, not a field used to define the operator. -/
def MinMaxGoalAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ))
    (z₀ : Circle) : Prop :=
  ∀ lambda : birthTargetResidueInterval m,
    MaximalAt m hm nu hnu z₀ lambda = MinimalAt m hm nu hnu z₀ lambda

/-- Literal domains in the same native Hilbert space, with nu held fixed. -/
def CommonDomainGoalAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ))
    (z₀ : Circle) : Prop :=
  ∀ lambda mu : birthTargetResidueInterval m,
    (MinimalAt m hm nu hnu z₀ lambda).domain =
      (MinimalAt m hm nu hnu z₀ mu).domain

/-- Necessary explicitly defined numerical constraints only. Higher-order
literature bounds and singular-ASD applicability are separate obligations. -/
def KnownConeConstraints (m : ℕ) (omega : ℚ) (k nu : ℕ) : Prop :=
  3 ≤ k ∧ 0 < nu ∧ omega.den ∣ nu ∧
  max (1 / (birthTargetUpperResidue m - birthTargetLowerResidue m))
    (1 / boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)) <
      (nu : ℝ) ∧
  (k : ℝ) + 3 < (nu : ℝ) *
    boundaryGap (birthTargetLowerResidue m) (birthTargetUpperResidue m)

end KnotHolonomy.ProofContracts20261013.ConeSpatial
