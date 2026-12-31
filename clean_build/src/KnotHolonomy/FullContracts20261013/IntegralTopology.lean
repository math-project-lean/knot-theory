import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Integral
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Relative
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalBlowupBoundary

/-!
Exact homology subcontracts of task 07.04. These are goals, not proofs.
These goals use the already constructed quotient GlobalBlowup d, its actual
intrinsic boundary, and Mathlib-based integral singular chains. No result is
assumed as a structure field. The H2 rank statement does not identify the actual
exceptional fundamental classes as a basis; that additional goal still needs
its actual class and intersection-pairing declarations.
-/

noncomputable section
open Manifold
open scoped Topology ContDiff Manifold
set_option autoImplicit false

namespace KnotHolonomy.FullContracts20261013.IntegralTopology
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open DifferentialGeometry.Topology

/-- Actual first integral singular homology of each already fixed blow-up vanishes. -/
def H1ZeroGoal : Prop :=
  ∀ (K : Representative) (d : ImmersedDisk K),
    Subsingleton (integralSingularHomology 1 (GlobalBlowup d))

/-- Actual second integral singular homology has the double-point-indexed free rank.
The equivalence here is not yet constrained to send actual exceptional classes
to coordinate vectors. That stronger basis-identification obligation is separate. -/
def H2FreeRankGoal : Prop :=
  ∀ (K : Representative) (d : ImmersedDisk K),
    Nonempty ((integralSingularHomology 2 (GlobalBlowup d)) ≃ₗ[ℤ]
      (ActualDoublePoint d → ℤ))

/-- First homology of the literal intrinsic boundary subtype vanishes. -/
def BoundaryH1ZeroGoal : Prop :=
  ∀ (K : Representative) (d : ImmersedDisk K),
    Subsingleton (integralSingularHomology 1 ((𝓡∂ 4).boundary (GlobalBlowup d)))

/-- Second homology of that same boundary subtype vanishes. -/
def BoundaryH2ZeroGoal : Prop :=
  ∀ (K : Representative) (d : ImmersedDisk K),
    Subsingleton (integralSingularHomology 2 ((𝓡∂ 4).boundary (GlobalBlowup d)))

/-- The actual map induced by the singular-chain quotient is bijective in degree two. -/
def AbsoluteToRelativeH2BijectiveGoal : Prop :=
  ∀ (K : Representative) (d : ImmersedDisk K),
    Function.Bijective
      (integralAbsoluteToRelative 2 ((𝓡∂ 4).boundary (GlobalBlowup d)))

/-- Only the stated homology subgoals, not the full blow-up-pair task. -/
def BasicIntegralHomologyGoal : Prop :=
  H1ZeroGoal ∧ H2FreeRankGoal ∧ BoundaryH1ZeroGoal ∧ BoundaryH2ZeroGoal ∧
    AbsoluteToRelativeH2BijectiveGoal

end KnotHolonomy.FullContracts20261013.IntegralTopology
