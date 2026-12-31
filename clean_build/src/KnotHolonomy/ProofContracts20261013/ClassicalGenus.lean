import KnotHolonomy.ProofContracts20261013.ClassicalGauss
import KnotHolonomy.Handoff20261011.TargetGenusLower
import KnotHolonomy.Handoff20261011.ClassicalGenusComparison
import KnotHolonomy.Handoff20261011.TargetConvention

/-! Task 03.04: the chosen actual-surface ordinary form and the ORIGINAL broad
all-surface genus goals. No neatness, selected surface, or signature theorem is
inserted as an extra input. Definitions below do not prove any of these goals. -/
noncomputable section
set_option autoImplicit false
universe u
namespace KnotHolonomy.ProofContracts20261013.Classical
open KnotHolonomy.Handoff20261011

/-- The matrix comes from actual Gauss homology images, not written entries. -/
def actualSurfaceOrdinaryMatrix (m : ℕ) (hm : 0 < m) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => (actualGaussMatrixZ m hm i j : ℝ) + (actualGaussMatrixZ m hm j i : ℝ)

def actualSurfaceOrdinaryForm (m : ℕ) (hm : 0 < m) : QuadraticForm ℝ (Fin 2 → ℝ) :=
  (actualSurfaceOrdinaryMatrix m hm).toQuadraticForm'

/-- A fixed geometric-surface model; knot invariance is a separate proof duty. -/
def actualSurfaceOrdinarySignature (m : ℕ) (hm : 0 < m) : ℤ :=
  (sigPos (actualSurfaceOrdinaryForm m hm) : ℤ) -
    (sigNeg (actualSurfaceOrdinaryForm m hm) : ℤ)

def ActualSurfaceOrdinarySignatureGoal : Prop :=
  ∀ (m : ℕ) (hm : 0 < m), 2 ≤ m → actualSurfaceOrdinarySignature m hm = -2

/-- Direct full-domain signature bound; it also records the needed bridge from
this chosen geometric surface to every broad slice witness, without inventing
an unimplemented global knotSignature function. -/
def AllSliceSignatureBoundGoal : Prop :=
  ∀ (m : ℕ) (hm : 0 < m), 2 ≤ m →
    ∀ (w : ClassicalGenusComparison.ClassicalSliceWitness.{u} (TargetConvention.targetKnot m))
      (g : ℕ), ClassicalGenusComparison.HasClassicalGenus w.surface.core g →
      |actualSurfaceOrdinarySignature m hm| ≤ 2 * (g : ℤ)

def AllSeifertSignatureBoundGoal : Prop :=
  ∀ (m : ℕ) (hm : 0 < m), 2 ≤ m →
    ∀ (w : ClassicalGenusComparison.ClassicalSeifertWitness.{u} (TargetConvention.targetKnot m))
      (g : ℕ), ClassicalGenusComparison.HasClassicalGenus w.surface.core g →
      |actualSurfaceOrdinarySignature m hm| ≤ 2 * (g : ℤ)

def AllSliceGenusLowerGoal : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
    ∀ (w : ClassicalGenusComparison.ClassicalSliceWitness.{u} (TargetConvention.targetKnot m))
      (g : ℕ), ClassicalGenusComparison.HasClassicalGenus w.surface.core g → 1 ≤ g

def AllSeifertGenusLowerGoal : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
    ∀ (w : ClassicalGenusComparison.ClassicalSeifertWitness.{u} (TargetConvention.targetKnot m))
      (g : ℕ), ClassicalGenusComparison.HasClassicalGenus w.surface.core g → 1 ≤ g

def TargetGenusEqualitiesGoal : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
    ClassicalGenusComparison.classicalSeifertGenus.{u} (TargetConvention.targetKnot m) = (1 : ℕ∞) ∧
    ClassicalGenusComparison.classicalSliceGenus.{u} (TargetConvention.targetKnot m) = (1 : ℕ∞)

end KnotHolonomy.ProofContracts20261013.Classical
