import KnotHolonomy.ProofContracts20261013.ClassicalTaskContracts
import KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
import KnotHolonomy.Handoff20261011.ActualTargetBirthAbelianChamber
import KnotHolonomy.Family.PresentationAbelianization
import Mathlib.Algebra.Algebra.Tower
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Analysis.Complex.Exponential

/-!
Actual classical inputs for tasks 03.05 and 03.06.

The rank-one coefficient system is constructed on the fundamental group of the
literal target complement, using its already proved positive presentation and
its literal exponent homomorphism. No arbitrary Alexander function or assumed
comparison is supplied as a parameter. The actual complement path-groupoid cocycle quotient is also defined, and its
based-group comparison is tied to literal cocycle restriction. Both this and
the determinant/cohomology comparison are unproved OUTPUTS. Subsingleton H1, rather than finrank H1 = 0, retains the
actual vanishing claim without assuming finite dimensionality.

The LT value below uses the same actual positive-push-off Gauss form and the
same exp(4*pi*i*omega) convention. Its all-loop Seifert interpretation is the
explicit 03.03 input. This file does not rename that value an ASD index term:
the full endpoint comparison is an additional output on the actual ASD carrier
and is assembled in the downstream endpoint contract to avoid cyclic imports.
-/
noncomputable section
set_option autoImplicit false

namespace KnotHolonomy.FullContracts20261013.ClassicalRealization
open KnotHolonomy.Handoff20261011
open TargetConvention ActualTargetBirthInputs
open KnotHolonomy.Family KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Interface
open KnotHolonomy.ProofContracts20261013.Classical

/-- The fundamental group of the literal requested target complement, at the
unchanged canonical collar basepoint. -/
abbrev TargetPi1 (m : ℕ) :=
  FundamentalGroup (Complement (targetRepresentative m)) (targetBasepoint m)

/-- The actual positive-meridian-normalized exponent map. The geometric group
isomorphism is the fixed constructed one, not an additional proof input. -/
def targetIntegerHom (m : ℕ) (hm : 2 ≤ m) : TargetPi1 m →* Multiplicative ℤ :=
  (PresentationAbelianization.integerHom m).comp (targetPresentation m hm).toMonoidHom

/-- Integer powers of exactly exp(4*pi*i*omega), written through exponential
addition so that no nonzero-unit choice is hidden in this definition. -/
def spectralIntegerCharacter (omega : ℝ) : Multiplicative ℤ →* ℂ where
  toFun n := Complex.exp (((4 * Real.pi * omega : ℝ) : ℂ) * Complex.I * (n.toAdd : ℂ))
  map_one' := by simp
  map_mul' n k := by
    change Complex.exp ((((4 * Real.pi * omega : ℝ) : ℂ) * Complex.I) *
      ((n.toAdd + k.toAdd : ℤ) : ℂ)) =
      Complex.exp ((((4 * Real.pi * omega : ℝ) : ℂ) * Complex.I) * (n.toAdd : ℂ)) *
      Complex.exp ((((4 * Real.pi * omega : ℝ) : ℂ) * Complex.I) * (k.toAdd : ℂ))
    rw [Int.cast_add, mul_add, Complex.exp_add]

/-- Rank-one monodromy on the actual target group. -/
def targetAlexanderCharacter (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) : TargetPi1 m →* ℂ :=
  (spectralIntegerCharacter omega).comp (targetIntegerHom m hm)

/-- The actual complex one-dimensional local coefficient representation. -/
def targetAlexanderRepresentation (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) :
    Representation ℂ (TargetPi1 m) ℂ :=
  (Algebra.lsmul ℂ ℂ ℂ).toMonoidHom.comp (targetAlexanderCharacter m hm omega)

def targetAlexanderRep (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) : Rep ℂ (TargetPi1 m) :=
  Rep.of (targetAlexanderRepresentation m hm omega)

/-- Native degree-one cohomology of the fixed complex local system on the
actual target fundamental group. This is different from adjoint meridional H1. -/
abbrev TargetAlexanderH1 (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) :=
  groupCohomology.H1 (targetAlexanderRep m hm omega)

/-- The original complement, before choosing a basepoint for its group. -/
abbrev TargetComplement (m : ℕ) := Complement (targetRepresentative m)

/-- One-cochains on ACTUAL endpoint-fixed homotopy classes of paths in the
complement. Their values are in the complex fiber at the terminal endpoint. -/
abbrev TargetLocalOneCochains (m : ℕ) :=
  ∀ x y : TargetComplement m, Path.Homotopic.Quotient x y → ℂ

/-- Parallel transport obtained from the SAME canonical reference paths and
actual based monodromy. No unrelated cover or representation is selected. -/
def targetLocalTransport (m : ℕ) (hm : 2 ≤ m) (omega : ℝ)
    {x y : TargetComplement m} (p : Path.Homotopic.Quotient x y) : ℂ :=
  targetAlexanderCharacter m hm omega
    (((targetReferencePaths m x).trans p).trans (targetReferencePaths m y).symm)

/-- Actual flat local-system functor identities are outputs; later cohomology
use must include these construction identities rather than assume a field. -/
def LocalTransportFunctorGoal : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ),
    (∀ x : TargetComplement m,
      targetLocalTransport m hm omega (Path.Homotopic.Quotient.refl x) = 1) ∧
    (∀ (x y z : TargetComplement m) (p : Path.Homotopic.Quotient x y)
      (q : Path.Homotopic.Quotient y z),
      targetLocalTransport m hm omega (p.trans q) =
        targetLocalTransport m hm omega q * targetLocalTransport m hm omega p)

/-- Degree-one cocycles on the actual path groupoid. Composition order follows
FundamentalGroup.mul_def: g*h traverses h first and then g. -/
def targetLocalCocycles (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) :
    Submodule ℂ (TargetLocalOneCochains m) where
  carrier := {c | ∀ (x y z : TargetComplement m) (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z),
    c x z (p.trans q) = c y z q + targetLocalTransport m hm omega q * c x y p}
  zero_mem' := by
    intro x y z p q
    simp
  add_mem' := by
    intro c d hc hd x y z p q
    change c x z (p.trans q) + d x z (p.trans q) =
      (c y z q + d y z q) + targetLocalTransport m hm omega q * (c x y p + d x y p)
    rw [hc x y z p q, hd x y z p q]
    ring
  smul_mem' := by
    intro a c hc x y z p q
    change a * c x z (p.trans q) =
      a * c y z q + targetLocalTransport m hm omega q * (a * c x y p)
    rw [hc x y z p q]
    ring

/-- The literal local-coefficient coboundary of a section of the fibers. -/
def targetLocalCoboundary (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) :
    (TargetComplement m → ℂ) →ₗ[ℂ] TargetLocalOneCochains m where
  toFun f x y p := f y - targetLocalTransport m hm omega p * f x
  map_add' f g := by
    funext x y p
    change (f y + g y) - targetLocalTransport m hm omega p * (f x + g x) =
      (f y - targetLocalTransport m hm omega p * f x) +
        (g y - targetLocalTransport m hm omega p * g x)
    ring
  map_smul' a f := by
    funext x y p
    change a * f y - targetLocalTransport m hm omega p * (a * f x) =
      a * (f y - targetLocalTransport m hm omega p * f x)
    ring

/-- This elementary complex identity remains an explicit output until proved.
It ensures that the following intersection is the full coboundary image. -/
def LocalCoboundaryClosedGoal : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) (f : TargetComplement m → ℂ),
    targetLocalCoboundary m hm omega f ∈ targetLocalCocycles m hm omega

/-- Coboundaries regarded inside cocycles; construction does not assume the
complex identity as a structure field. LocalCoboundaryClosedGoal supplies it. -/
def targetLocalCoboundaries (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) :
    Submodule ℂ (targetLocalCocycles m hm omega) :=
  (targetLocalCoboundary m hm omega).range.comap (targetLocalCocycles m hm omega).subtype

/-- Actual complement path-groupoid local H1. Its based-loop comparison is
required below with the literal restriction formula, not an arbitrary isomorphism. -/
abbrev TargetComplementLocalH1 (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) :=
  (targetLocalCocycles m hm omega) ⧸ targetLocalCoboundaries m hm omega

/-- The geometric-to-based comparison must agree on every cocycle with actual
restriction to based paths. This prevents a dimension-only or arbitrary equivalence
from serving as the missing topological local-system comparison. -/
def ComplementLocalSystemComparisonGoal : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ),
    ∃ e : TargetComplementLocalH1 m hm omega ≃ₗ[ℂ] TargetAlexanderH1 m hm omega,
      ∀ c : targetLocalCocycles m hm omega,
        ∃ z : groupCohomology.cocycles₁ (targetAlexanderRep m hm omega),
          (∀ gamma : TargetPi1 m,
            z.1 gamma = c.1 (targetBasepoint m) (targetBasepoint m) gamma) ∧
          e ((targetLocalCoboundaries m hm omega).mkQ c) =
            groupCohomology.H1π (targetAlexanderRep m hm omega) z

/-- Actual degree-one local-system vanishing on the whole complement. -/
def ActualComplementLocalSystemVanishingGoal : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    Subsingleton (TargetComplementLocalH1 m hm (x : ℝ))

/-- Exact normalization is an output available from the existing actual
positive presentation; no orientation equality is inserted as a hypothesis. -/
def PositiveMeridianCharacterGoal : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℝ),
    targetAlexanderCharacter m hm omega (targetBasedMeridian m) = spectralUnit omega

/-- The selected determinant must detect the actual local-system obstruction.
This is the direct actual-endpoint route; it avoids inventing a global knot
polynomial or treating a chosen matrix as an invariant without a comparison. -/
def AlexanderLocalSystemComparisonGoal : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    (Subsingleton (TargetAlexanderH1 m hm (x : ℝ)) ↔
      actualSurfaceAlexanderValue m (lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) hm)
        (spectralUnit (x : ℝ)) ≠ 0)

/-- Actual target local-system vanishing, not total adjoint H1 vanishing and
not merely a zero finite-dimensional dimension computed without its premise. -/
def ActualTargetAlexanderNonvanishingGoal : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    Subsingleton (TargetAlexanderH1 m hm (x : ℝ))

/-- The literal actual-target Seifert-form LT value, in the original Fin.rev
basis and positive push-off convention. Geometric realization is task 03.03;
identification with an actual ASD boundary term is a separate output. -/
def TargetLTSignature (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) : ℤ :=
  actualSurfaceLTSignature m (lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) hm)
    (spectralUnit omega)

/-- The numerical expression in the original boundary-index formula, after
unknot LT normalization zero. It is not DEFINED to be any analytic index term. -/
def TargetClassicalBoundaryCorrection (m : ℕ) (hm : 2 ≤ m) (omega : ℝ) : ℤ :=
  0 - TargetLTSignature m hm omega - 1

def ActualTargetLTSignatureGoal : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    TargetLTSignature m hm (x : ℝ) = -2

namespace Task0305
/-- Independent upstream mathematical obligations, with their original exact
public types. No local-system comparison or vanishing is assumed here. -/
def Input : Prop := ActualGaussFourGoal ∧ ActualSeifertPairingGoal

def Output : Prop :=
  AlexanderModelIdentificationGoal ∧ AlexanderInteriorCalculationGoal ∧
    ActualSurfaceAlexanderNonvanishingGoal ∧ PositiveMeridianCharacterGoal ∧
    AlexanderLocalSystemComparisonGoal ∧ ActualTargetAlexanderNonvanishingGoal ∧
    LocalTransportFunctorGoal ∧ LocalCoboundaryClosedGoal ∧
    ComplementLocalSystemComparisonGoal ∧ ActualComplementLocalSystemVanishingGoal

def Contract : Prop := Input → Output
end Task0305

namespace Task0306
/-- The exact same actual Seifert pairing and four entries are supplied.
The whole Alexander task is not a synchronization prerequisite. -/
def Input : Prop := ActualGaussFourGoal ∧ ActualSeifertPairingGoal

/-- Concrete classical half. The full 03.06 output also includes the actual
ASD endpoint comparison, defined by the downstream endpoint contract. -/
def ClassicalOutput : Prop := ActualSurfaceLTSignatureGoal ∧ ActualTargetLTSignatureGoal

def ClassicalContract : Prop := Input → ClassicalOutput
end Task0306

end KnotHolonomy.FullContracts20261013.ClassicalRealization
