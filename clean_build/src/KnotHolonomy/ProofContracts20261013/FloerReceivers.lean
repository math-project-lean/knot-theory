import KnotHolonomy.Dots.FamilyInterface
import KnotHolonomy.Dots.FamilyReceiver
import KnotHolonomy.Geometry.IntrinsicImmersedDisk
import KnotHolonomy.Handoff20261011.TargetConvention
import KnotHolonomy.ProofContracts20261013.GeometryOriginalInvariants
import KnotHolonomy.ProofContracts20261013.GeometryUpper

/-!
Exact target-family receiver propositions and conditional integration goals.
`GammaOne` is explicitly quantified: this file does NOT construct actual Gamma,
count-built E, honest action/grade, critical configurations or ASD moduli.
Each supplier proposition remains a separate proof obligation. No upstream
supplier is an axiom, typeclass field or hidden assumption of the final theorem.
-/
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ProofContracts20261013.FloerReceivers
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Interface
open KnotHolonomy.Dots.FamilyInterface
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.IntrinsicImmersedDisk
open KnotHolonomy.Handoff20261011.TargetConvention

/-- 08.06 receiver only; actual realization belongs to 08.03/08.05. -/
def WorkingDiskCost (Γ : GammaOne) : Prop := FamilyDiskCost targetKnot Γ

/-- 09.02 exact original target, representatives and spectral domain. -/
def AllProperDiskCost (Γ : GammaOne) : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (K : Representative), mk K = targetKnot m →
    ∀ d : IntrinsicProperImmersedDisk K,
      ∀ x : ParameterInterval m, x ∈ spectralParameters m →
        Γ (targetKnot m) (parameterHolonomy m hm x) ≤
          ENNReal.ofReal (8 * (intrinsicPositiveDoublePointCount d : ℝ) * (x : ℝ) ^ 2)

/-- 09.03 independent pre-identification window for the SAME Γ. -/
def FiniteWindow (Γ : GammaOne) : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    Γ (targetKnot m) (parameterHolonomy m hm x) ≠ ⊤ ∧
    0 ≤ (Γ (targetKnot m) (parameterHolonomy m hm x)).toReal ∧
    (Γ (targetKnot m) (parameterHolonomy m hm x)).toReal ≤
      8 * (m : ℝ) * (x : ℝ) ^ 2

/-- A scalar indexed family, NOT an actual Floer grade by definition. -/
abbrev GradeFamily := ∀ (m : ℕ), 2 ≤ m → ParameterInterval m → ℤ

/-- Actual same-honest grade must be supplied separately with this scalar bound. -/
def GradeBounds (g : GradeFamily) : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    -3 ≤ g m hm x ∧ g m hm x ≤ 3

/-- The exact fixed numerical action bound required for scalar selection. -/
def ActionBounds : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    0 ≤ (KnotHolonomy.concretePhaseModel m hm).action x ∧
    (KnotHolonomy.concretePhaseModel m hm).action x ≤ 4 * (x : ℝ)

/-- 09.05 pointwise quantifier order; neither uniform ell nor Γ continuity is assumed. -/
def PointwiseCoset (Γ : GammaOne) (g : GradeFamily) : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∃ ell j : ℤ, g m hm x = 1 + 4 * ell ∧
      (Γ (targetKnot m) (parameterHolonomy m hm x)).toReal =
        (KnotHolonomy.concretePhaseModel m hm).action x - (ell : ℝ) +
          (j : ℝ) * (2 * (x : ℝ) - 1 / 2)

/-- 09.06 equality at precisely the frozen rational strict-interior parameters. -/
def ActionEquals (Γ : GammaOne) : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    (Γ (targetKnot m) (parameterHolonomy m hm x)).toReal =
      (KnotHolonomy.concretePhaseModel m hm).action x

/-- 09.06 retains the SAME supplied grade and eliminates every compatible integer pair. -/
def ScalarSelectionResult (Γ : GammaOne) (g : GradeFamily) : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    g m hm x = 1 ∧
    (Γ (targetKnot m) (parameterHolonomy m hm x)).toReal =
      (KnotHolonomy.concretePhaseModel m hm).action x ∧
    ∀ ell j : ℤ,
      g m hm x = 1 + 4 * ell →
      (Γ (targetKnot m) (parameterHolonomy m hm x)).toReal =
        (KnotHolonomy.concretePhaseModel m hm).action x - (ell : ℝ) +
          (j : ℝ) * (2 * (x : ℝ) - 1 / 2) →
      ell = 0 ∧ j = 0

/-- A logical projection only; it does not prove the scalar selection result. -/
theorem scalarSelectionResult_actionEquals
    {Γ : GammaOne} {g : GradeFamily} (h : ScalarSelectionResult Γ g) :
    ActionEquals Γ :=
  fun m hm x hx => (h m hm x hx).2.1

/-- 09.07 original all-proper conclusion; no bound on negative points. -/
def AllProperLowerGoal : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (K : Representative), mk K = targetKnot m →
    ∀ d : IntrinsicProperImmersedDisk K,
      Nat.ceil ((m : ℝ) / 87) ≤ intrinsicPositiveDoublePointCount d

/-- 09.02 conditional adapter; proving it does not prove either supplier. -/
def WorkingToProperGoal : Prop :=
  ∀ Γ : GammaOne,
    KnotHolonomy.ProofContracts20261013.GeometryOriginalInvariants.AllProperDomainGoal →
    WorkingDiskCost Γ → AllProperDiskCost Γ

/-- 09.03 conditional adapter independent of action/grade/coset/proper normalization. -/
def WorkingToFiniteGoal : Prop :=
  ∀ Γ : GammaOne,
    KnotHolonomy.ProofContracts20261013.GeometryUpper.TargetUpperDiskGoal →
    WorkingDiskCost Γ → FiniteWindow Γ

/-- 09.06 actual identities must supply these propositions before final use. -/
def ScalarSelectionConsumerGoal : Prop :=
  ∀ (Γ : GammaOne) (g : GradeFamily),
    FiniteWindow Γ → GradeBounds g → ActionBounds → PointwiseCoset Γ g →
      ScalarSelectionResult Γ g

/-- Uniform ell=0 is a consequence of pointwise identification, not its input. -/
def UniformSpectralConsumerGoal : Prop :=
  ∀ Γ : GammaOne, ActionEquals Γ → FamilyFixedGradeSpectral targetKnot Γ

/-- 09.07 direct dense lower implication on the original proper carrier. -/
def DenseLowerConsumerGoal : Prop :=
  ∀ Γ : GammaOne, AllProperDiskCost Γ → ActionEquals Γ → AllProperLowerGoal

end KnotHolonomy.ProofContracts20261013.FloerReceivers
