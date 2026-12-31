import KnotHolonomy.FullContracts20261013.FloerObjects
import KnotHolonomy.ProofContracts20261013.FloerReceivers
import KnotHolonomy.ConditionalCore
import KnotHolonomy.PhaseModel
import KnotHolonomy.Dots.ParameterDomain
import KnotHolonomy.Arithmetic.BirthGradeSelection

/-!
# TASK 034 proposal: target-specific numerical receivers

Exact target-domain receiving contracts. Actual count-built Gamma is a separate construction.
`TargetValue` is a generic numerical receiver type, not a construction of actual
Gamma. The actual Task0803 value must eventually be substituted without changing
these definitions. No value outside the rational strict-interior target domain
is defined. In particular no artificial global Gamma extension is used.

The final conclusion below is the unchanged original `AllProperLowerGoal`.
All m >= 2, all representatives of the same target knot, every original proper
disk, zero positive count, and unrestricted negative counts are preserved.
-/

noncomputable section
set_option autoImplicit false

namespace KnotHolonomy.FullContracts20261013.FloerContracts

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Interface
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.IntrinsicImmersedDisk

/-- Generic receiver only. Actual Gamma remains a separate geometric/algebraic
construction on this exact target domain. -/
abbrev TargetValue := TargetSpectralPoint → ENNReal

/-- The same supplied value is bounded for every collared working disk on every
representative of the same original target knot. -/
def WorkingDiskCost (Γ : TargetValue) : Prop :=
  ∀ (x : TargetSpectralPoint) (d : x.WorkingDisk),
    Γ x ≤ ENNReal.ofReal
      (8 * (TargetSpectralPoint.workingPositiveCount d : ℝ) *
        (x.parameter : ℝ) ^ 2)

/-- The original all-proper disk domain. No neatness, P > 0, or negative-count
bound is introduced. -/
def AllProperDiskCost (Γ : TargetValue) : Prop :=
  ∀ (x : TargetSpectralPoint) (d : x.OriginalProperDisk),
    Γ x ≤ ENNReal.ofReal
      (8 * (TargetSpectralPoint.originalPositiveCount d : ℝ) *
        (x.parameter : ℝ) ^ 2)

/-- Finiteness on exactly the target rational strict-interior domain. This is
separate from action identification and is not a hidden field of TargetValue. -/
def FiniteWindow (Γ : TargetValue) : Prop :=
  ∀ x : TargetSpectralPoint,
    Γ x ≠ ⊤ ∧ 0 ≤ (Γ x).toReal ∧
      (Γ x).toReal ≤ 8 * (x.m : ℝ) * (x.parameter : ℝ) ^ 2

/-- Compare the same supplied value with the existing numerical phase action.
This declaration does not identify that action with a geometric action. -/
def ActionEquals (Γ : TargetValue) : Prop :=
  ∀ x : TargetSpectralPoint, (Γ x).toReal = x.phaseAction

/-- The conclusion is deliberately the existing original all-proper proposition,
not a substitute restricted to a chosen representative or a smaller disk class. -/
def DenseLowerConsumerGoal : Prop :=
  ∀ Γ : TargetValue, AllProperDiskCost Γ → ActionEquals Γ →
    KnotHolonomy.ProofContracts20261013.FloerReceivers.AllProperLowerGoal

/-- Direct reuse of the existing dense numerical lower-bound theorem. The
auxiliary real spectral function is the already-defined continuous phase action
itself. Thus Gamma is never extended beyond its actual target domain, and no
continuity or endpoint value of Gamma is assumed. -/
theorem denseLowerConsumer (Γ : TargetValue)
    (hcost : AllProperDiskCost Γ) (haction : ActionEquals Γ) :
    KnotHolonomy.ProofContracts20261013.FloerReceivers.AllProperLowerGoal := by
  intro m hm K hK d
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  apply KnotHolonomy.nat_ceiling_bound
  apply KnotHolonomy.crossing_lower_from_dense_identification
    (m : ℝ) (KnotHolonomy.birthFrequency (m : ℝ))
    (intrinsicPositiveDoublePointCount d : ℝ)
    (KnotHolonomy.concretePhaseModel m hm).action hmR
    (KnotHolonomy.birthFrequency_lt_endpoint hmR).le
    ((KnotHolonomy.concretePhaseModel m hm).action_continuousOn hmR)
    (spectralParameters m) (spectralParameters_dense m hm)
    (fun a => (KnotHolonomy.concretePhaseModel m hm).action a)
    (fun _ _ => rfl) ?_
    ((KnotHolonomy.concretePhaseModel m hm).action_lower hmR)
  intro a ha
  let x : TargetSpectralPoint := ⟨m, hm, a, ha⟩
  let actualDisk : x.OriginalProperDisk := ⟨K, hK, d⟩
  have hc : (Γ x).toReal ≤
      8 * (intrinsicPositiveDoublePointCount d : ℝ) * (a : ℝ) ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hcost x actualDisk)
  have he : (Γ x).toReal = (KnotHolonomy.concretePhaseModel m hm).action a :=
    haction x
  rw [he] at hc
  exact hc

/-- Logical packaging of the preceding conditional theorem only. -/
theorem denseLowerConsumerGoal : DenseLowerConsumerGoal :=
  denseLowerConsumer

/-- Scalar receiving type only; its actual honest-lift interpretation is supplied separately. -/
abbrev GradeValue := TargetSpectralPoint → ℤ

def GradeBounds (g : GradeValue) : Prop := ∀ x, -3 ≤ g x ∧ g x ≤ 3

def ActionBounds : Prop := ∀ x : TargetSpectralPoint,
  0 ≤ x.phaseAction ∧ x.phaseAction ≤ 4 * (x.parameter : ℝ)

/-- The integer labels are pointwise, not assumed constant throughout the chamber. -/
def PointwiseCoset (Γ : TargetValue) (g : GradeValue) : Prop :=
  ∀ x : TargetSpectralPoint, ∃ ell j : ℤ, g x = 1 + 4 * ell ∧
    (Γ x).toReal = x.phaseAction - (ell : ℝ) + (j : ℝ) * x.coefficientWeight

/-- Retains the same supplied honest grade and eliminates every compatible pair. -/
def ScalarSelectionResult (Γ : TargetValue) (g : GradeValue) : Prop :=
  ∀ x : TargetSpectralPoint, g x = 1 ∧ (Γ x).toReal = x.phaseAction ∧
    ∀ ell j : ℤ, g x = 1 + 4 * ell →
      (Γ x).toReal = x.phaseAction - (ell : ℝ) + (j : ℝ) * x.coefficientWeight →
      ell = 0 ∧ j = 0

def ScalarSelectionConsumerGoal : Prop :=
  ∀ (Γ : TargetValue) (g : GradeValue),
    FiniteWindow Γ → GradeBounds g → ActionBounds → PointwiseCoset Γ g →
      ScalarSelectionResult Γ g

def WorkingToProperGoal : Prop :=
  ∀ Γ : TargetValue,
    KnotHolonomy.ProofContracts20261013.GeometryOriginalInvariants.AllProperDomainGoal →
      WorkingDiskCost Γ → AllProperDiskCost Γ

def WorkingToFiniteGoal : Prop :=
  ∀ Γ : TargetValue,
    KnotHolonomy.ProofContracts20261013.GeometryUpper.TargetUpperDiskGoal →
      WorkingDiskCost Γ → FiniteWindow Γ

/-- The final numerical implication stays separate from all geometric suppliers. -/
def ActualSuppliersSufficeGoal : Prop :=
  ∀ (Γ : TargetValue) (g : GradeValue),
    AllProperDiskCost Γ → ScalarSelectionResult Γ g →
      KnotHolonomy.ProofContracts20261013.FloerReceivers.AllProperLowerGoal

theorem actualSuppliersSuffice (Γ : TargetValue) (g : GradeValue)
    (hcost : AllProperDiskCost Γ) (hselect : ScalarSelectionResult Γ g) :
    KnotHolonomy.ProofContracts20261013.FloerReceivers.AllProperLowerGoal :=
  denseLowerConsumer Γ hcost (fun x => (hselect x).2.1)

/-- Same-representative proper normalization only uses nonincrease of P. -/
theorem workingToProperGoal : WorkingToProperGoal := by
  intro Γ hnormalize hworking x d
  obtain ⟨G, hG⟩ := hnormalize d.representative d.disk
  let w : x.WorkingDisk := ⟨d.representative, d.knot_eq, G⟩
  calc
    Γ x ≤ ENNReal.ofReal
        (8 * (TargetSpectralPoint.workingPositiveCount w : ℝ) *
          (x.parameter : ℝ) ^ 2) := hworking x w
    _ ≤ ENNReal.ofReal
        (8 * (TargetSpectralPoint.originalPositiveCount d : ℝ) *
          (x.parameter : ℝ) ^ 2) := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      change (positiveDoublePointCount G : ℝ) ≤
        (intrinsicPositiveDoublePointCount d.disk : ℝ)
      exact_mod_cast hG

/-- The existing upper disk yields finiteness before any action identification. -/
theorem workingToFiniteGoal : WorkingToFiniteGoal := by
  intro Γ hupper hworking x
  obtain ⟨K, hK, D, _htotal, hP⟩ := hupper x.m x.hm
  let w : x.WorkingDisk := ⟨K, hK, D⟩
  have hbound : Γ x ≤ ENNReal.ofReal
      (8 * (x.m : ℝ) * (x.parameter : ℝ) ^ 2) := by
    apply (hworking x w).trans
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    change (positiveDoublePointCount D : ℝ) ≤ (x.m : ℝ)
    exact_mod_cast hP
  exact ⟨ne_of_lt (lt_of_le_of_lt hbound ENNReal.ofReal_lt_top),
    ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal (by positivity) hbound⟩

/-- Apply the existing scalar theorem pointwise and to every compatible pair. -/
theorem scalarSelectionConsumerGoal : ScalarSelectionConsumerGoal := by
  intro Γ g hwindow hgrade haction hcoset x
  have select : ∀ ell j : ℤ,
      g x = 1 + 4 * ell →
      (Γ x).toReal = x.phaseAction - (ell : ℝ) +
        (j : ℝ) * x.coefficientWeight →
      ell = 0 ∧ j = 0 ∧ g x = 1 ∧ (Γ x).toReal = x.phaseAction := by
    intro ell j hg hc
    change (Γ x).toReal = x.phaseAction - (ell : ℝ) +
      (j : ℝ) * (2 * (x.parameter : ℝ) - 1 / 2) at hc
    exact KnotHolonomy.birth_grade_selection_of_chamber_bound
      x.hm x.omega.property.1 x.parameter.property.2
      hg (hgrade x).1 (hgrade x).2 hc
      (hwindow x).2.1 (hwindow x).2.2 (haction x).1 (haction x).2
  obtain ⟨ell, j, hg, hc⟩ := hcoset x
  obtain ⟨_hell, _hj, hgone, heq⟩ := select ell j hg hc
  refine ⟨hgone, heq, ?_⟩
  intro ell' j' hg' hc'
  exact ⟨(select ell' j' hg' hc').1, (select ell' j' hg' hc').2.1⟩


end KnotHolonomy.FullContracts20261013.FloerContracts

