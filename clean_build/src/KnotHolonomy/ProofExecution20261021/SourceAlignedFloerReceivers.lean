import KnotHolonomy.FullContracts20261013.FloerContracts
import KnotHolonomy.Family.DoubleTwistUpperDisk

/-!
# 원고 SOURCE에 대한 실제 disk와 조건부 Floer 수신부

기존 mirror 대상 정의와 완료 증명은 보존한다. 원래 네 수치 필드와
수치 소비 논증을 실제 SOURCE의 모든 대표·모든 proper disk에 적용한다.
실제 Gamma, ASD count, CS/grade 공급 또는 Pro FullContract를 구성하지 않는다.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option debug.skipKernelTC false
namespace KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Interface
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.IntrinsicImmersedDisk
open KnotHolonomy.Family

/-- Exactly the rational strict-interior parameters of the manuscript SOURCE family. -/
structure SourceSpectralPoint where
  m : ℕ
  hm : 2 ≤ m
  parameter : ParameterInterval m
  spectral : parameter ∈ spectralParameters m

namespace SourceSpectralPoint

/-- 기존 Pro point의 수치 네 필드만 보존한다. old knot의 동일시가 아니다. -/
def toOriginalNumerical (x : SourceSpectralPoint) :
    KnotHolonomy.FullContracts20261013.FloerObjects.TargetSpectralPoint :=
  ⟨x.m, x.hm, x.parameter, x.spectral⟩

def ofOriginalNumerical
    (x : KnotHolonomy.FullContracts20261013.FloerObjects.TargetSpectralPoint) :
    SourceSpectralPoint := ⟨x.m, x.hm, x.parameter, x.spectral⟩

@[simp] theorem ofOriginal_toOriginal (x : SourceSpectralPoint) :
    ofOriginalNumerical (toOriginalNumerical x) = x := by cases x; rfl

@[simp] theorem toOriginal_ofOriginal
    (x : KnotHolonomy.FullContracts20261013.FloerObjects.TargetSpectralPoint) :
    toOriginalNumerical (ofOriginalNumerical x) = x := by cases x; rfl

def omega (x : SourceSpectralPoint) : HolonomyParameter :=
  parameterHolonomy x.m x.hm x.parameter

def representative (x : SourceSpectralPoint) : Representative := OrientedDoubleTwistEmbedding.actualRepresentative x.m

def knot (x : SourceSpectralPoint) : Knot := OrientedDoubleTwistEmbedding.actualKnot x.m

/-- The actual coefficient I-degree; fixed before constructing any complexes. -/
def coefficientWeight (x : SourceSpectralPoint) : ℝ := 2 * (x.omega : ℝ) - 1 / 2

theorem coefficientWeight_neg (x : SourceSpectralPoint) : x.coefficientWeight < 0 :=
  KnotHolonomy.small_holonomy_period_neg x.m x.hm x.parameter

/-- The existing numerical phase action, to be compared with an honest geometric action. -/
def phaseAction (x : SourceSpectralPoint) : ℝ :=
  (KnotHolonomy.concretePhaseModel x.m x.hm).action x.parameter

/-- A working disk on any representative of the same manuscript SOURCE knot. -/
structure WorkingDisk (x : SourceSpectralPoint) where
  representative : Representative
  knot_eq : KnotHolonomy.Unknotting.KnotType.mk representative = x.knot
  disk : ImmersedDisk representative

/-- The original unrestricted proper-disk domain; no negative-count bound or P>0. -/
structure OriginalProperDisk (x : SourceSpectralPoint) where
  representative : Representative
  knot_eq : KnotHolonomy.Unknotting.KnotType.mk representative = x.knot
  disk : IntrinsicProperImmersedDisk representative

def workingPositiveCount {x : SourceSpectralPoint} (d : x.WorkingDisk) : ℕ :=
  positiveDoublePointCount d.disk

def originalPositiveCount {x : SourceSpectralPoint} (d : x.OriginalProperDisk) : ℕ :=
  intrinsicPositiveDoublePointCount d.disk


theorem original_omega_exact (x : SourceSpectralPoint) :
    (toOriginalNumerical x).omega = x.omega := rfl

theorem original_action_exact (x : SourceSpectralPoint) :
    (toOriginalNumerical x).phaseAction = x.phaseAction := rfl

end SourceSpectralPoint

/-- 원고 SOURCE 전체 대표와 원래 proper disk에 대한 최종 하한 명세. -/
def AllProperLowerGoal : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ (K : Representative),
    mk K = OrientedDoubleTwistEmbedding.actualKnot m →
    ∀ d : IntrinsicProperImmersedDisk K,
      Nat.ceil ((m : ℝ) / 87) ≤ intrinsicPositiveDoublePointCount d

/-- SOURCE의 실제 기존 upper disk를 소비하는 명세. -/
def SourceUpperDiskGoal : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
    ∃ K : Representative, mk K = OrientedDoubleTwistEmbedding.actualKnot m ∧
      ∃ D : ImmersedDisk K, totalDoublePointCount D = m ∧ positiveDoublePointCount D ≤ m

theorem sourceUpperDiskGoal : SourceUpperDiskGoal := by
  intro m _hm
  exact DoubleTwistUpperDisk.actual_upper_disk m

/-- 매듭형과 실제 대표의 RHS를 모두 명시하여 mirror 혼입을 차단한다. -/
theorem source_domain_exact (x : SourceSpectralPoint) :
    x.knot = OrientedDoubleTwistEmbedding.actualKnot x.m ∧
    x.representative = OrientedDoubleTwistEmbedding.actualRepresentative x.m := by
  exact ⟨rfl, rfl⟩

/-- Generic receiver only. Actual Gamma remains a separate geometric/algebraic
construction on this exact target domain. -/
abbrev TargetValue := SourceSpectralPoint → ENNReal

/-- The same supplied value is bounded for every collared working disk on every
representative of the same manuscript SOURCE knot. -/
def WorkingDiskCost (Γ : TargetValue) : Prop :=
  ∀ (x : SourceSpectralPoint) (d : x.WorkingDisk),
    Γ x ≤ ENNReal.ofReal
      (8 * (SourceSpectralPoint.workingPositiveCount d : ℝ) *
        (x.parameter : ℝ) ^ 2)

/-- The original all-proper disk domain. No neatness, P > 0, or negative-count
bound is introduced. -/
def AllProperDiskCost (Γ : TargetValue) : Prop :=
  ∀ (x : SourceSpectralPoint) (d : x.OriginalProperDisk),
    Γ x ≤ ENNReal.ofReal
      (8 * (SourceSpectralPoint.originalPositiveCount d : ℝ) *
        (x.parameter : ℝ) ^ 2)

/-- Finiteness on exactly the SOURCE rational strict-interior domain. This is
separate from action identification and is not a hidden field of TargetValue. -/
def FiniteWindow (Γ : TargetValue) : Prop :=
  ∀ x : SourceSpectralPoint,
    Γ x ≠ ⊤ ∧ 0 ≤ (Γ x).toReal ∧
      (Γ x).toReal ≤ 8 * (x.m : ℝ) * (x.parameter : ℝ) ^ 2

/-- Compare the same supplied value with the existing numerical phase action.
This declaration does not identify that action with a geometric action. -/
def ActionEquals (Γ : TargetValue) : Prop :=
  ∀ x : SourceSpectralPoint, (Γ x).toReal = x.phaseAction

/-- The conclusion is deliberately the existing original all-proper proposition,
not a substitute restricted to a chosen representative or a smaller disk class. -/
def DenseLowerConsumerGoal : Prop :=
  ∀ Γ : TargetValue, AllProperDiskCost Γ → ActionEquals Γ →
    AllProperLowerGoal

/-- Direct reuse of the existing dense numerical lower-bound theorem. The
auxiliary real spectral function is the already-defined continuous phase action
itself. Thus Gamma is never extended beyond its actual target domain, and no
continuity or endpoint value of Gamma is assumed. -/
theorem denseLowerConsumer (Γ : TargetValue)
    (hcost : AllProperDiskCost Γ) (haction : ActionEquals Γ) :
    AllProperLowerGoal := by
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
  let x : SourceSpectralPoint := ⟨m, hm, a, ha⟩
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
abbrev GradeValue := SourceSpectralPoint → ℤ

def GradeBounds (g : GradeValue) : Prop := ∀ x, -3 ≤ g x ∧ g x ≤ 3

def ActionBounds : Prop := ∀ x : SourceSpectralPoint,
  0 ≤ x.phaseAction ∧ x.phaseAction ≤ 4 * (x.parameter : ℝ)

/-- The integer labels are pointwise, not assumed constant throughout the chamber. -/
def PointwiseCoset (Γ : TargetValue) (g : GradeValue) : Prop :=
  ∀ x : SourceSpectralPoint, ∃ ell j : ℤ, g x = 1 + 4 * ell ∧
    (Γ x).toReal = x.phaseAction - (ell : ℝ) + (j : ℝ) * x.coefficientWeight

/-- Retains the same supplied honest grade and eliminates every compatible pair. -/
def ScalarSelectionResult (Γ : TargetValue) (g : GradeValue) : Prop :=
  ∀ x : SourceSpectralPoint, g x = 1 ∧ (Γ x).toReal = x.phaseAction ∧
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
    SourceUpperDiskGoal →
      WorkingDiskCost Γ → FiniteWindow Γ

/-- The final numerical implication stays separate from all geometric suppliers. -/
def ActualSuppliersSufficeGoal : Prop :=
  ∀ (Γ : TargetValue) (g : GradeValue),
    AllProperDiskCost Γ → ScalarSelectionResult Γ g →
      AllProperLowerGoal

theorem actualSuppliersSuffice (Γ : TargetValue) (g : GradeValue)
    (hcost : AllProperDiskCost Γ) (hselect : ScalarSelectionResult Γ g) :
    AllProperLowerGoal :=
  denseLowerConsumer Γ hcost (fun x => (hselect x).2.1)

/-- Same-representative proper normalization only uses nonincrease of P. -/
theorem workingToProperGoal : WorkingToProperGoal := by
  intro Γ hnormalize hworking x d
  obtain ⟨G, hG⟩ := hnormalize d.representative d.disk
  let w : x.WorkingDisk := ⟨d.representative, d.knot_eq, G⟩
  calc
    Γ x ≤ ENNReal.ofReal
        (8 * (SourceSpectralPoint.workingPositiveCount w : ℝ) *
          (x.parameter : ℝ) ^ 2) := hworking x w
    _ ≤ ENNReal.ofReal
        (8 * (SourceSpectralPoint.originalPositiveCount d : ℝ) *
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




/-- 실제 SOURCE upper disk를 이미 공급했으므로 action 식별 전에 유한성을 얻는다. -/
theorem sourceFiniteWindow_of_workingCost (Γ : TargetValue)
    (hworking : WorkingDiskCost Γ) : FiniteWindow Γ :=
  workingToFiniteGoal Γ sourceUpperDiskGoal hworking

end KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers
