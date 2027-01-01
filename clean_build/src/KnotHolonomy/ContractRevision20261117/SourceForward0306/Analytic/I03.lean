import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02Quotient
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02Target
import Mathlib.Analysis.Normed.Module.Completion

set_option maxHeartbeats 8000000

/-! Fixed unit analytic:I03. Completion of the constructed native integral
quotient, not an arbitrary Hilbert space relabelled as a physical carrier.
Original geometry instantiation and global partition readback remain separate. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeSobolevCompletion
open NativeFiniteJets
universe u v

/-- Completion of precisely the computed null quotient. -/
def completedCore {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : PreInnerProductSpace.Core ℝ E) : Type _ :=
  UniformSpace.Completion (constructedNullQuotient form)

instance completedCoreNormedGroup {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : PreInnerProductSpace.Core ℝ E) : NormedAddCommGroup (completedCore form) :=
  inferInstanceAs (NormedAddCommGroup (UniformSpace.Completion (constructedNullQuotient form)))

instance completedCoreNormedSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : PreInnerProductSpace.Core ℝ E) : NormedSpace ℝ (completedCore form) :=
  inferInstanceAs (NormedSpace ℝ (UniformSpace.Completion (constructedNullQuotient form)))

instance completedCoreComplete {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : PreInnerProductSpace.Core ℝ E) : CompleteSpace (completedCore form) :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion (constructedNullQuotient form)))

def coreInsertion {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : PreInnerProductSpace.Core ℝ E) : E →ₗ[ℝ] completedCore form where
  toFun x := (constructedQuotientLinearMap form x :
    UniformSpace.Completion (constructedNullQuotient form))
  map_add' := by
    intro x y
    change ((constructedQuotientLinearMap form (x+y) : constructedNullQuotient form) :
      UniformSpace.Completion (constructedNullQuotient form)) = _
    rw [map_add, UniformSpace.Completion.coe_add]
    rfl
  map_smul' := by
    intro r x
    change ((constructedQuotientLinearMap form (r • x) : constructedNullQuotient form) :
      UniformSpace.Completion (constructedNullQuotient form)) = _
    rw [map_smul, UniformSpace.Completion.coe_smul]
    rfl

theorem coreInsertion_norm_sq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : PreInnerProductSpace.Core ℝ E) (x : E) :
    ‖coreInsertion form x‖ ^ 2 = form.inner x x := by
  change ‖(constructedQuotientMap form x :
    UniformSpace.Completion (constructedNullQuotient form))‖ ^ 2 = _
  rw [UniformSpace.Completion.norm_coe, constructedQuotientMap_norm_sq]

theorem coreInsertion_denseRange {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : PreInnerProductSpace.Core ℝ E) : DenseRange (coreInsertion form) := by
  exact UniformSpace.Completion.denseRange_coe.comp
    (constructedQuotientLinearMap_surjective form).denseRange
    (UniformSpace.Completion.continuous_coe _)

/-- Real polarization on the normed completion. All inner laws below are
proved by closed-property induction from the actual dense original quotient. -/
def completionPairing {E : Type*} [NormedAddCommGroup E]
    (x y : UniformSpace.Completion E) : ℝ := (‖x+y‖^2 - ‖x-y‖^2) / 4

theorem completionPairing_coe {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) :
    completionPairing (x : UniformSpace.Completion E) (y : UniformSpace.Completion E) =
      inner ℝ x y := by
  unfold completionPairing
  rw [← UniformSpace.Completion.coe_add, ← UniformSpace.Completion.coe_sub,
    UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe,
    norm_add_sq_real, norm_sub_sq_real]
  ring

def completionInnerProductSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : InnerProductSpace ℝ (UniformSpace.Completion E) where
  inner := completionPairing
  norm_sq_eq_re_inner := by
    intro x
    refine UniformSpace.Completion.induction_on x ?_ ?_
    · change IsClosed {a : UniformSpace.Completion E | ‖a‖ ^ 2 = completionPairing a a}
      unfold completionPairing
      exact isClosed_eq (by fun_prop) (by fun_prop)
    · intro a
      change ‖(a : UniformSpace.Completion E)‖^2 = RCLike.re (completionPairing _ _)
      rw [completionPairing_coe, UniformSpace.Completion.norm_coe]
      exact (real_inner_self_eq_norm_sq a).symm
  conj_inner_symm := by
    intro x y
    refine UniformSpace.Completion.induction_on₂ x y ?_ ?_
    · change IsClosed {p : UniformSpace.Completion E × UniformSpace.Completion E |
        completionPairing p.2 p.1 = completionPairing p.1 p.2}
      unfold completionPairing
      exact isClosed_eq (by fun_prop) (by fun_prop)
    · intro a b
      change star (completionPairing (b : UniformSpace.Completion E) (a : UniformSpace.Completion E)) = _
      rw [completionPairing_coe, completionPairing_coe]
      exact inner_conj_symm a b
  add_left := by
    intro x y z
    refine UniformSpace.Completion.induction_on₃ x y z ?_ ?_
    · unfold completionPairing
      exact isClosed_eq (by fun_prop) (by fun_prop)
    · intro a b c
      change completionPairing ((a : UniformSpace.Completion E) + (b : UniformSpace.Completion E))
        (c : UniformSpace.Completion E) = _
      rw [← UniformSpace.Completion.coe_add, completionPairing_coe,
        completionPairing_coe, completionPairing_coe]
      exact inner_add_left a b c
  smul_left := by
    intro x y r
    refine UniformSpace.Completion.induction_on₂ x y ?_ ?_
    · unfold completionPairing
      exact isClosed_eq (by fun_prop) (by fun_prop)
    · intro a b
      change completionPairing (r • (a : UniformSpace.Completion E))
        (b : UniformSpace.Completion E) = _
      rw [← UniformSpace.Completion.coe_smul, completionPairing_coe, completionPairing_coe]
      exact inner_smul_left a b r

instance completedCoreInnerProductSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : PreInnerProductSpace.Core ℝ E) : InnerProductSpace ℝ (completedCore form) :=
  completionInnerProductSpace

variable {M : Type u} [TopologicalSpace M] [T2Space M]
variable {A : NativeAtlasData M}

/-- SAME actual ordered degree-one source core, with the I02 finite native norm. -/
abbrev nativeSourceSobolev
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
    (R1 : NativeOrderedTensorData A V B 1)
    (C : LocalConnectionCoefficients A V) (g : NativeMetricData A) (m : ℕ)
    {ι : Type*} [Fintype ι] (chart : ι → A.Chart)
    (cutoff density : ι → A.Model → ℝ)
    (μ : ι → MeasureTheory.Measure A.Model)
    [∀ a, MeasureTheory.IsFiniteMeasureOnCompacts (μ a)]
    (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (hc : ∀ a, Continuous (cutoff a)) (hcompact : ∀ a, HasCompactSupport (cutoff a))
    (hsub : ∀ a, tsupport (cutoff a) ⊆ A.domain (chart a))
    (hd : ∀ a, ContinuousOn (density a) (A.domain (chart a)))
    (hcut : ∀ a x, 0 ≤ cutoff a x)
    (hden : ∀ a, ∀ x ∈ A.domain (chart a), 0 ≤ density a x) : Type _ :=
  completedCore (finiteNativeJetPreInner (Rq := R1) C g m chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden)

abbrev nativeTargetSobolev
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
    (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2)
    (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V)
    (C : LocalConnectionCoefficients A V) (g : NativeMetricData A) (m : ℕ)
    {ι : Type*} [Fintype ι] (chart : ι → A.Chart)
    (cutoff density : ι → A.Model → ℝ)
    (μ : ι → MeasureTheory.Measure A.Model)
    [∀ a, MeasureTheory.IsFiniteMeasureOnCompacts (μ a)]
    (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (hc : ∀ a, Continuous (cutoff a)) (hcompact : ∀ a, HasCompactSupport (cutoff a))
    (hsub : ∀ a, tsupport (cutoff a) ⊆ A.domain (chart a))
    (hd : ∀ a, ContinuousOn (density a) (A.domain (chart a)))
    (hcut : ∀ a x, 0 ≤ cutoff a x)
    (hden : ∀ a, ∀ x ∈ A.domain (chart a), 0 ≤ density a x) : Type _ :=
  completedCore (NativeTargetJets.finiteNativeTargetPreInner R0 Ra R2 H C g m chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden)

def nativeSourceCoreInsertion
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
    (R1 : NativeOrderedTensorData A V B 1)
    (C : LocalConnectionCoefficients A V) (g : NativeMetricData A) (m : ℕ)
    {ι : Type*} [Fintype ι] (chart : ι → A.Chart)
    (cutoff density : ι → A.Model → ℝ)
    (μ : ι → MeasureTheory.Measure A.Model)
    [∀ a, MeasureTheory.IsFiniteMeasureOnCompacts (μ a)]
    (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (hc : ∀ a, Continuous (cutoff a)) (hcompact : ∀ a, HasCompactSupport (cutoff a))
    (hsub : ∀ a, tsupport (cutoff a) ⊆ A.domain (chart a))
    (hd : ∀ a, ContinuousOn (density a) (A.domain (chart a)))
    (hcut : ∀ a x, 0 ≤ cutoff a x)
    (hden : ∀ a, ∀ x ∈ A.domain (chart a), 0 ≤ density a x) :
    ActualNativeCores.Source A V B R1 →ₗ[ℝ] nativeSourceSobolev R1 C g m chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden :=
  coreInsertion (finiteNativeJetPreInner (Rq := R1) C g m chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden)

theorem nativeSourceCoreInsertion_denseRange
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
    (R1 : NativeOrderedTensorData A V B 1)
    (C : LocalConnectionCoefficients A V) (g : NativeMetricData A) (m : ℕ)
    {ι : Type*} [Fintype ι] (chart : ι → A.Chart)
    (cutoff density : ι → A.Model → ℝ)
    (μ : ι → MeasureTheory.Measure A.Model)
    [∀ a, MeasureTheory.IsFiniteMeasureOnCompacts (μ a)]
    (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (hc : ∀ a, Continuous (cutoff a)) (hcompact : ∀ a, HasCompactSupport (cutoff a))
    (hsub : ∀ a, tsupport (cutoff a) ⊆ A.domain (chart a))
    (hd : ∀ a, ContinuousOn (density a) (A.domain (chart a)))
    (hcut : ∀ a x, 0 ≤ cutoff a x)
    (hden : ∀ a, ∀ x ∈ A.domain (chart a), 0 ≤ density a x) :
    DenseRange (nativeSourceCoreInsertion R1 C g m chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden) :=
  coreInsertion_denseRange (finiteNativeJetPreInner (Rq := R1) C g m chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden)

abbrev nativeSourceH0
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
    (R1 : NativeOrderedTensorData A V B 1)
    (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
    {ι : Type*} [Fintype ι] (chart : ι → A.Chart)
    (cutoff density : ι → A.Model → ℝ)
    (μ : ι → MeasureTheory.Measure A.Model)
    [∀ a, MeasureTheory.IsFiniteMeasureOnCompacts (μ a)]
    (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (hc : ∀ a, Continuous (cutoff a)) (hcompact : ∀ a, HasCompactSupport (cutoff a))
    (hsub : ∀ a, tsupport (cutoff a) ⊆ A.domain (chart a))
    (hd : ∀ a, ContinuousOn (density a) (A.domain (chart a)))
    (hcut : ∀ a x, 0 ≤ cutoff a x)
    (hden : ∀ a, ∀ x ∈ A.domain (chart a), 0 ≤ density a x) : Type _ :=
  nativeSourceSobolev R1 C g 0 chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden

def nativeTargetCoreInsertion
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
    (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2)
    (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V)
    (C : LocalConnectionCoefficients A V) (g : NativeMetricData A) (m : ℕ)
    {ι : Type*} [Fintype ι] (chart : ι → A.Chart)
    (cutoff density : ι → A.Model → ℝ)
    (μ : ι → MeasureTheory.Measure A.Model)
    [∀ a, MeasureTheory.IsFiniteMeasureOnCompacts (μ a)]
    (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (hc : ∀ a, Continuous (cutoff a)) (hcompact : ∀ a, HasCompactSupport (cutoff a))
    (hsub : ∀ a, tsupport (cutoff a) ⊆ A.domain (chart a))
    (hd : ∀ a, ContinuousOn (density a) (A.domain (chart a)))
    (hcut : ∀ a x, 0 ≤ cutoff a x)
    (hden : ∀ a, ∀ x ∈ A.domain (chart a), 0 ≤ density a x) :
    ActualNativeCores.Target A V B Ra H R0 →ₗ[ℝ] nativeTargetSobolev R0 Ra R2 H C g m chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden :=
  coreInsertion (NativeTargetJets.finiteNativeTargetPreInner R0 Ra R2 H C g m chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden)

theorem nativeTargetCoreInsertion_denseRange
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
    (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2)
    (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V)
    (C : LocalConnectionCoefficients A V) (g : NativeMetricData A) (m : ℕ)
    {ι : Type*} [Fintype ι] (chart : ι → A.Chart)
    (cutoff density : ι → A.Model → ℝ)
    (μ : ι → MeasureTheory.Measure A.Model)
    [∀ a, MeasureTheory.IsFiniteMeasureOnCompacts (μ a)]
    (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (hc : ∀ a, Continuous (cutoff a)) (hcompact : ∀ a, HasCompactSupport (cutoff a))
    (hsub : ∀ a, tsupport (cutoff a) ⊆ A.domain (chart a))
    (hd : ∀ a, ContinuousOn (density a) (A.domain (chart a)))
    (hcut : ∀ a x, 0 ≤ cutoff a x)
    (hden : ∀ a, ∀ x ∈ A.domain (chart a), 0 ≤ density a x) :
    DenseRange (nativeTargetCoreInsertion R0 Ra R2 H C g m chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden) :=
  coreInsertion_denseRange (NativeTargetJets.finiteNativeTargetPreInner R0 Ra R2 H C g m chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden)

abbrev nativeTargetH0
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
    (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2)
    (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V)
    (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
    {ι : Type*} [Fintype ι] (chart : ι → A.Chart)
    (cutoff density : ι → A.Model → ℝ)
    (μ : ι → MeasureTheory.Measure A.Model)
    [∀ a, MeasureTheory.IsFiniteMeasureOnCompacts (μ a)]
    (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (hc : ∀ a, Continuous (cutoff a)) (hcompact : ∀ a, HasCompactSupport (cutoff a))
    (hsub : ∀ a, tsupport (cutoff a) ⊆ A.domain (chart a))
    (hd : ∀ a, ContinuousOn (density a) (A.domain (chart a)))
    (hcut : ∀ a x, 0 ≤ cutoff a x)
    (hden : ∀ a, ∀ x ∈ A.domain (chart a), 0 ≤ density a x) : Type _ :=
  nativeTargetSobolev R0 Ra R2 H C g 0 chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden


theorem coreInsertion_inner {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : PreInnerProductSpace.Core ℝ E) (x y : E) :
    inner ℝ (coreInsertion form x) (coreInsertion form y) = form.inner x y := by
  change completionPairing
    (constructedQuotientMap form x : UniformSpace.Completion (constructedNullQuotient form))
    (constructedQuotientMap form y : UniformSpace.Completion (constructedNullQuotient form)) = _
  rw [completionPairing_coe, constructedQuotientMap_inner]

theorem nativeSourceCoreInsertion_inner
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
    (R1 : NativeOrderedTensorData A V B 1)
    (C : LocalConnectionCoefficients A V) (g : NativeMetricData A) (m : ℕ)
    {ι : Type*} [Fintype ι] (chart : ι → A.Chart)
    (cutoff density : ι → A.Model → ℝ)
    (μ : ι → MeasureTheory.Measure A.Model)
    [∀ a, MeasureTheory.IsFiniteMeasureOnCompacts (μ a)]
    (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (hc : ∀ a, Continuous (cutoff a)) (hcompact : ∀ a, HasCompactSupport (cutoff a))
    (hsub : ∀ a, tsupport (cutoff a) ⊆ A.domain (chart a))
    (hd : ∀ a, ContinuousOn (density a) (A.domain (chart a)))
    (hcut : ∀ a x, 0 ≤ cutoff a x)
    (hden : ∀ a, ∀ x ∈ A.domain (chart a), 0 ≤ density a x)
    (s t : ActualNativeCores.Source A V B R1) :
    inner ℝ (nativeSourceCoreInsertion R1 C g m chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden s)
      (nativeSourceCoreInsertion R1 C g m chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden t) =
      (finiteNativeJetPreInner (Rq := R1) C g m chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden).inner s t :=
  coreInsertion_inner (finiteNativeJetPreInner (Rq := R1) C g m chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden) s t

theorem nativeTargetCoreInsertion_inner
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
    (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2)
    (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V)
    (C : LocalConnectionCoefficients A V) (g : NativeMetricData A) (m : ℕ)
    {ι : Type*} [Fintype ι] (chart : ι → A.Chart)
    (cutoff density : ι → A.Model → ℝ)
    (μ : ι → MeasureTheory.Measure A.Model)
    [∀ a, MeasureTheory.IsFiniteMeasureOnCompacts (μ a)]
    (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (hc : ∀ a, Continuous (cutoff a)) (hcompact : ∀ a, HasCompactSupport (cutoff a))
    (hsub : ∀ a, tsupport (cutoff a) ⊆ A.domain (chart a))
    (hd : ∀ a, ContinuousOn (density a) (A.domain (chart a)))
    (hcut : ∀ a x, 0 ≤ cutoff a x)
    (hden : ∀ a, ∀ x ∈ A.domain (chart a), 0 ≤ density a x)
    (s t : ActualNativeCores.Target A V B Ra H R0) :
    inner ℝ (nativeTargetCoreInsertion R0 Ra R2 H C g m chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden s)
      (nativeTargetCoreInsertion R0 Ra R2 H C g m chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden t) =
      (NativeTargetJets.finiteNativeTargetPreInner R0 Ra R2 H C g m chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden).inner s t :=
  coreInsertion_inner (NativeTargetJets.finiteNativeTargetPreInner R0 Ra R2 H C g m chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden) s t

end NativeSobolevCompletion
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeSobolevCompletion.coreInsertion_denseRange
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeSobolevCompletion.completionInnerProductSpace
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeSobolevCompletion.coreInsertion_norm_sq

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeSobolevCompletion.nativeSourceCoreInsertion_denseRange

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeSobolevCompletion.nativeTargetCoreInsertion_denseRange

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeSobolevCompletion.nativeSourceCoreInsertion_inner

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeSobolevCompletion.nativeTargetCoreInsertion_inner
