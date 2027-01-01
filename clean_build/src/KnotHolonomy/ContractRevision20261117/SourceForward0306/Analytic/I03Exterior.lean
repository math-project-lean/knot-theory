import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I03
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02Exterior

/-! Genuine exterior target completion. Frozen I03 target names remain the
ordered presentation; these declarations consume the corrected half SD form. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeExteriorCompletion
open NativeFiniteJets NativeTargetJets NativeExteriorJets NativeSobolevCompletion
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
variable {A : NativeAtlasData M}

abbrev genuineTargetSobolev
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
  completedCore (NativeExteriorJets.finiteNativeExteriorPreInner R0 Ra R2 H C g m chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden)


def genuineTargetCoreInsertion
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
    ActualNativeCores.Target A V B Ra H R0 →ₗ[ℝ] genuineTargetSobolev R0 Ra R2 H C g m chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden :=
  coreInsertion (NativeExteriorJets.finiteNativeExteriorPreInner R0 Ra R2 H C g m chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden)


theorem genuineTargetCoreInsertion_denseRange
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
    DenseRange (genuineTargetCoreInsertion R0 Ra R2 H C g m chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden) :=
  coreInsertion_denseRange (NativeExteriorJets.finiteNativeExteriorPreInner R0 Ra R2 H C g m chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden)


abbrev genuineTargetH0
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
  genuineTargetSobolev R0 Ra R2 H C g 0 chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden



theorem genuineTargetCoreInsertion_inner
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
    inner ℝ (genuineTargetCoreInsertion R0 Ra R2 H C g m chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden s)
      (genuineTargetCoreInsertion R0 Ra R2 H C g m chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden t) =
      (NativeExteriorJets.finiteNativeExteriorPreInner R0 Ra R2 H C g m chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden).inner s t :=
  coreInsertion_inner (NativeExteriorJets.finiteNativeExteriorPreInner R0 Ra R2 H C g m chart cutoff density μ
    hA hΓ hc hcompact hsub hd hcut hden) s t


/-- On every derivative order the complete genuine norm is induced from the
half-weighted SD form; no limiting element receives the ordered norm instead. -/
theorem genuineCompletionCore_norm_sq {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : PreInnerProductSpace.Core ℝ E)
    (f : PreInnerProductSpace.Core ℝ F) (p : E × F) :
    ‖coreInsertion (genuineProductPreInner e f) p‖^2 =
      e.inner p.1 p.1 + (1/2 : ℝ) * f.inner p.2 p.2 := by
  rw [coreInsertion_norm_sq]
  rfl

theorem normalizedCore_completion_energy {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : PreInnerProductSpace.Core ℝ E)
    (f : PreInnerProductSpace.Core ℝ F) (p : E × F) :
    ‖coreInsertion (genuineProductPreInner e f) (normalizeCore p)‖^2 =
      ‖coreInsertion (productPreInner e f) p‖^2 := by
  rw [coreInsertion_norm_sq, coreInsertion_norm_sq, normalizeCore_energy]


end NativeExteriorCompletion
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeExteriorCompletion.genuineTargetCoreInsertion_inner
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeExteriorCompletion.genuineTargetCoreInsertion_denseRange

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeExteriorCompletion.normalizedCore_completion_energy
