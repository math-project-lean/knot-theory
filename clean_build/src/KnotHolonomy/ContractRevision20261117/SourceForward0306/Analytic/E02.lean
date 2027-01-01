import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E01NativeReadout
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I03Exterior

/-! Fixed E02 production prefix: weak action of the actual H0 completion on
actual compact tests. No pointwise evaluation of an H0 class and no assumed
ambient L2 isometry. Native stage continuity remains a separate estimate. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativePhysicalWeakAction
open NativeFiniteJets NativeTargetJets NativeExteriorJets NativeSobolevCompletion
open NativeExteriorCompletion NativeCompactTestStages
universe u v

/-- Pairing with the actual dense core insertion; defined on completion values. -/
def weakCoreAction {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : PreInnerProductSpace.Core ℝ E) (u : completedCore form) : E →ₗ[ℝ] ℝ where
  toFun s := inner ℝ u (coreInsertion form s)
  map_add' := by
    intro s t
    rw [map_add,inner_add_right]
  map_smul' := by
    intro c s
    rw [map_smul]
    exact inner_smul_right u (coreInsertion form s) c

theorem weakCoreAction_cauchySchwarz {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : PreInnerProductSpace.Core ℝ E) (u : completedCore form) (s : E) :
    ‖weakCoreAction form u s‖ ≤ ‖u‖ * ‖coreInsertion form s‖ :=
  norm_inner_le_norm u (coreInsertion form s)

theorem weakCoreAction_core_integral {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : PreInnerProductSpace.Core ℝ E) (t s : E) :
    weakCoreAction form (coreInsertion form t) s = form.inner t s :=
  coreInsertion_inner form t s

/-- Density proves injectivity without choosing pointwise representatives. -/
theorem weakCoreAction_injective {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : PreInnerProductSpace.Core ℝ E) : Function.Injective (weakCoreAction form) := by
  intro u v huv
  have hp : ∀ s : E, inner ℝ u (coreInsertion form s) = inner ℝ v (coreInsertion form s) := by
    intro s
    exact congrArg (fun T : E →ₗ[ℝ] ℝ => T s) huv
  have hz : ∀ z : completedCore form, inner ℝ (u-v) z = 0 := by
    intro z
    refine UniformSpace.Completion.induction_on z ?_ ?_
    · exact isClosed_eq (by fun_prop) continuous_const
    · intro q
      obtain ⟨s,rfl⟩ := constructedQuotientLinearMap_surjective form q
      change inner ℝ (u-v) (coreInsertion form s) = 0
      rw [inner_sub_left, hp s, sub_self]
  have hself := hz (u-v)
  rw [real_inner_self_eq_norm_sq] at hself
  have hn : ‖u-v‖ = 0 := by nlinarith [norm_nonneg (u-v)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

variable {M : Type u} [TopologicalSpace M] [T2Space M]
variable {A : NativeAtlasData M}
def sourceWeakStageAction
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
    (hden : ∀ a, ∀ x ∈ A.domain (chart a), 0 ≤ density a x)
    (i : A.Chart) (K : Set A.Model) (u : nativeSourceH0 R1 C g chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden) :
    nativeChartStage R1.toNativeLinearTransport i K →ₗ[ℝ] ℝ :=
  (weakCoreAction (finiteNativeJetPreInner (Rq := R1) C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden) u).comp (nativeChartStage R1.toNativeLinearTransport i K).subtype

theorem sourceWeakStageAction_cauchySchwarz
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
    (hden : ∀ a, ∀ x ∈ A.domain (chart a), 0 ≤ density a x)
    (i : A.Chart) (K : Set A.Model) (u : nativeSourceH0 R1 C g chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden)
    (s : nativeChartStage R1.toNativeLinearTransport i K) :
    ‖sourceWeakStageAction R1 C g chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden i K u s‖ ≤
      ‖u‖ * ‖coreInsertion (finiteNativeJetPreInner (Rq := R1) C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden) (s.val)‖ :=
  weakCoreAction_cauchySchwarz (finiteNativeJetPreInner (Rq := R1) C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden) u (s.val)

theorem sourceWeakStageAction_integral_readback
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
    (hden : ∀ a, ∀ x ∈ A.domain (chart a), 0 ≤ density a x)
    (i : A.Chart) (K : Set A.Model) (t : ActualNativeCores.Source A V B R1)
    (s : nativeChartStage R1.toNativeLinearTransport i K) :
    sourceWeakStageAction R1 C g chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden i K
      (coreInsertion (finiteNativeJetPreInner (Rq := R1) C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden) t) s =
      (finiteNativeJetPreInner (Rq := R1) C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden).inner t (s.val) :=
  weakCoreAction_core_integral (finiteNativeJetPreInner (Rq := R1) C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden) t (s.val)

def targetWeakStageAction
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
    (hden : ∀ a, ∀ x ∈ A.domain (chart a), 0 ≤ density a x)
    (i : A.Chart) (K : Set A.Model) (u : genuineTargetH0 R0 Ra R2 H C g chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden) :
    actualTargetTestStage R0 Ra H i K →ₗ[ℝ] ℝ :=
  (weakCoreAction (finiteNativeExteriorPreInner R0 Ra R2 H C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden) u).comp (targetStageInsertion R0 Ra H i K)

theorem targetWeakStageAction_cauchySchwarz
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
    (hden : ∀ a, ∀ x ∈ A.domain (chart a), 0 ≤ density a x)
    (i : A.Chart) (K : Set A.Model) (u : genuineTargetH0 R0 Ra R2 H C g chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden)
    (s : actualTargetTestStage R0 Ra H i K) :
    ‖targetWeakStageAction R0 Ra R2 H C g chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden i K u s‖ ≤
      ‖u‖ * ‖coreInsertion (finiteNativeExteriorPreInner R0 Ra R2 H C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden) (targetStageInsertion R0 Ra H i K s)‖ :=
  weakCoreAction_cauchySchwarz (finiteNativeExteriorPreInner R0 Ra R2 H C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden) u (targetStageInsertion R0 Ra H i K s)

theorem targetWeakStageAction_integral_readback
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
    (hden : ∀ a, ∀ x ∈ A.domain (chart a), 0 ≤ density a x)
    (i : A.Chart) (K : Set A.Model) (t : ActualNativeCores.Target A V B Ra H R0)
    (s : actualTargetTestStage R0 Ra H i K) :
    targetWeakStageAction R0 Ra R2 H C g chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden i K
      (coreInsertion (finiteNativeExteriorPreInner R0 Ra R2 H C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden) t) s =
      (finiteNativeExteriorPreInner R0 Ra R2 H C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden).inner t (targetStageInsertion R0 Ra H i K s) :=
  weakCoreAction_core_integral (finiteNativeExteriorPreInner R0 Ra R2 H C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden) t (targetStageInsertion R0 Ra H i K s)

variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}

/-- Production m=0 physical source integrand, evaluated only on smooth cores. -/
def sourceWeakCoreIntegrand (R1 : NativeOrderedTensorData A V B 1)
    (g : NativeMetricData A) (i : A.Chart) (K : Set A.Model)
    (t : ActualNativeCores.Source A V B R1)
    (s : nativeChartStage R1.toNativeLinearTransport i K) (j : A.Chart) (y : A.Model) : ℝ :=
  nativeOrderedPairing g j y (t.val j y) (s.val.val j y)

theorem sourceWeakCoreIntegrand_zeroJet (R1 : NativeOrderedTensorData A V B 1)
    (C : LocalConnectionCoefficients A V) (g : NativeMetricData A) (i : A.Chart) (K : Set A.Model)
    (t : ActualNativeCores.Source A V B R1)
    (s : nativeChartStage R1.toNativeLinearTransport i K) (j : A.Chart) (y : A.Model) :
    nativeJetPairing C g t s.val 0 j y = sourceWeakCoreIntegrand R1 g i K t s j y := by
  simp [nativeJetPairing, orderedCovariantTensorJet, sourceWeakCoreIntegrand]

theorem sourceWeakCoreIntegrand_fixed_support (R1 : NativeOrderedTensorData A V B 1)
    (g : NativeMetricData A) (i : A.Chart) (K : Set A.Model)
    (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (t : ActualNativeCores.Source A V B R1)
    (s : nativeChartStage R1.toNativeLinearTransport i K) :
    IsCompact (A.projection i '' K) ∧
    ∀ j y, y ∈ A.domain j → A.projection j y ∉ A.projection i '' K →
      sourceWeakCoreIntegrand R1 g i K t s j y = 0 := by
  obtain ⟨hcompact,hs⟩ := nativeChartStage_fixed_support R1.toNativeLinearTransport i K hK hKU s
  refine ⟨hcompact,?_⟩
  intro j y hy hout
  unfold sourceWeakCoreIntegrand
  rw [hs j y hy hout]
  simp [nativeOrderedPairing]

/-- Genuine target integrand retains the half-weighted SD term. -/
def targetWeakCoreIntegrand (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2)
    (H : NativeHodgeTwoData A V) (g : NativeMetricData A) (i : A.Chart) (K : Set A.Model)
    (t : ActualNativeCores.Target A V B Ra H R0)
    (s : actualTargetTestStage R0 Ra H i K) (j : A.Chart) (y : A.Model) : ℝ :=
  nativeOrderedPairing g j y (t.1.val j y) (s.1.val.val j y) + (1/2 : ℝ) *
    nativeOrderedPairing g j y
      ((alternatingCoreToOrdered Ra R2 t.2.val).val j y)
      ((alternatingCoreToOrdered Ra R2 s.2.val.val).val j y)

theorem targetWeakCoreIntegrand_fixed_support (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2) (R2 : NativeOrderedTensorData A V B 2)
    (H : NativeHodgeTwoData A V) (g : NativeMetricData A) (i : A.Chart) (K : Set A.Model)
    (hK : IsCompact K) (hKU : K ⊆ A.domain i)
    (t : ActualNativeCores.Target A V B Ra H R0)
    (s : actualTargetTestStage R0 Ra H i K) :
    IsCompact (A.projection i '' K) ∧
    ∀ j y, y ∈ A.domain j → A.projection j y ∉ A.projection i '' K →
      targetWeakCoreIntegrand R0 Ra R2 H g i K t s j y = 0 := by
  obtain ⟨hcompact,hs⟩ := nativeChartStage_fixed_support R0.toNativeLinearTransport i K hK hKU s.1
  refine ⟨hcompact,?_⟩
  intro j y hy hout
  have hsd : (alternatingCoreToOrdered Ra R2 s.2.val.val).val j y = 0 := by
    change (s.2.val.val.val j y).toContinuousMultilinearMap = 0
    rw [s.2.property.2 j y hy hout]
    rfl
  unfold targetWeakCoreIntegrand
  rw [hs j y hy hout,hsd]
  simp [nativeOrderedPairing]

open KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram in
/-- Production finite-coordinate expression of the weak integrand, using the
actual E01 native colour readout rather than a new free coefficient carrier. -/
def coefficientWeakPairing {q : ℕ} (B : NativeAdjointData A V)
    (g : NativeMetricData A) (i : A.Chart) (x : A.Model)
    (T U : NativeOrdered A.dimension q (V i)) : ℝ :=
  ∑ b : Fin q → Fin A.dimension, ∑ c : Fin q → Fin A.dimension,
    (∏ j, (metricGram (EuclideanSpace.basisFun (Fin A.dimension) ℝ).toBasis
      (g.tensor i x))⁻¹ (b j) (c j)) *
    inner ℝ (nativeColourReadout B i (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (b j)) T)
      (nativeColourReadout B i (fun j => EuclideanSpace.basisFun (Fin A.dimension) ℝ (c j)) U)

theorem nativeColourReadout_inner {q : ℕ} (B : NativeAdjointData A V)
    (i : A.Chart) (w z : Fin q → A.Model) (T U : NativeOrdered A.dimension q (V i)) :
    inner ℝ (nativeColourReadout B i w T) (nativeColourReadout B i z U) =
      inner ℝ (T w) (U z) := by
  let L := Geometry.GG37.nativeColour A V B i
  change inner ℝ (L (T w)) (L (U z)) = _
  have h := norm_add_sq_real (L (T w)) (L (U z))
  rw [← L.map_add, L.norm_map, L.norm_map, L.norm_map] at h
  have h0 := norm_add_sq_real (T w) (U z)
  linarith

theorem coefficientWeakPairing_eq_physical {q : ℕ} (B : NativeAdjointData A V)
    (g : NativeMetricData A) (i : A.Chart) (x : A.Model)
    (T U : NativeOrdered A.dimension q (V i)) :
    coefficientWeakPairing B g i x T U = nativeOrderedPairing g i x T U := by
  unfold coefficientWeakPairing nativeOrderedPairing
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro c hc
  rw [nativeColourReadout_inner]

end NativePhysicalWeakAction
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePhysicalWeakAction.weakCoreAction_injective
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePhysicalWeakAction.sourceWeakStageAction_cauchySchwarz
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePhysicalWeakAction.targetWeakStageAction_integral_readback

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePhysicalWeakAction.sourceWeakCoreIntegrand_zeroJet

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePhysicalWeakAction.sourceWeakCoreIntegrand_fixed_support

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePhysicalWeakAction.targetWeakCoreIntegrand_fixed_support

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePhysicalWeakAction.coefficientWeakPairing_eq_physical
