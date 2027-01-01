import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I03Exterior
import I06956ActualMetricProjection
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! Actual full-chart localization production prefix. Density and coefficient
frames are raw geometric inputs, not assumed isometries. Their original geometry
producers and all L2 change-of-variables/jet bounds remain open dependencies.
This file never evaluates an arbitrary H0 equivalence class pointwise. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeChartLocalization
open NativeFiniteJets NativeTargetJets NativeExteriorJets NativeSobolevCompletion NativeExteriorCompletion
universe u v w

/-- Literal sqrt-density coefficient localization on one actual fibre. -/
def localizeFibre {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (density : ℝ) (frame : E ≃L[ℝ] F) (u : E) : F :=
  Real.sqrt density • frame u

def unlocalizeFibre {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (density : ℝ) (frame : E ≃L[ℝ] F) (v : F) : E :=
  frame.symm ((Real.sqrt density)⁻¹ • v)

theorem unlocalize_localize {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (density : ℝ) (hpos : 0 < density) (frame : E ≃L[ℝ] F) (u : E) :
    unlocalizeFibre density frame (localizeFibre density frame u) = u := by
  have hs : Real.sqrt density ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
  simp [unlocalizeFibre, localizeFibre, smul_smul, hs]

theorem localize_unlocalize {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (density : ℝ) (hpos : 0 < density) (frame : E ≃L[ℝ] F) (v : F) :
    localizeFibre density frame (unlocalizeFibre density frame v) = v := by
  have hs : Real.sqrt density ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
  simp [unlocalizeFibre, localizeFibre, smul_smul, hs]

variable {M : Type u} [TopologicalSpace M] [T2Space M]
variable {A : NativeAtlasData M}
variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}

/-- This is the production source-body formula on the SAME full uniformizer. -/
def sourceCoreLocalization (R1 : NativeOrderedTensorData A V B 1)
    (i : A.Chart) {N : ℕ} (density : A.Model → ℝ)
    (frame : ∀ x : A.domain i, NativeOrdered A.dimension 1 (V i) ≃L[ℝ]
      EuclideanSpace ℝ (Fin N)) (s : ActualNativeCores.Source A V B R1)
    (x : A.domain i) : EuclideanSpace ℝ (Fin N) :=
  localizeFibre (density x) (frame x) (s.val i x)

abbrev genuineTargetFibre (H : NativeHodgeTwoData A V) (g : NativeMetricData A)
    (B : NativeAdjointData A V) (i : A.Chart) (x : A.domain i) :=
  KnotHolonomy.ContractRevision20261114.NormalizedTarget058.ExteriorTarget (V i)
    (Geometry.GG37.GenuineSDMetric A V H i x
      (Geometry.GG37.nativeMetricFrameCLE A g i x x.property)
      (Geometry.GG37.nativeColour A V B i))

/-- Scalar value and actual star-fixed tensor, with the genuine half-SD fibre metric. -/
def targetCoreValue (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2) (H : NativeHodgeTwoData A V)
    (g : NativeMetricData A) (i : A.Chart)
    (s : ActualNativeCores.Target A V B Ra H R0) (x : A.domain i) :
    genuineTargetFibre H g B i x :=
  ((s.1.val i x) Fin.elim0, ⟨s.2.val.val i x, s.2.property i x x.property⟩)

/-- Production target-body localization uses the genuine exterior metric fibre,
not the coefficient-one OrderedTarget presentation. -/
def targetCoreLocalization (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2) (H : NativeHodgeTwoData A V)
    (g : NativeMetricData A) (i : A.Chart) {N : ℕ} (density : A.Model → ℝ)
    (frame : ∀ x : A.domain i, genuineTargetFibre H g B i x ≃L[ℝ]
      EuclideanSpace ℝ (Fin N)) (s : ActualNativeCores.Target A V B Ra H R0)
    (x : A.domain i) : EuclideanSpace ℝ (Fin N) :=
  localizeFibre (density x) (frame x) (targetCoreValue R0 Ra H g i s x)

def sourceH0ChartRepresentative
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
    (i : A.Chart) {N : ℕ} (chartDensity : A.Model → ℝ)
    (coefficientFrame : ∀ x : A.domain i, NativeOrdered A.dimension 1 (V i) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (u : nativeSourceH0 R1 C g chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden)
    (f : A.domain i → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∃ s : ActualNativeCores.Source A V B R1,
    nativeSourceCoreInsertion R1 C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden s = u ∧ f = sourceCoreLocalization R1 i chartDensity coefficientFrame s

theorem sourceH0_localized_core_readback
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
    (i : A.Chart) {N : ℕ} (chartDensity : A.Model → ℝ)
    (coefficientFrame : ∀ x : A.domain i, NativeOrdered A.dimension 1 (V i) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (s : ActualNativeCores.Source A V B R1) :
    sourceH0ChartRepresentative R1 C g chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden i chartDensity coefficientFrame
      (nativeSourceCoreInsertion R1 C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden s) (sourceCoreLocalization R1 i chartDensity coefficientFrame s) ∧
    ‖nativeSourceCoreInsertion R1 C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden s‖ ^ 2 = (finiteNativeJetPreInner (Rq := R1) C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden).inner s s := by
  constructor
  · exact ⟨s, rfl, rfl⟩
  · exact coreInsertion_norm_sq (finiteNativeJetPreInner (Rq := R1) C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden) s

def targetH0ChartRepresentative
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
    (i : A.Chart) {N : ℕ} (chartDensity : A.Model → ℝ)
    (coefficientFrame : ∀ x : A.domain i, genuineTargetFibre H g B i x ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (u : genuineTargetH0 R0 Ra R2 H C g chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden)
    (f : A.domain i → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∃ s : ActualNativeCores.Target A V B Ra H R0,
    genuineTargetCoreInsertion R0 Ra R2 H C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden s = u ∧ f = targetCoreLocalization R0 Ra H g i chartDensity coefficientFrame s

theorem targetH0_localized_core_readback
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
    (i : A.Chart) {N : ℕ} (chartDensity : A.Model → ℝ)
    (coefficientFrame : ∀ x : A.domain i, genuineTargetFibre H g B i x ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (s : ActualNativeCores.Target A V B Ra H R0) :
    targetH0ChartRepresentative R0 Ra R2 H C g chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden i chartDensity coefficientFrame
      (genuineTargetCoreInsertion R0 Ra R2 H C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden s) (targetCoreLocalization R0 Ra H g i chartDensity coefficientFrame s) ∧
    ‖genuineTargetCoreInsertion R0 Ra R2 H C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden s‖ ^ 2 = (finiteNativeExteriorPreInner R0 Ra R2 H C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden).inner s s := by
  constructor
  · exact ⟨s, rfl, rfl⟩
  · exact coreInsertion_norm_sq (finiteNativeExteriorPreInner R0 Ra R2 H C g 0 chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden) s

/-- The literal density factor, before any geometric frame-isometry claim. -/
theorem localizeFibre_norm_sq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (density : ℝ) (hden : 0 ≤ density) (frame : E ≃L[ℝ] F) (u : E) :
    ‖localizeFibre density frame u‖ ^ 2 = density * ‖frame u‖ ^ 2 := by
  unfold localizeFibre
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg density),
    mul_pow, Real.sq_sqrt hden]

theorem sourceCoreLocalization_inverse (R1 : NativeOrderedTensorData A V B 1)
    (i : A.Chart) {N : ℕ} (density : A.Model → ℝ)
    (frame : ∀ x : A.domain i, NativeOrdered A.dimension 1 (V i) ≃L[ℝ]
      EuclideanSpace ℝ (Fin N)) (s : ActualNativeCores.Source A V B R1)
    (x : A.domain i) (hpos : 0 < density x) :
    unlocalizeFibre (density x) (frame x) (sourceCoreLocalization R1 i density frame s x) =
      s.val i x := unlocalize_localize (density x) hpos (frame x) (s.val i x)

theorem targetCoreLocalization_inverse (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2) (H : NativeHodgeTwoData A V)
    (g : NativeMetricData A) (i : A.Chart) {N : ℕ} (density : A.Model → ℝ)
    (frame : ∀ x : A.domain i, genuineTargetFibre H g B i x ≃L[ℝ]
      EuclideanSpace ℝ (Fin N)) (s : ActualNativeCores.Target A V B Ra H R0)
    (x : A.domain i) (hpos : 0 < density x) :
    unlocalizeFibre (density x) (frame x) (targetCoreLocalization R0 Ra H g i density frame s x) =
      targetCoreValue R0 Ra H g i s x :=
  unlocalize_localize (density x) hpos (frame x) (targetCoreValue R0 Ra H g i s x)

def sourceLocalizationLinearMap (R1 : NativeOrderedTensorData A V B 1)
    (i : A.Chart) {N : ℕ} (density : A.Model → ℝ)
    (frame : ∀ x : A.domain i, NativeOrdered A.dimension 1 (V i) ≃L[ℝ]
      EuclideanSpace ℝ (Fin N)) :
    ActualNativeCores.Source A V B R1 →ₗ[ℝ] (A.domain i → EuclideanSpace ℝ (Fin N)) where
  toFun := sourceCoreLocalization R1 i density frame
  map_add' := by
    intro s t
    funext x
    change Real.sqrt (density x) • (frame x) (s.val i x + t.val i x) = _
    rw [map_add, smul_add]
    rfl
  map_smul' := by
    intro r s
    funext x
    change Real.sqrt (density x) • (frame x) (r • s.val i x) = _
    rw [map_smul]
    change Real.sqrt (density x) • (r • (frame x) (s.val i x)) =
      r • (Real.sqrt (density x) • (frame x) (s.val i x))
    exact smul_comm _ _ _

def targetCoreValueLinearMap (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2) (H : NativeHodgeTwoData A V)
    (g : NativeMetricData A) (i : A.Chart) (x : A.domain i) :
    ActualNativeCores.Target A V B Ra H R0 →ₗ[ℝ] genuineTargetFibre H g B i x where
  toFun s := targetCoreValue R0 Ra H g i s x
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def targetLocalizationLinearMap (R0 : NativeOrderedTensorData A V B 0)
    (Ra : NativeAlternatingTensorData A V B 2) (H : NativeHodgeTwoData A V)
    (g : NativeMetricData A) (i : A.Chart) {N : ℕ} (density : A.Model → ℝ)
    (frame : ∀ x : A.domain i, genuineTargetFibre H g B i x ≃L[ℝ]
      EuclideanSpace ℝ (Fin N)) :
    ActualNativeCores.Target A V B Ra H R0 →ₗ[ℝ] (A.domain i → EuclideanSpace ℝ (Fin N)) where
  toFun := targetCoreLocalization R0 Ra H g i density frame
  map_add' := by
    intro s t
    funext x
    change Real.sqrt (density x) • (frame x) (targetCoreValueLinearMap R0 Ra H g i x (s+t)) = _
    rw [map_add, map_add, smul_add]
    rfl
  map_smul' := by
    intro r s
    funext x
    change Real.sqrt (density x) • (frame x) (targetCoreValueLinearMap R0 Ra H g i x (r • s)) = _
    rw [map_smul, map_smul]
    change Real.sqrt (density x) • (r • (frame x) (targetCoreValue R0 Ra H g i s x)) =
      r • (Real.sqrt (density x) • (frame x) (targetCoreValue R0 Ra H g i s x))
    exact smul_comm _ _ _

end NativeChartLocalization
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartLocalization.unlocalize_localize
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartLocalization.targetCoreValue

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartLocalization.sourceH0_localized_core_readback

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartLocalization.targetH0_localized_core_readback

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartLocalization.sourceLocalizationLinearMap

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartLocalization.targetLocalizationLinearMap

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartLocalization.localizeFibre_norm_sq

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeChartLocalization
universe u v
/-- Refined definition-only adapter. Frames have EXACTLY the original
localization API types. The laws below hold for every such frame, hence
in particular for the originally supplied smooth frames. This record does
not certify smoothness or assert analytic bounds. The density is fixed by
the indexed original metric, rather than a new scalar input. -/
structure I06Data {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
    (V : A.Chart → Type v) [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] (B : NativeAdjointData A V)
    (H : NativeHodgeTwoData A V) (g : NativeMetricData A) where
  sourceDimension : A.Chart → ℕ
  targetDimension : A.Chart → ℕ
  sourceFrame : ∀ i, ∀ x : A.domain i,
    NativeOrdered A.dimension 1 (V i) ≃L[ℝ] EuclideanSpace ℝ (Fin (sourceDimension i))
  targetFrame : ∀ i, ∀ x : A.domain i,
    genuineTargetFibre H g B i x ≃L[ℝ] EuclideanSpace ℝ (Fin (targetDimension i))
namespace I06
variable {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}
    {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
    {H : NativeHodgeTwoData A V} {g : NativeMetricData A}
/-- Direct bridge from the original supplied source/actual SD frames. -/
def actual (ns nt : A.Chart → ℕ)
    (fs : ∀ i, ∀ x : A.domain i,
      NativeOrdered A.dimension 1 (V i) ≃L[ℝ] EuclideanSpace ℝ (Fin (ns i)))
    (ft : ∀ i, ∀ x : A.domain i,
      genuineTargetFibre H g B i x ≃L[ℝ] EuclideanSpace ℝ (Fin (nt i))) :
    I06Data A V B H g := ⟨ns,nt,fs,ft⟩
abbrev density [T2Space M] (_D : I06Data A V B H g) := I06956.metricDensity g
abbrev chartDomain (_D : I06Data A V B H g) (i : A.Chart) := A.domain i
end I06
end KnotHolonomy.ContractRevision20261117.SourceForward0306
