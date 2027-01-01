import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02Target

/-! Genuine exterior target metric. I02Target's coefficient-one form remains
an explicitly ordered presentation. The exterior norm has coefficient 1/2 on
EVERY SD tensor jet, exactly as the adopted GG37 normalization energy law. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeExteriorJets
open NativeFiniteJets NativeTargetJets
universe u v

/-- Half of the ordered SD jet pairing, not a new norm assumption. -/
def halfPreInner {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : PreInnerProductSpace.Core ℝ E) : PreInnerProductSpace.Core ℝ E where
  inner x y := (1/2 : ℝ) * form.inner x y
  conj_inner_symm := by
    intro x y
    change (1/2 : ℝ) * form.inner y x = (1/2 : ℝ) * form.inner x y
    have h := form.conj_inner_symm x y
    change form.inner y x = form.inner x y at h
    rw [h]
  re_inner_nonneg := by
    intro x
    change 0 ≤ (1/2 : ℝ) * form.inner x x
    exact mul_nonneg (by norm_num) (form.re_inner_nonneg x)
  add_left := by intro x y z; rw [form.add_left]; ring
  smul_left := by
    intro x y r
    rw [form.smul_left]
    change (1/2 : ℝ) * (r * form.inner x y) = r * ((1/2 : ℝ) * form.inner x y)
    ring

def genuineProductPreInner {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : PreInnerProductSpace.Core ℝ E)
    (f : PreInnerProductSpace.Core ℝ F) : PreInnerProductSpace.Core ℝ (E × F) :=
  productPreInner e (halfPreInner f)

theorem genuineProductPreInner_apply {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : PreInnerProductSpace.Core ℝ E)
    (f : PreInnerProductSpace.Core ℝ F) (s t : E × F) :
    (genuineProductPreInner e f).inner s t =
      e.inner s.1 t.1 + (1/2 : ℝ) * f.inner s.2 t.2 := rfl

theorem preInner_smul_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    (form : PreInnerProductSpace.Core ℝ E) (r : ℝ) (x : E) :
    form.inner (r • x) (r • x) = r^2 * form.inner x x := by
  have h := form.conj_inner_symm (r • x) x
  change form.inner x (r • x) = form.inner (r • x) x at h
  rw [form.smul_left, h, form.smul_left]
  change r * (r * form.inner x x) = r^2 * form.inner x x
  ring

/-- The literal (-scalar,sqrt(2) SD) normalization, on the SAME core. -/
def normalizeCore {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] : (E × F) →ₗ[ℝ] (E × F) where
  toFun p := (-p.1, Real.sqrt 2 • p.2)
  map_add' := by intro x y; ext <;> simp [smul_add, add_comm]
  map_smul' := by intro r x; ext <;> simp [smul_smul, mul_comm]

theorem normalizeCore_energy {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : PreInnerProductSpace.Core ℝ E)
    (f : PreInnerProductSpace.Core ℝ F) (p : E × F) :
    (genuineProductPreInner e f).inner (normalizeCore p) (normalizeCore p) =
      (productPreInner e f).inner p p := by
  change e.inner (-p.1) (-p.1) + (1/2 : ℝ) *
    f.inner (Real.sqrt 2 • p.2) (Real.sqrt 2 • p.2) = e.inner p.1 p.1 + f.inner p.2 p.2
  rw [show -p.1 = (-1 : ℝ) • p.1 by simp, preInner_smul_self,
    preInner_smul_self, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

variable {M : Type u} [TopologicalSpace M] [T2Space M]
variable {A : NativeAtlasData M}

/-- Same scalar-plus-genuine-SD core and actual finite jet integral norm.
The SD component is restricted before quotient/completion, not replaced by all tensors. -/
def finiteNativeExteriorPreInner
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
    PreInnerProductSpace.Core ℝ (ActualNativeCores.Target A V B Ra H R0) :=
  genuineProductPreInner
    (finiteNativeJetPreInner (Rq := R0) C g m chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden)
    (pullbackPreInner
      (finiteNativeJetPreInner (Rq := R2) C g m chart cutoff density μ
        hA hΓ hc hcompact hsub hd hcut hden)
      ((alternatingCoreToOrdered Ra R2).comp
        (ActualNativeCores.selfDualSubmodule A V B Ra H).subtype))


open KnotHolonomy.ContractRevision20261114.NormalizedTarget058 in
/-- Direct readback of the adopted pointwise normalization, in half-form notation. -/
theorem adopted_pointwise_half_energy
    (V : A.Chart → Type v) [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] (H : NativeHodgeTwoData A V)
    (i : A.Chart) (x : A.Model) (e : A.Model ≃L[ℝ] A.Model)
    (colour : V i ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (p : OrderedTarget (V i) (Geometry.GG37.GenuineSDMetric A V H i x e colour)) :
    ‖(Geometry.GG37.pointwiseMetricNormalization A V H i x e colour p).1‖^2 +
      (1/2 : ℝ) * ‖(Geometry.GG37.pointwiseMetricNormalization A V H i x e colour p).2‖^2 =
      ‖(WithLp.ofLp p).1‖^2 + ‖(WithLp.ofLp p).2‖^2 := by
  have h := Geometry.GG37.pointwiseMetricNormalization_energy A V H i x e colour p
  linarith

end NativeExteriorJets
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeExteriorJets.finiteNativeExteriorPreInner
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeExteriorJets.normalizeCore_energy

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeExteriorJets.adopted_pointwise_half_energy
