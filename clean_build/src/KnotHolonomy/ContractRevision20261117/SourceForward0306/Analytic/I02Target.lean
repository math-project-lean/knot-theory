import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02Quotient

/-! Same fixed unit I02, actual scalar-plus-self-dual target specialization.
No replacement of the target by unrestricted sixteen-component tensors. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeTargetJets
open NativeFiniteJets
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
variable {A : NativeAtlasData M}

/-- Forget alternation only through its actual bounded linear inclusion. -/
def alternatingToOrdered {d q : ℕ} {V : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NativeAlternating d q V →L[ℝ] NativeOrdered d q V :=
  LinearMap.mkContinuous
    { toFun := fun T => T.toContinuousMultilinearMap
      map_add' := by intros; rfl
      map_smul' := by intros; rfl } 1 (by
        intro T
        change ‖T.toContinuousMultilinearMap‖ ≤ 1 * ‖T‖
        simpa using (le_refl ‖T‖))

variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}

def alternatingCoreToOrdered {q : ℕ}
    (Ra : NativeAlternatingTensorData A V B q)
    (Ro : NativeOrderedTensorData A V B q) :
    NativeCompactCore.Core A (fun i => NativeAlternating A.dimension q (V i))
      Ra.toNativeLinearTransport →ₗ[ℝ]
    NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      Ro.toNativeLinearTransport where
  toFun s := ⟨fun i x => (s.val i x).toContinuousMultilinearMap, by
    constructor
    · intro i
      exact (alternatingToOrdered (d := A.dimension) (q := q) (V := V i)).contDiff.comp_contDiffOn
        (s.property.1 i)
    constructor
    · constructor
      · intro i g x hx
        ext w
        change (s.val i (A.deck i g x)) w =
          (Ro.toNativeLinearTransport.deck i g x (s.val i x).toContinuousMultilinearMap) w
        rw [s.property.2.1.1 i g x hx, Ra.deck_apply i g x hx, Ro.deck_apply i g x hx]
        rfl
      · intro a x hx
        ext w
        change (s.val (A.targetChart a) (A.arrow a x)) w =
          (Ro.toNativeLinearTransport.overlap a x (s.val (A.sourceChart a) x).toContinuousMultilinearMap) w
        rw [s.property.2.1.2 a x hx, Ra.overlap_apply a x hx, Ro.overlap_apply a x hx]
        rfl
    constructor
    · rcases s.property.2.2.1 with ⟨K,hK,hSupp⟩
      refine ⟨K,hK,?_⟩
      intro i x hx houtside
      change (s.val i x).toContinuousMultilinearMap = 0
      rw [hSupp i x hx houtside]
      rfl
    · intro i x hx
      change (s.val i x).toContinuousMultilinearMap = 0
      rw [s.property.2.2.2 i x hx]
      rfl⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

/-- Pullback uses the proved linear inclusion, not a norm-comparison premise. -/
def pullbackPreInner {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (form : PreInnerProductSpace.Core ℝ F)
    (L : E →ₗ[ℝ] F) : PreInnerProductSpace.Core ℝ E where
  inner x y := form.inner (L x) (L y)
  conj_inner_symm x y := form.conj_inner_symm (L x) (L y)
  re_inner_nonneg x := form.re_inner_nonneg (L x)
  add_left := by intro x y z; rw [map_add]; exact form.add_left _ _ _
  smul_left := by intro x y r; rw [map_smul]; exact form.smul_left _ _ _

def productPreInner {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : PreInnerProductSpace.Core ℝ E)
    (f : PreInnerProductSpace.Core ℝ F) : PreInnerProductSpace.Core ℝ (E × F) where
  inner x y := e.inner x.1 y.1 + f.inner x.2 y.2
  conj_inner_symm := by
    intro x y
    change e.inner y.1 x.1 + f.inner y.2 x.2 = e.inner x.1 y.1 + f.inner x.2 y.2
    rw [← e.conj_inner_symm x.1 y.1, ← f.conj_inner_symm x.2 y.2]
    rfl
  re_inner_nonneg := by
    intro x
    change 0 ≤ e.inner x.1 x.1 + f.inner x.2 x.2
    exact add_nonneg (e.re_inner_nonneg x.1) (f.re_inner_nonneg x.2)
  add_left := by
    intro x y z
    change e.inner (x.1+y.1) z.1 + f.inner (x.2+y.2) z.2 = _
    rw [e.add_left, f.add_left]
    ring
  smul_left := by
    intro x y r
    change e.inner (r • x.1) y.1 + f.inner (r • x.2) y.2 = _
    rw [e.smul_left, f.smul_left]
    change r * e.inner x.1 y.1 + r * f.inner x.2 y.2 = r * _
    ring

/-- Same scalar-plus-genuine-SD core and actual finite jet integral norm.
The SD component is restricted before quotient/completion, not replaced by all tensors. -/
def finiteNativeTargetPreInner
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
  productPreInner
    (finiteNativeJetPreInner (Rq := R0) C g m chart cutoff density μ
      hA hΓ hc hcompact hsub hd hcut hden)
    (pullbackPreInner
      (finiteNativeJetPreInner (Rq := R2) C g m chart cutoff density μ
        hA hΓ hc hcompact hsub hd hcut hden)
      ((alternatingCoreToOrdered Ra R2).comp
        (ActualNativeCores.selfDualSubmodule A V B Ra H).subtype))

end NativeTargetJets
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeTargetJets.alternatingCoreToOrdered

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeTargetJets.finiteNativeTargetPreInner
