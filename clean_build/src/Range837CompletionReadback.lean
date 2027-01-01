import Range837RelativeIsometry
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M E' H' M' A : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold J ∞ M']
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (G' : ∀ q : M',TangentSpace J q →L[ℝ] TangentSpace J q →L[ℝ] ℝ)
    (f : A → M) (h : A → M') (hf : Injective f) (hh : Injective h)
    (eq : ∀ a b,ambientIntrinsic I G (range f) (f a) (f b)=ambientIntrinsic J G' (range h) (h a) (h b))
    (sep : ∀a b:range f,ambientIntrinsic I G (range f) a.val b.val=0→a=b)

def range837CompletionIsometry :
    let DA := range837SourceEMetric I G f sep
    let DB := range837TargetEMetric I J G G' f h hf hh eq sep
    letI : EMetricSpace (range f) := DA
    letI : EMetricSpace (range h) := DB
    letI : UniformSpace (range f) := DA.toPseudoEMetricSpace.toUniformSpace
    letI : UniformSpace (range h) := DB.toPseudoEMetricSpace.toUniformSpace
    letI := canonicalCompletedIntrinsicEMetric DA
    letI := canonicalCompletedIntrinsicEMetric DB
    UniformSpace.Completion (range f) ≃ᵢ UniformSpace.Completion (range h) := by
  intro DA DB
  letI : EMetricSpace (range f) := DA
  letI : EMetricSpace (range h) := DB
  letI : UniformSpace (range f) := DA.toPseudoEMetricSpace.toUniformSpace
  letI : UniformSpace (range h) := DB.toPseudoEMetricSpace.toUniformSpace
  letI := canonicalCompletedIntrinsicEMetric DA
  letI := canonicalCompletedIntrinsicEMetric DB
  exact completion837IsometryEquiv (range837RelativeIsometry I J G G' f h hf hh eq sep)

theorem range837_completion_representatives :
    let DA := range837SourceEMetric I G f sep
    let DB := range837TargetEMetric I J G G' f h hf hh eq sep
    letI : EMetricSpace (range f) := DA
    letI : EMetricSpace (range h) := DB
    letI : UniformSpace (range f) := DA.toPseudoEMetricSpace.toUniformSpace
    letI : UniformSpace (range h) := DB.toPseudoEMetricSpace.toUniformSpace
    letI := canonicalCompletedIntrinsicEMetric DA
    letI := canonicalCompletedIntrinsicEMetric DB
    let C := range837CompletionIsometry I J G G' f h hf hh eq sep
    (∀ a:A,C (⟨f a,⟨a,rfl⟩⟩ : range f)=(⟨h a,⟨a,rfl⟩⟩ : range h)) ∧
    (∀ a:A,C.symm (⟨h a,⟨a,rfl⟩⟩ : range h)=(⟨f a,⟨a,rfl⟩⟩ : range f)) ∧
    (∀ z:UniformSpace.Completion (range f),C.symm (C z)=z) ∧
    (∀ z:UniformSpace.Completion (range h),C (C.symm z)=z) ∧
    Continuous C ∧ Continuous C.symm := by
  intro DA DB
  letI : EMetricSpace (range f) := DA
  letI : EMetricSpace (range h) := DB
  letI : UniformSpace (range f) := DA.toPseudoEMetricSpace.toUniformSpace
  letI : UniformSpace (range h) := DB.toPseudoEMetricSpace.toUniformSpace
  letI := canonicalCompletedIntrinsicEMetric DA
  letI := canonicalCompletedIntrinsicEMetric DB
  intro C
  have rb := completion837_coe_readback (range837RelativeIsometry I J G G' f h hf hh eq sep)
  refine ⟨?_,?_,C.symm_apply_apply,C.apply_symm_apply,C.continuous,C.symm.continuous⟩
  · intro a
    rw [show C (⟨f a,⟨a,rfl⟩⟩ : range f)=
      ((range837RelativeIsometry I J G G' f h hf hh eq sep) ⟨f a,⟨a,rfl⟩⟩ : UniformSpace.Completion (range h)) from rb.1 _]
    congr 1
    change (Equiv.ofInjective h hh) ((Equiv.ofInjective f hf).symm ((Equiv.ofInjective f hf) a))=(Equiv.ofInjective h hh) a
    rw [Equiv.symm_apply_apply]
  · intro a
    rw [show C.symm (⟨h a,⟨a,rfl⟩⟩ : range h)=
      ((range837RelativeIsometry I J G G' f h hf hh eq sep).symm ⟨h a,⟨a,rfl⟩⟩ : UniformSpace.Completion (range f)) from rb.2.1 _]
    congr 1
    change (Equiv.ofInjective f hf) ((Equiv.ofInjective h hh).symm ((Equiv.ofInjective h hh) a))=(Equiv.ofInjective f hf) a
    rw [Equiv.symm_apply_apply]
#print axioms range837CompletionIsometry
#print axioms range837_completion_representatives
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
