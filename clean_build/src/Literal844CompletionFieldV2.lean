import Range837CompletionReadback
import Completion837MapFormulas
import Actual841DensityHausdorffReadbackV2
import Outgoing843TypedDeckCostV2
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
    (f : A → M) (h : A → M')
open _root_.Topology Filter
def Literal844CompletionField : Prop :=
  ∃ (hf:Injective f) (hh:Injective h)
    (eq:∀ a b,ambientIntrinsic I G (range f) (f a) (f b)=ambientIntrinsic J G' (range h) (h a) (h b))
    (sep:∀ a b:range f,ambientIntrinsic I G (range f) a.val b.val=0→a=b),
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
    Continuous C ∧ Continuous C.symm ∧
    (∀ (v:ℕ→A) (z:UniformSpace.Completion (range f)), Tendsto (fun i=>((⟨f (v i),⟨v i,rfl⟩⟩:range f):UniformSpace.Completion (range f))) atTop (𝓝 z) →
      Tendsto (fun i=>((⟨h (v i),⟨v i,rfl⟩⟩:range h):UniformSpace.Completion (range h))) atTop (𝓝 (C z))) ∧
    (∀ (v:ℕ→A) (z:UniformSpace.Completion (range h)), Tendsto (fun i=>((⟨h (v i),⟨v i,rfl⟩⟩:range h):UniformSpace.Completion (range h))) atTop (𝓝 z) →
      Tendsto (fun i=>((⟨f (v i),⟨v i,rfl⟩⟩:range f):UniformSpace.Completion (range f))) atTop (𝓝 (C.symm z)))
theorem literal844_completion_field  (hf : Injective f) (hh : Injective h)
    (eq : ∀ a b,ambientIntrinsic I G (range f) (f a) (f b)=ambientIntrinsic J G' (range h) (h a) (h b))
    (sep : ∀a b:range f,ambientIntrinsic I G (range f) a.val b.val=0→a=b) : Literal844CompletionField I J G G' f h:=by
  refine ⟨hf,hh,eq,sep,?_⟩
  intro DA DB
  letI : EMetricSpace (range f) := DA
  letI : EMetricSpace (range h) := DB
  letI : UniformSpace (range f) := DA.toPseudoEMetricSpace.toUniformSpace
  letI : UniformSpace (range h) := DB.toPseudoEMetricSpace.toUniformSpace
  letI := canonicalCompletedIntrinsicEMetric DA
  letI := canonicalCompletedIntrinsicEMetric DB
  intro C
  have p:=range837_completion_representatives I J G G' f h hf hh eq sep
  refine ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2,?_,?_⟩
  · intro v z hz
    have t:=C.continuous.continuousAt.tendsto.comp hz
    exact t.congr (fun i=>p.1 (v i))
  · intro v z hz
    have t:=C.symm.continuous.continuousAt.tendsto.comp hz
    exact t.congr (fun i=>p.2.1 (v i))
#print axioms literal844_completion_field
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
