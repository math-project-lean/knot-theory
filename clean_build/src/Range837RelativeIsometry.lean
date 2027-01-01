import Completion837ActualEquiv
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
def range837CoordinateEquiv {A M M' : Type*} (f:A→M) (h:A→M')
    (hf:Injective f) (hh:Injective h) : range f ≃ range h :=
  (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective h hh)

theorem range837_coordinate_readback {A M M' : Type*} (f:A→M) (h:A→M')
    (hf:Injective f) (hh:Injective h) :
    (∀ z:range f,(range837CoordinateEquiv f h hf hh z).val=h ((Equiv.ofInjective f hf).symm z)) ∧
    (∀ z:range h,((range837CoordinateEquiv f h hf hh).symm z).val=f ((Equiv.ofInjective h hh).symm z)) := ⟨fun _=>rfl,fun _=>rfl⟩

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

@[instance_reducible] def range837SourceEMetric : EMetricSpace (range f) :=
  { intrinsic805PseudoEMetric I G (range f) with
    eq_of_edist_eq_zero := fun {a b} z=>sep a b z }

include hf hh eq sep in
 theorem range837_target_separates (a b:range h)
    (zero:ambientIntrinsic J G' (range h) a.val b.val=0) : a=b := by
  obtain ⟨a,⟨u,rfl⟩⟩ := a
  obtain ⟨b,⟨v,rfl⟩⟩ := b
  have s := sep ⟨f u,⟨u,rfl⟩⟩ ⟨f v,⟨v,rfl⟩⟩ ((eq u v).trans zero)
  have uv := hf (congrArg Subtype.val s)
  subst v
  rfl

@[instance_reducible] def range837TargetEMetric : EMetricSpace (range h) :=
  { intrinsic805PseudoEMetric J G' (range h) with
    eq_of_edist_eq_zero := fun {a b} z=>range837_target_separates I J G G' f h hf hh eq sep a b z }

def range837RelativeIsometry :
    letI := range837SourceEMetric I G f sep
    letI := range837TargetEMetric I J G G' f h hf hh eq sep
    range f ≃ᵢ range h := by
  letI := range837SourceEMetric I G f sep
  letI := range837TargetEMetric I J G G' f h hf hh eq sep
  refine ⟨range837CoordinateEquiv f h hf hh,?_⟩
  intro x y
  change ambientIntrinsic J G' (range h) (h ((Equiv.ofInjective f hf).symm x)) (h ((Equiv.ofInjective f hf).symm y))=
    ambientIntrinsic I G (range f) x.val y.val
  rw [←eq]
  rw [show f ((Equiv.ofInjective f hf).symm x)=x.val from congrArg Subtype.val ((Equiv.ofInjective f hf).apply_symm_apply x)]
  rw [show f ((Equiv.ofInjective f hf).symm y)=y.val from congrArg Subtype.val ((Equiv.ofInjective f hf).apply_symm_apply y)]
#print axioms range837RelativeIsometry
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
