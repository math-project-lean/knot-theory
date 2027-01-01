import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09OrientedMeasurableTransfer
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC09SetIntegralInside
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Function MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09

variable {X E : Type*}

def overlapTarget (e f : PartialEquiv X E) : Set E := e.target ∩ e.symm ⁻¹' f.source
def overlapChange (e f : PartialEquiv X E) : E → E := f ∘ e.symm

theorem overlapChange_injective (e f : PartialEquiv X E) :
    InjOn (overlapChange e f) (overlapTarget e f) := by
  intro x hx y hy h
  have he : e.symm x = e.symm y := f.injOn hx.2 hy.2 h
  simpa only [e.right_inv hx.1,e.right_inv hy.1] using congrArg e he

theorem overlapChange_image (e f : PartialEquiv X E) :
    overlapChange e f '' overlapTarget e f = overlapTarget f e := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hc : f.symm (f (e.symm x)) = e.symm x := f.left_inv hx.2
    refine ⟨f.map_source hx.2,?_⟩
    change f.symm (f (e.symm x)) ∈ e.source
    rw [hc]
    exact e.map_target hx.1
  · intro hy
    refine ⟨e (f.symm y), ⟨e.map_source hy.2,?_⟩,?_⟩
    · change e.symm (e (f.symm y)) ∈ f.source
      rw [e.left_inv hy.2]
      exact f.map_target hy.1
    · change f (e.symm (e (f.symm y))) = y
      rw [e.left_inv hy.2, f.right_inv hy.1]

theorem overlapTarget_measurable [TopologicalSpace X] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (e f : PartialEquiv X E) (hE : MeasurableSet e.target)
    (hi : ContinuousOn e.symm e.target) (ho : IsOpen f.source) :
    MeasurableSet (overlapTarget e f) := by
  let P : Set e.target := (fun p => e.symm p.val) ⁻¹' f.source
  have hP : IsOpen P := ho.preimage (continuousOn_iff_continuous_domRestrict.mp hi)
  have he : Subtype.val '' P = overlapTarget e f := by
    ext z
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨q.property,hq⟩
    · exact fun hz => ⟨⟨z,hz.1⟩,hz.2,rfl⟩
  rw [← he]
  exact (MeasurableEmbedding.subtype_coe hE).measurableSet_image' hP.measurableSet

theorem integral_target_eq_overlap [MeasurableSpace E] (μ : Measure E)
    (e f : PartialEquiv X E) (hE : MeasurableSet e.target) (hU : MeasurableSet (overlapTarget e f))
    (g : E → ℂ) (hz : ∀ z ∈ e.target, e.symm z ∉ f.source → g z = 0) :
    (∫ z in e.target, g z ∂μ) = ∫ z in overlapTarget e f, g z ∂μ := by
  have he : EqOn g ((overlapTarget e f).indicator g) e.target := by
    intro z hzE
    by_cases h : e.symm z ∈ f.source
    · exact (indicator_of_mem (show z ∈ overlapTarget e f from ⟨hzE,h⟩) g).symm
    · rw [indicator_of_notMem (show z ∉ overlapTarget e f from fun h' => h h'.2)]
      exact hz z hzE h
  rw [setIntegral_congr_fun hE he,setIntegral_inside_indicator μ hU hE inter_subset_left]

#print axioms overlapChange_injective
#print axioms overlapChange_image
#print axioms overlapTarget_measurable
#print axioms integral_target_eq_overlap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC09
