import KnotHolonomy.ContractRevision20261109.SourceCornerChartImageMeasure
import KnotHolonomy.ContractRevision20261109.SourceInteriorEuclideanCharts

/-! Borel coordinate domains for arbitrary measurable subsets of an
actual interior chart. Global totalized chart maps are not presumed
measurable outside their true source or target. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCornerChartBorelSet
open SourceCornerChartMeasure SourceInteriorEuclideanCharts

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

theorem partialHomeomorph_target_preimage_measurable (e : OpenPartialHomeomorph X Y)
    (A : Set X) (hA : MeasurableSet A) :
    MeasurableSet (e.target ∩ e.symm ⁻¹' A) := by
  have hc : Continuous (fun y : e.target => e.symm y.val) :=
    continuousOn_iff_continuous_domRestrict.mp e.continuousOn_symm
  have hm := hA.preimage hc.measurable
  have hi := e.open_target.isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr hm
  have he : (Subtype.val : e.target → Y) '' ((fun y : e.target => e.symm y.val) ⁻¹' A) =
      e.target ∩ e.symm ⁻¹' A := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property,hz⟩
    · intro hy
      exact ⟨⟨y,hy.1⟩,hy.2,rfl⟩
  rwa [he] at hi

theorem partialHomeomorph_inverse_image_target_preimage (e : OpenPartialHomeomorph X Y)
    (A : Set X) (hA : A⊆e.source) :
    e.symm '' (e.target ∩ e.symm ⁻¹' A)=A := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy.2
  · intro hx
    exact ⟨e x,⟨e.map_source (hA hx),by change e.symm (e x)∈A; rwa [e.left_inv (hA hx)]⟩,e.left_inv (hA hx)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [MeasurableSpace M] [BorelSpace M]

theorem euclideanChart_target_subset_cornerChartTarget (p : M) :
    (euclideanChart I p).target⊆cornerChartTarget I p := by
  intro w hw
  exact ⟨I.symm w,hw.2,I.right_inv (interior_subset hw.1)⟩

theorem cornerChartPoint_image_borel_domain (p : M)
    (A : Set M) (hA : MeasurableSet A) (hAs : A⊆(euclideanChart I p).source) :
    ∃ Q : Set E,MeasurableSet Q ∧ Q⊆cornerChartTarget I p ∧
      Q⊆interior (range I) ∧ cornerChartPoint I p '' Q=A := by
  let e := euclideanChart I p
  refine ⟨e.target∩e.symm ⁻¹' A,partialHomeomorph_target_preimage_measurable e A hA,?_,?_,?_⟩
  · intro w hw
    exact euclideanChart_target_subset_cornerChartTarget I p hw.1
  · intro w hw
    exact hw.1.1
  · exact partialHomeomorph_inverse_image_target_preimage e A hAs

#print axioms cornerChartPoint_image_borel_domain
end KnotHolonomy.ContractRevision20261109.SourceCornerChartBorelSet
