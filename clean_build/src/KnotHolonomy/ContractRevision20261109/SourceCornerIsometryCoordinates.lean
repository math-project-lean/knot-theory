import KnotHolonomy.ContractRevision20261109.SourceMetricIsometryChart
import KnotHolonomy.ContractRevision20261109.SourceCornerModelDerivative
import Mathlib.MeasureTheory.Function.Jacobian

/-! The literal coordinate map of a smooth isometry on the actual
corner overlap. Its inverse image, range and within derivative retain
the full model range, including all boundary points. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Bundle MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCornerIsometryCoordinates
open SourceMetricIsometryChart SourceIntrinsicChartJacobian SourceCornerModelDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def isometryChartOverlap (f : M ≃ₜ M) (p q : M) : Set H :=
  (chartAt H p).target ∩ (f ∘ (chartAt H p).symm) ⁻¹' (chartAt H q).source

def cornerIsometryDomain (f : M ≃ₜ M) (p q : M) : Set E := I '' isometryChartOverlap f p q

def cornerIsometryMap (f : M ≃ₜ M) (p q : M) : E → E :=
  modelCoordinateMap I (metricIsometryChart f p q)

def cornerIsometryDerivative (f : M ≃ₜ M) (p q : M) (w : E) : E →L[ℝ] E :=
  modelCoordinateDerivative I (metricIsometryChart f p q) (I.symm w)

theorem isometryChartOverlap_isOpen (f : M ≃ₜ M) (p q : M) :
    IsOpen (isometryChartOverlap (H := H) f p q) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hp := (chartAt H p).open_target.mem_nhds hz.1
  have hi := f.continuous.continuousAt.comp ((chartAt H p).continuousOn_symm.continuousAt hp)
  exact inter_mem hp (hi.eventually ((chartAt H q).open_source.mem_nhds hz.2))

theorem cornerIsometryDomain_measurable [MeasurableSpace E] [BorelSpace E]
    (f : M ≃ₜ M) (p q : M) : MeasurableSet (cornerIsometryDomain I f p q) := by
  rw [cornerIsometryDomain,I.image_eq]
  exact ((isometryChartOverlap_isOpen (H := H) f p q).preimage I.continuous_symm).measurableSet.inter
    I.isClosed_range.measurableSet

theorem cornerIsometryDomain_subset_range (f : M ≃ₜ M) (p q : M) :
    cornerIsometryDomain I f p q⊆range I := by
  rintro w ⟨z,hz,rfl⟩
  exact mem_range_self z

theorem cornerIsometryMap_at_model (f : M ≃ₜ M) (p q : M) (z : H) :
    cornerIsometryMap I f p q (I z)=I (metricIsometryChart f p q z) := by
  simp [cornerIsometryMap,modelCoordinateMap]

theorem cornerIsometry_hasFDerivWithinAt (f : M ≃ₜ M) (hf : ContMDiff I I ∞ f)
    (p q : M) (w : E) (hw : w∈cornerIsometryDomain I f p q) :
    HasFDerivWithinAt (cornerIsometryMap I f p q) (cornerIsometryDerivative I f p q w)
      (cornerIsometryDomain I f p q) w := by
  rcases hw with ⟨z,hz,rfl⟩
  have hps := (contMDiffOn_chart_symm (I := I) (x := p) (n := ∞)).contMDiffAt
    ((chartAt H p).open_target.mem_nhds hz.1)
  have hfp := (hf ((chartAt H p).symm z)).comp z hps
  have hqs := (contMDiffOn_chart (I := I) (x := q) (n := ∞)).contMDiffAt
    ((chartAt H q).open_source.mem_nhds hz.2)
  have hF : ContMDiffAt I I ∞ (metricIsometryChart f p q) z := hqs.comp z hfp
  simpa [cornerIsometryMap,cornerIsometryDerivative] using
    modelCoordinate_hasFDerivWithinAt_mono I (metricIsometryChart f p q) z
      (hF.mdifferentiableAt (by simp)) (cornerIsometryDomain I f p q)
      (cornerIsometryDomain_subset_range I f p q)

theorem cornerIsometryMap_injOn (f : M ≃ₜ M) (p q : M) :
    InjOn (cornerIsometryMap I f p q) (cornerIsometryDomain I f p q) := by
  rintro w ⟨z,hz,rfl⟩ w' ⟨z',hz',rfl⟩ he
  rw [cornerIsometryMap_at_model,cornerIsometryMap_at_model] at he
  have hF := I.injective he
  have hi : f ((chartAt H p).symm z)=f ((chartAt H p).symm z') :=
    (chartAt H q).injOn hz.2 hz'.2 hF
  exact congrArg I ((chartAt H p).symm.injOn hz.1 hz'.1 (f.injective hi))

theorem metricIsometryChart_mem_inverse_overlap (f : M ≃ₜ M) (p q : M) (z : H)
    (hz : z∈isometryChartOverlap f p q) :
    metricIsometryChart f p q z∈isometryChartOverlap f.symm q p := by
  have hq : f ((chartAt H p).symm z)∈(chartAt H q).source := hz.2
  refine ⟨(chartAt H q).map_source hq,?_⟩
  change f.symm ((chartAt H q).symm (metricIsometryChart f p q z))∈(chartAt H p).source
  rw [metricIsometryChart,Function.comp_apply,Function.comp_apply,(chartAt H q).left_inv hq,
    f.symm_apply_apply]
  exact (chartAt H p).map_target hz.1

theorem metricIsometryChart_inverse (f : M ≃ₜ M) (p q : M) (z : H)
    (hz : z∈isometryChartOverlap f p q) :
    metricIsometryChart f.symm q p (metricIsometryChart f p q z)=z := by
  have hq : f ((chartAt H p).symm z)∈(chartAt H q).source := hz.2
  simp only [metricIsometryChart,Function.comp_apply]
  rw [(chartAt H q).left_inv hq,f.symm_apply_apply,(chartAt H p).right_inv hz.1]

theorem cornerIsometryMap_image (f : M ≃ₜ M) (p q : M) :
    cornerIsometryMap I f p q '' cornerIsometryDomain I f p q=
      cornerIsometryDomain I f.symm q p := by
  apply Subset.antisymm
  · rintro w ⟨v,⟨z,hz,rfl⟩,rfl⟩
    rw [cornerIsometryMap_at_model]
    exact ⟨metricIsometryChart f p q z,metricIsometryChart_mem_inverse_overlap f p q z hz,rfl⟩
  · rintro w ⟨z,hz,rfl⟩
    refine ⟨I (metricIsometryChart f.symm q p z),
      ⟨metricIsometryChart f.symm q p z,metricIsometryChart_mem_inverse_overlap f.symm q p z hz,rfl⟩,?_⟩
    rw [cornerIsometryMap_at_model]
    simpa only [Homeomorph.symm_symm] using congrArg I (metricIsometryChart_inverse f.symm q p z hz)

#print axioms cornerIsometry_hasFDerivWithinAt
#print axioms cornerIsometryMap_image
end KnotHolonomy.ContractRevision20261109.SourceCornerIsometryCoordinates
