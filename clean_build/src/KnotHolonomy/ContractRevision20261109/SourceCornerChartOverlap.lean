import KnotHolonomy.ContractRevision20261109.SourceCornerModelDerivative
import Mathlib.MeasureTheory.Function.Jacobian

/-! The literal extended transition on the full chart overlap. Its domain
is the image in the original model range, not an open replacement. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Bundle MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCornerChartOverlap
open SourceChartDensityTransition SourceIntrinsicChartJacobian SourceCornerModelDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def chartOverlap (p q : M) : Set H :=
  (chartAt H p).target ∩ (chartAt H p).symm ⁻¹' (chartAt H q).source

def cornerChartDomain (p q : M) : Set E := I '' chartOverlap p q

def cornerChartMap (p q : M) : E → E :=
  modelCoordinateMap I (metricChartTransition p q)

def cornerChartDerivative (p q : M) (w : E) : E →L[ℝ] E :=
  modelCoordinateDerivative I (metricChartTransition p q) (I.symm w)

theorem chartOverlap_isOpen (p q : M) : IsOpen (chartOverlap (H := H) p q) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hp := (chartAt H p).open_target.mem_nhds hz.1
  have hi := (chartAt H p).continuousOn_symm.continuousAt hp
  exact inter_mem hp (hi.eventually ((chartAt H q).open_source.mem_nhds hz.2))

theorem cornerChartDomain_measurable [MeasurableSpace E] [BorelSpace E]
    (p q : M) : MeasurableSet (cornerChartDomain I p q) := by
  rw [cornerChartDomain,I.image_eq]
  exact ((chartOverlap_isOpen (H := H) p q).preimage I.continuous_symm).measurableSet.inter
    I.isClosed_range.measurableSet

theorem cornerChartDomain_subset_range (p q : M) : cornerChartDomain I p q⊆range I := by
  rintro w ⟨z,hz,rfl⟩
  exact mem_range_self z

theorem cornerChartMap_at_model (p q : M) (z : H) :
    cornerChartMap I p q (I z)=I (metricChartTransition p q z) := by
  simp [cornerChartMap,modelCoordinateMap]

theorem cornerChart_hasFDerivWithinAt (p q : M) (w : E)
    (hw : w∈cornerChartDomain I p q) :
    HasFDerivWithinAt (cornerChartMap I p q) (cornerChartDerivative I p q w)
      (cornerChartDomain I p q) w := by
  rcases hw with ⟨z,hz,rfl⟩
  have hps := (contMDiffOn_chart_symm (I := I) (x := p) (n := ∞)).contMDiffAt
    ((chartAt H p).open_target.mem_nhds hz.1)
  have hqs := (contMDiffOn_chart (I := I) (x := q) (n := ∞)).contMDiffAt
    ((chartAt H q).open_source.mem_nhds hz.2)
  have hF : ContMDiffAt I I ∞ (metricChartTransition p q) z := hqs.comp z hps
  simpa [cornerChartMap,cornerChartDerivative] using
    modelCoordinate_hasFDerivWithinAt_mono I (metricChartTransition p q) z
      (hF.mdifferentiableAt (by simp)) (cornerChartDomain I p q)
      (cornerChartDomain_subset_range I p q)

theorem cornerChartMap_injOn (p q : M) : InjOn (cornerChartMap I p q) (cornerChartDomain I p q) := by
  rintro w ⟨z,hz,rfl⟩ w' ⟨z',hz',rfl⟩ he
  rw [cornerChartMap_at_model,cornerChartMap_at_model] at he
  have hF := I.injective he
  have hi : (chartAt H p).symm z=(chartAt H p).symm z' :=
    (chartAt H q).injOn hz.2 hz'.2 hF
  exact congrArg I ((chartAt H p).symm.injOn hz.1 hz'.1 hi)

theorem metricChartTransition_mem_overlap (p q : M) (z : H)
    (hz : z∈chartOverlap p q) : metricChartTransition p q z∈chartOverlap q p := by
  refine ⟨(chartAt H q).map_source hz.2,?_⟩
  change (chartAt H q).symm (metricChartTransition p q z)∈(chartAt H p).source
  rw [metricChartTransition,Function.comp_apply,(chartAt H q).left_inv hz.2]
  exact (chartAt H p).map_target hz.1

theorem metricChartTransition_inverse (p q : M) (z : H)
    (hz : z∈chartOverlap p q) :
    metricChartTransition q p (metricChartTransition p q z)=z := by
  simp only [metricChartTransition,Function.comp_apply]
  rw [(chartAt H q).left_inv hz.2,(chartAt H p).right_inv hz.1]

theorem cornerChartMap_image (p q : M) :
    cornerChartMap I p q '' cornerChartDomain I p q=cornerChartDomain I q p := by
  apply Subset.antisymm
  · rintro w ⟨v,⟨z,hz,rfl⟩,rfl⟩
    rw [cornerChartMap_at_model]
    exact ⟨metricChartTransition p q z,metricChartTransition_mem_overlap p q z hz,rfl⟩
  · rintro w ⟨z,hz,rfl⟩
    refine ⟨I (metricChartTransition q p z),
      ⟨metricChartTransition q p z,metricChartTransition_mem_overlap q p z hz,rfl⟩,?_⟩
    rw [cornerChartMap_at_model,metricChartTransition_inverse q p z hz]

#print axioms cornerChart_hasFDerivWithinAt
#print axioms cornerChartMap_injOn
end KnotHolonomy.ContractRevision20261109.SourceCornerChartOverlap
