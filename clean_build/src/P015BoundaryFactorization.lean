import P015OutgoingBoundaryTransport

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Topology Filter
open scoped ContDiff Topology Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold GC01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- Smoothness into the actual boundary follows from smoothness of the literal
cap-valued inclusion. The proof uses the original tangential chart readback. -/
theorem originalBoundary_factor_smooth {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (J : ModelWithCorners ℝ E H)
    (f : M → actualBoundary x d n hn) :
    letI := capFilledChartedSpace x d n hn
    ContMDiff J (modelWithCornersEuclideanHalfSpace 4) ∞ (fun z => (f z).val) →
    letI := actualBoundaryChartedSpace x d n hn
    ContMDiff J (modelWithCornersSelf ℝ (Fin 3 → ℝ)) ∞ f := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro hf
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  have hfc : Continuous f := hf.continuous.subtype_mk _
  intro z
  let I := modelWithCornersEuclideanHalfSpace 4
  let b := f z
  let e := actualBoundaryPartialChart x d n hn b
  have hb : b ∈ e.source := actualBoundaryPartialChart_center x d n hn b
  have ht := (contMDiffAt_extChartAt (I := I) (n := ∞) (x := b.val)).comp z (hf z)
  have hp := tangentialProjectCLM4.contMDiff.contMDiffAt.comp z ht
  rw [contMDiffAt_iff_target]
  refine ⟨hfc.continuousAt,?_⟩
  apply hp.congr_of_eventuallyEq
  filter_upwards [hfc.continuousAt.eventually (e.open_source.mem_nhds hb)] with y hy
  change e (f y) = tangentialProjectCLM4 (extChartAt I b.val (f y).val)
  have he := actualBoundaryPartialChart_forward_insert x d n hn b (f y) hy
  exact congrArg tangentialProjectCLM4 he

theorem outgoingBoundaryHomeomorph_smooth :
    letI := actualBoundaryChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff (modelWithCornersSelf ℝ (Fin 3 → ℝ)) (modelWithCornersSelf ℝ (Fin 3 → ℝ)) ∞
      (outgoingBoundaryHomeomorph x d n hn) := by
  letI := actualBoundaryChartedSpace x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  intro y
  let H := outgoingBoundaryHomeomorph x d n hn
  let e := actualBoundaryPartialChart x d n hn y
  have he : e y ∈ e.target := e.map_source (actualBoundaryPartialChart_center x d n hn y)
  rw [contMDiffAt_iff]
  refine ⟨H.continuous.continuousAt,?_⟩
  simp only [modelWithCornersSelf_coe,range_id]
  change ContDiffWithinAt ℝ ∞
    (fun u => outgoingBoundaryChart x d n hn (H.symm (H y)) (H (e.symm u))) univ (e y)
  rw [Homeomorph.symm_apply_apply]
  have heq : (fun u => outgoingBoundaryChart x d n hn y (H (e.symm u))) =ᶠ[𝓝 (e y)] id := by
    filter_upwards [e.open_target.mem_nhds he] with u hu
    simp only [outgoingBoundaryChart_apply,Homeomorph.symm_apply_apply]
    exact e.right_inv hu
  exact (contDiffAt_id.congr_of_eventuallyEq heq).contDiffWithinAt

theorem outgoingBoundary_factor_smooth {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (J : ModelWithCorners ℝ E H)
    (f : M → actualBoundary x d n hn) :
    letI := capFilledChartedSpace x d n hn
    ContMDiff J (modelWithCornersEuclideanHalfSpace 4) ∞ (fun z => (f z).val) →
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff J (modelWithCornersSelf ℝ (Fin 3 → ℝ)) ∞
      (fun z => outgoingBoundaryHomeomorph x d n hn (f z)) := by
  letI := capFilledChartedSpace x d n hn
  intro hf
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  exact (outgoingBoundaryHomeomorph_smooth x d n hn).comp
    (originalBoundary_factor_smooth x d n hn J f hf)

#print axioms originalBoundary_factor_smooth
#print axioms outgoingBoundary_factor_smooth

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
