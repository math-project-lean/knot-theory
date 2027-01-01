import P015BoundaryMetricAccess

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

theorem outgoingBoundaryHomeomorph_symm_smooth :
    letI := outgoingBoundaryChartedSpace x d n hn
    letI := actualBoundaryChartedSpace x d n hn
    ContMDiff (modelWithCornersSelf ℝ (Fin 3 → ℝ)) (modelWithCornersSelf ℝ (Fin 3 → ℝ)) ∞
      (outgoingBoundaryHomeomorph x d n hn).symm := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  intro y
  let H := outgoingBoundaryHomeomorph x d n hn
  let b := H.symm y
  let e := actualBoundaryPartialChart x d n hn b
  have he : e b ∈ e.target := e.map_source (actualBoundaryPartialChart_center x d n hn b)
  rw [contMDiffAt_iff]
  refine ⟨H.symm.continuous.continuousAt,?_⟩
  simp only [modelWithCornersSelf_coe,range_id]
  change ContDiffWithinAt ℝ ∞
    (fun u => e (H.symm ((outgoingBoundaryChart x d n hn b).symm u))) univ (e b)
  have heq : (fun u => e (H.symm ((outgoingBoundaryChart x d n hn b).symm u)))
      =ᶠ[𝓝 (e b)] id := by
    filter_upwards [e.open_target.mem_nhds he] with u hu
    simp only [outgoingBoundaryChart_symm_apply,Homeomorph.symm_apply_apply]
    exact e.right_inv hu
  exact (contDiffAt_id.congr_of_eventuallyEq heq).contDiffWithinAt

theorem outgoingBoundaryHomeomorph_symm_tangent :
    letI := outgoingBoundaryChartedSpace x d n hn
    letI := actualBoundaryChartedSpace x d n hn
    ∀ (y : OutgoingBoundary x d n),
      mfderiv (modelWithCornersSelf ℝ (Fin 3 → ℝ))
        (modelWithCornersSelf ℝ (Fin 3 → ℝ))
        (outgoingBoundaryHomeomorph x d n hn).symm y = ContinuousLinearMap.id ℝ (Fin 3 → ℝ) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  intro y
  let H := outgoingBoundaryHomeomorph x d n hn
  let b := H.symm y
  let e := actualBoundaryPartialChart x d n hn b
  have he : e b ∈ e.target := e.map_source (actualBoundaryPartialChart_center x d n hn b)
  have heq : (fun u => e (H.symm ((outgoingBoundaryChart x d n hn b).symm u)))
      =ᶠ[𝓝 (e b)] id := by
    filter_upwards [e.open_target.mem_nhds he] with u hu
    simp only [outgoingBoundaryChart_symm_apply,Homeomorph.symm_apply_apply]
    exact e.right_inv hu
  have h : HasMFDerivAt (modelWithCornersSelf ℝ (Fin 3 → ℝ))
      (modelWithCornersSelf ℝ (Fin 3 → ℝ)) H.symm y
      (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) := by
    refine ⟨H.symm.continuous.continuousAt,?_⟩
    simp only [modelWithCornersSelf_coe,range_id]
    change HasFDerivWithinAt
      (fun u => e (H.symm ((outgoingBoundaryChart x d n hn b).symm u)))
      (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) univ (e b)
    exact ((hasFDerivAt_id (e b)).congr_of_eventuallyEq heq).hasFDerivWithinAt
  exact h.mfderiv

/-- The original full GG25 carrier receives the same actual boundary tensor, via
the proven smooth all-sheet identification. -/
def outgoingBoundaryMetric
    (g : CapFilledCarrier x d n →
      EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
    (y : OutgoingBoundary x d n) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ :=
  originalBoundaryMetric x d n hn g ((outgoingBoundaryHomeomorph x d n hn).symm y)

theorem outgoingBoundaryMetric_actual
    (g : CapFilledCarrier x d n →
      EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
    (y : OutgoingBoundary x d n) (u v : Fin 3 → ℝ) :
    outgoingBoundaryMetric x d n hn g y u v =
      g ((outgoingBoundaryHomeomorph x d n hn).symm y).val
        (tangentialInsertCLM4 u) (tangentialInsertCLM4 v) :=
  originalBoundaryMetric_actual x d n hn g _ _ _

theorem outgoingBoundaryMetric_quadratic_smooth
    (g : CapFilledCarrier x d n →
      EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiff (modelWithCornersEuclideanHalfSpace 4).tangent (modelWithCornersSelf ℝ ℝ) ∞
      (fun z : TangentBundle (modelWithCornersEuclideanHalfSpace 4) (CapFilledCarrier x d n) =>
        g z.proj z.snd z.snd) →
    letI := outgoingBoundaryChartedSpace x d n hn
    letI := outgoingBoundary_smoothAtlas x d n hn
    ContMDiff (modelWithCornersSelf ℝ (Fin 3 → ℝ)).tangent (modelWithCornersSelf ℝ ℝ) ∞
      (fun z : TangentBundle (modelWithCornersSelf ℝ (Fin 3 → ℝ)) (OutgoingBoundary x d n) =>
        outgoingBoundaryMetric x d n hn g z.proj z.snd z.snd) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro hg
  letI := outgoingBoundaryChartedSpace x d n hn
  letI := outgoingBoundary_smoothAtlas x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  have h := (originalBoundaryMetric_quadratic_smooth x d n hn g hg).comp
    ((outgoingBoundaryHomeomorph_symm_smooth x d n hn).contMDiff_tangentMap (by simp))
  convert h using 1
  funext z
  simp only [Function.comp_apply, tangentMap, outgoingBoundaryMetric,
    outgoingBoundaryHomeomorph_symm_tangent]
  rfl

#print axioms outgoingBoundaryHomeomorph_symm_smooth
#print axioms outgoingBoundaryHomeomorph_symm_tangent
#print axioms outgoingBoundaryMetric_quadratic_smooth

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
