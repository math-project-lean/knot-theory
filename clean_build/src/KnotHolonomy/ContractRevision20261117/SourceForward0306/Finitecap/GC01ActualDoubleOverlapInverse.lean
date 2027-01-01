import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualOverlapInverseJacobian
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

theorem actualDoubleOverlap_inverse_det
    (T : OpenPartialHomeomorph ((Fin 3 → ℝ) × ℝ) ((Fin 3 → ℝ) × ℝ))
    (hT : ContDiffOn ℝ ∞ T T.source)
    (hS : ContDiffOn ℝ ∞ T.symm T.target)
    (z : (Fin 3 → ℝ) × ℝ) (hz : z ∈ T.source) :
    (fderiv ℝ (T.symm : ((Fin 3 → ℝ) × ℝ) → ((Fin 3 → ℝ) × ℝ)) (T z)).toLinearMap.det *
      (fderiv ℝ (T : ((Fin 3 → ℝ) × ℝ) → ((Fin 3 → ℝ) × ℝ)) z).toLinearMap.det = 1 := by
  have ht := ((hT z hz).contDiffAt (T.open_source.mem_nhds hz)).differentiableAt (by simp)
  have hs := ((hS (T z) (T.map_source hz)).contDiffAt
    (T.open_target.mem_nhds (T.map_source hz))).differentiableAt (by simp)
  have hc := hs.hasFDerivAt.comp z ht.hasFDerivAt
  have he : (fun y : (Fin 3 → ℝ) × ℝ => y) =ᶠ[𝓝 z] (fun y => T.symm (T y)) := by
    filter_upwards [T.open_source.mem_nhds hz] with y hy
    exact (T.left_inv hy).symm
  have hh := (hc.congr_of_eventuallyEq he).fderiv
  have hl : (LinearMap.id : ((Fin 3 → ℝ) × ℝ) →ₗ[ℝ] ((Fin 3 → ℝ) × ℝ)) =
      (fderiv ℝ (T.symm : ((Fin 3 → ℝ) × ℝ) → ((Fin 3 → ℝ) × ℝ)) (T z)).toLinearMap.comp
        (fderiv ℝ (T : ((Fin 3 → ℝ) × ℝ) → ((Fin 3 → ℝ) × ℝ)) z).toLinearMap := by
    apply LinearMap.ext
    intro v
    have hv := congrArg (fun L => L v) hh
    have hi : fderiv ℝ (fun y : (Fin 3 → ℝ) × ℝ => y) z = ContinuousLinearMap.id ℝ _ := (hasFDerivAt_id z).fderiv
    exact (congrArg (fun L => L v) hi).symm.trans hv
  have hd := congrArg LinearMap.det hl
  exact (LinearMap.det_comp _ _).symm.trans (hd.symm.trans LinearMap.det_id)

#print axioms actualDoubleOverlap_inverse_det
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
