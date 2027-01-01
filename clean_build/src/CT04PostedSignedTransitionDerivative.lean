import CT04ActualGP02CenteredMarkCompatibility
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 70000
open CategoryTheory Set Function Filter Topology
open KnotHolonomy.Dots.SharedGeometry
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04PostedSignedTransitionDerivative
open CT01IntegralPhysicalChartCompatibility CT01IntegralPositiveNativeChartGerm
variable {Y : Type} [TopologicalSpace Y]

/-- The posted, recentered registered transition computes the derivative
of the actual uncentered chart transition. Source-only fallback for the
local H₄ comparison, using the genuine common open domain. -/
theorem actualRelativeChartOverlap_deriv_of_registered_centered_germ
    (e f : OpenPartialHomeomorph Y E4) (p : Y) (he : p ∈ e.source)
    (g : OpenPartialHomeomorph E4 E4)
    (U : Set Y) (Uo : IsOpen U) (pU : p ∈ U)
    (reg : EqOn ((recenteredLocalChart e p).trans g) (recenteredLocalChart f p) U)
    {L : E4 →L[ℝ] E4} (hL : HasFDerivAt g L 0) :
    HasFDerivAt (actualRelativeChartOverlap e f) L (e p) := by
  let V : Set E4 := e.target ∩ e.symm ⁻¹' U
  have Vo : IsOpen V := e.symm.isOpen_inter_preimage Uo
  have pV : e p ∈ V := ⟨e.map_source he,by
    change e.symm (e p) ∈ U
    rw [e.left_inv he]
    exact pU⟩
  have hEq : (actualRelativeChartOverlap e f : E4 → E4) =ᶠ[𝓝 (e p)]
      (fun t => g (t-e p) + f p) := by
    filter_upwards [Vo.mem_nhds pV] with z hz
    have heq := reg (x := e.symm z) hz.2
    change g (e (e.symm z) - e p) = f (e.symm z) - f p at heq
    rw [e.right_inv hz.1] at heq
    change f (e.symm z) = g (z-e p) + f p
    exact (sub_add_cancel (f (e.symm z)) (f p)).symm.trans
      (congrArg (fun t => t + f p) heq.symm)
  let shift : E4 → E4 := fun t => t-e p
  have hdom : HasFDerivAt shift (ContinuousLinearMap.id ℝ E4) (e p) :=
    (hasFDerivAt_id (e p)).sub_const (e p)
  have hbase : HasFDerivAt g L (shift (e p)) := by simpa only [shift,sub_self] using hL
  have hcomp : HasFDerivAt ((g : E4 → E4) ∘ shift)
      (L.comp (ContinuousLinearMap.id ℝ E4)) (e p) := hbase.comp (e p) hdom
  have hfun : HasFDerivAt (fun t => g (t-e p) + f p) L (e p) := by
    simpa only [shift,ContinuousLinearMap.comp_id,Function.comp_def] using hcomp.add_const (f p)
  exact hfun.congr_of_eventuallyEq hEq
#print axioms actualRelativeChartOverlap_deriv_of_registered_centered_germ
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04PostedSignedTransitionDerivative
