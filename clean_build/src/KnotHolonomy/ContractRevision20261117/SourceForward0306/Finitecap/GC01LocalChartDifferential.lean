import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualDoubleStandardModel
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Genuine differential left inverse from a smooth chart and its actual
smooth inverse. No determinant sign or positive-orientation premise. -/
theorem smoothLocalChart_differential_leftInverse {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : OpenPartialHomeomorph E F)
    (hf : ContDiffOn ℝ ∞ e e.source)
    (hg : ContDiffOn ℝ ∞ e.symm e.target) (x : E) (hx : x ∈ e.source) :
    (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) = ContinuousLinearMap.id ℝ E := by
  have hd : HasFDerivAt e (fderiv ℝ e x) x :=
    (((hf x hx).contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have hi : HasFDerivAt e.symm (fderiv ℝ e.symm (e x)) (e x) :=
    (((hg (e x) (e.map_source hx)).contDiffAt
      (e.open_target.mem_nhds (e.map_source hx))).differentiableAt (by norm_num)).hasFDerivAt
  have hcomp := hi.comp x hd
  have heq : (fun y => e.symm (e y)) =ᶠ[𝓝 x] (fun y => y) := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact e.left_inv hy
  exact hcomp.unique ((hasFDerivAt_id x).congr_of_eventuallyEq heq)

theorem smoothLocalChart_differential_injective {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : OpenPartialHomeomorph E F)
    (hf : ContDiffOn ℝ ∞ e e.source)
    (hg : ContDiffOn ℝ ∞ e.symm e.target) (x : E) (hx : x ∈ e.source) :
    Injective (fderiv ℝ e x) := by
  have h := smoothLocalChart_differential_leftInverse e hf hg x hx
  have hl : LeftInverse (fderiv ℝ e.symm (e x)) (fderiv ℝ e x) := by
    intro v
    exact congrArg (fun L : E →L[ℝ] E => L v) h
  exact hl.injective

#print axioms smoothLocalChart_differential_leftInverse
#print axioms smoothLocalChart_differential_injective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
