import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01LocalOrientationSign
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Actual Jacobian cocycle: the transition sign is the quotient of the two
actual ambient chart signs. No arbitrary maximal chart is called positive. -/
theorem smoothLocalCharts_transition_det {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (a b : OpenPartialHomeomorph E E)
    (ha : ContDiffOn ℝ ∞ a a.source)
    (hai : ContDiffOn ℝ ∞ a.symm a.target)
    (hb : ContDiffOn ℝ ∞ b b.source)
    (x : E) (hxa : x ∈ a.source) (hxb : x ∈ b.source) :
    (fderiv ℝ (fun u => b (a.symm u)) (a x)).toLinearMap.det *
      (fderiv ℝ a x).toLinearMap.det = (fderiv ℝ b x).toLinearMap.det := by
  have hdb : HasFDerivAt b (fderiv ℝ b x) x :=
    (((hb x hxb).contDiffAt (b.open_source.mem_nhds hxb)).differentiableAt (by norm_num)).hasFDerivAt
  have hdi : HasFDerivAt a.symm (fderiv ℝ a.symm (a x)) (a x) :=
    (((hai (a x) (a.map_source hxa)).contDiffAt
      (a.open_target.mem_nhds (a.map_source hxa))).differentiableAt (by norm_num)).hasFDerivAt
  have hdb' : HasFDerivAt b (fderiv ℝ b x) (a.symm (a x)) := by
    rwa [a.left_inv hxa]
  have hcomp := hdb'.comp (a x) hdi
  have heq : fderiv ℝ (fun u => b (a.symm u)) (a x) =
      (fderiv ℝ b x).comp (fderiv ℝ a.symm (a x)) := hcomp.fderiv
  rw [heq]
  have hi := smoothLocalChart_differential_leftInverse a ha hai x hxa
  have hl : (fderiv ℝ a.symm (a x)).toLinearMap.comp (fderiv ℝ a x).toLinearMap =
      LinearMap.id := congrArg ContinuousLinearMap.toLinearMap hi
  have hdet := congrArg LinearMap.det hl
  rw [LinearMap.det_comp,LinearMap.det_id] at hdet
  change ((fderiv ℝ b x).toLinearMap.comp (fderiv ℝ a.symm (a x)).toLinearMap).det * _ = _
  rw [LinearMap.det_comp,mul_assoc,hdet,mul_one]

#print axioms smoothLocalCharts_transition_det
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
