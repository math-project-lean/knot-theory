import Incoming809ChartV2
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
universe u v w
variable {E:Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The inverse derivative is derived from the actual two-sided smooth partial homeomorphism. -/
theorem native950_derivative_inverse (P:OpenPartialHomeomorph E E)
 (fw:ContDiffOn ℝ ∞ P P.source) (bw:ContDiffOn ℝ ∞ P.symm P.target)
 (x:E) (hx:x∈P.source) :
 (fderiv ℝ P.symm (P x)).comp (fderiv ℝ P x)=ContinuousLinearMap.id ℝ E ∧
 (fderiv ℝ P x).comp (fderiv ℝ P.symm (P x))=ContinuousLinearMap.id ℝ E :=by
 have df:DifferentiableAt ℝ P x:=(fw.contDiffAt (P.open_source.mem_nhds hx)).differentiableAt (by simp)
 have db:DifferentiableAt ℝ P.symm (P x):=
   (bw.contDiffAt (P.open_target.mem_nhds (P.map_source hx))).differentiableAt (by simp)
 have lg:(P.symm ∘ P)=ᶠ[𝓝 x] id:=P.eventually_left_inverse hx
 have rg:(P ∘ P.symm)=ᶠ[𝓝 (P x)] id:=P.eventually_right_inverse (P.map_source hx)
 have left:=lg.fderiv_eq (𝕜:=ℝ)
 have right:=rg.fderiv_eq (𝕜:=ℝ)
 rw [fderiv_comp x db df,fderiv_id] at left
 have df':DifferentiableAt ℝ P (P.symm (P x)):=by rwa [P.left_inv hx]
 rw [fderiv_comp (P x) df' db,P.left_inv hx,fderiv_id] at right
 exact ⟨left,right⟩

def native950DerivativeEquiv (P:OpenPartialHomeomorph E E)
 (fw:ContDiffOn ℝ ∞ P P.source) (bw:ContDiffOn ℝ ∞ P.symm P.target)
 (x:E) (hx:x∈P.source) : E≃L[ℝ]E :=
 { toLinearEquiv :=
    { (fderiv ℝ P x).toLinearMap with
      invFun:=fderiv ℝ P.symm (P x)
      left_inv:=fun v=>by
       have h:=congrArg (fun T:E→L[ℝ]E=>T v) (native950_derivative_inverse P fw bw x hx).1
       exact h
      right_inv:=fun v=>by
       have h:=congrArg (fun T:E→L[ℝ]E=>T v) (native950_derivative_inverse P fw bw x hx).2
       exact h }
   continuous_toFun:=(fderiv ℝ P x).continuous
   continuous_invFun:=(fderiv ℝ P.symm (P x)).continuous }

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
