import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06SpeedConservation

set_option maxHeartbeats 8000000
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
open GC03 GC04
variable {m : ℕ}
abbrev Param := ℝ × ℝ
def firstDirection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Param → E) (s t : ℝ) := fderiv ℝ Q (s,t) (1,0)
def timeDirection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Param → E) (s t : ℝ) := fderiv ℝ Q (s,t) (0,1)
theorem param_line (s t : ℝ) : HasDerivAt (fun r : ℝ => (r,t)) (1,0) s :=
  (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
theorem time_line (s t : ℝ) : HasDerivAt (fun r : ℝ => (s,r)) (0,1) t :=
  (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
theorem mixed_position_velocity (Y : Param → Phase m) (s t : ℝ) (reg : ContDiffAt ℝ ∞ Y (s,t))
    (near : ∀ᶠ r in 𝓝 s, ContDiffAt ℝ ∞ Y (r,t) ∧
      HasDerivAt (fun u => (Y (r,u)).1) (Y (r,t)).2 t) :
    let Q := fun a => (Y a).1
    let V := fun a => (Y a).2
    HasDerivAt (firstDirection Q s) (firstDirection V s t) t ∧
      HasDerivAt (fun r => Y (r,t)) (firstDirection Q s t,firstDirection V s t) s := by
  intro Q V
  have q : ContDiffAt ℝ ∞ Q (s,t) := reg.fst
  have v : ContDiffAt ℝ ∞ V (s,t) := reg.snd
  have Vp : HasDerivAt (fun r => V (r,t)) (firstDirection V s t) s := by
    simpa only [firstDirection,Function.comp_def] using (v.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (param_line s t)
  have Qp : HasDerivAt (fun r => Q (r,t)) (firstDirection Q s t) s := by
    simpa only [firstDirection,Function.comp_def] using (q.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (param_line s t)
  refine ⟨?_,Qp.prodMk Vp⟩
  let H := fderiv ℝ (fderiv ℝ Q) (s,t)
  have qc := ((q.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have A := (qc.comp_hasDerivAt t (time_line s t)).clm_apply (hasDerivAt_const t ((1,0) : Param))
  have B := (qc.comp_hasDerivAt s (param_line s t)).clm_apply (hasDerivAt_const s ((0,1) : Param))
  have tder : HasDerivAt (firstDirection Q s) (H (0,1) (1,0)) t := by
    change HasDerivAt (fun r => fderiv ℝ Q (s,r) (1,0)) _ t
    simpa only [firstDirection,H,Function.comp_def,map_zero,add_zero] using A
  have pder : HasDerivAt (fun r => timeDirection Q r t) (H (1,0) (0,1)) s := by
    simpa only [timeDirection,H,Function.comp_def,map_zero,add_zero] using B
  have germ : (fun r => V (r,t)) =ᶠ[𝓝 s] fun r => timeDirection Q r t := by
    filter_upwards [near] with r hr
    have qreg : ContDiffAt ℝ ∞ Q (r,t) := hr.1.fst
    have Qt : HasDerivAt (fun a => Q (r,a)) (timeDirection Q r t) t :=
      (qreg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (time_line r t)
    exact hr.2.unique Qt
  have unique := (pder.congr_of_eventuallyEq germ).unique Vp
  have sym := (q.isSymmSndFDerivAt (by simp)).eq ((0,1):Param) (1,0)
  rw [←unique,←sym]; exact tder
#print axioms mixed_position_velocity
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
