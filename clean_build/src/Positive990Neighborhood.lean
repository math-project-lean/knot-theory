import Original990JointGateV2
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry990
open GC03 GG02.Reentry983
/-- The re-entered actual D5 coordinate frame and original retained normalization frame agree literally. -/
theorem frame990_exact : GG02.original891SourceFrame = Reentry983.original891SourceFrame := rfl
/-- Actual calibrated positivity at a centre gives a genuine open neighborhood of raw-positive
normalized derivatives of the SAME local map. No arbitrary raw sign is imposed. -/
theorem normalized990_positive_neighborhood (P:OpenPartialHomeomorph (Coord 4) (Coord 4))
    (A:Set (Coord 4)) (op:IsOpen A) (c:Coord 4) (mem:c∈A) (sub:A⊆P.source)
    (fw:ContDiffOn ℝ ∞ P A) (ws wt:ℝ) (cal:0<wt*(fderiv ℝ P c).det/ws):
    ∃V:Set (Coord 4),IsOpen V ∧ c∈V ∧ V⊆A ∧ V⊆P.source ∧
      ∀v∈V,0<(fderiv ℝ (fun u=>axis953Frame wt (P ((axis953Frame ws).symm u))) (axis953Frame ws v)).det := by
  have ns:ws≠0:=by rintro rfl; simp at cal
  have nt:wt≠0:=by rintro rfl; simp at cal
  have pos:=axis953_raw_scalar (axis953_sign_at_center ns) (axis953_sign_at_center nt) cal
  have cd:ContinuousOn (fun v=>(fderiv ℝ P v).det) A :=
    ContinuousLinearMap.continuous_det.comp_continuousOn (fw.continuousOn_fderiv_of_isOpen op (by simp))
  have ct:ContinuousAt (fun v=>axis953Sign wt*(fderiv ℝ P v).det*axis953Sign ws) c :=
    ((continuousOn_const.mul cd).mul continuousOn_const c mem).continuousAt (op.mem_nhds mem)
  have nh:{v | 0<axis953Sign wt*(fderiv ℝ P v).det*axis953Sign ws}∈𝓝 c :=
    ct (Ioi_mem_nhds pos)
  obtain ⟨V,hV,oV,cV⟩:=mem_nhds_iff.mp (Filter.inter_mem (op.mem_nhds mem) nh)
  refine ⟨V,oV,cV,fun v hv=>(hV hv).1,fun v hv=>sub (hV hv).1,?_⟩
  intro v hv
  rw [axis953_normalized_transition_det ws wt P v
    ((fw.contDiffAt (op.mem_nhds (hV hv).1)).differentiableAt (by simp))]
  exact (hV hv).2
#print axioms frame990_exact
#print axioms normalized990_positive_neighborhood
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry990
