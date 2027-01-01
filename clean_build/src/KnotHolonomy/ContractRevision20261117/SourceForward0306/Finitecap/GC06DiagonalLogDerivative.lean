import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06LogGradient
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter Matrix
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
open GC03 GC04 GC05
variable {m : ℕ} {g : MetricCoeff m} {K I O : Set (Coord m)} {D : GC03Data g K I O}
theorem actual_diagonal_log_derivative (A : GC04Data D) (B : GC05Data D) (hio : I ⊆ O)
    (p : Coord m) (hp : p ∈ K) (hs : ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p) (hn : (g p).det ≠ 0) :
    B.chart.symm (p,p) = (p,0) ∧ HasFDerivAt (B.chart.symm : Phase m → Phase m) (diagonalLinear m).symm.toContinuousLinearMap (p,p) := by
  have hz : (p,0) ∈ B.chart.source := B.source_eq ▸ in_tube hp (by simpa using B.positive)
  have ep : B.chart (p,0) = (p,p) := by rw [B.forward]; exact Prod.ext rfl (A.zero p hp)
  have inv := B.chart.left_inv hz
  rw [ep] at inv
  have tg := B.chart.map_source hz
  rw [ep] at tg
  have H : HasFDerivAt (endpointPair D) (diagonalLinear m).toContinuousLinearMap (p,0) :=
    (hasFDerivAt_fst (𝕜 := ℝ)).prodMk (joint_zero_derivative D hio p hp hs hn _ (half_pos D.time_pos) (half_lt_self D.time_pos))
  exact ⟨inv,B.chart.hasFDerivAt_symm tg (by simpa only [inv,B.forward] using H)⟩
def geodesicHessian (g : MetricCoeff m) (F : Phase m → ℝ) (z : Phase m) (v : Coord m) :=
  fderiv ℝ (fderiv ℝ F) z (0,v) (0,v) + fderiv ℝ F z (0,acceleration g z.2 v)
theorem phase_energy_hessian (B : GC05Data D) (p : Coord m) (v : Coord m)
    (sy : (g p).transpose = g p) (inv : B.chart.symm (p,p) = (p,0))
    (H : HasFDerivAt (B.chart.symm : Phase m → Phase m) (diagonalLinear m).symm.toContinuousLinearMap (p,p))
    (tgt : (p,p) ∈ B.chart.target) (S : ContDiffOn ℝ ∞ (normalSquare B) B.chart.target) :
    geodesicHessian g (normalSquare B) (p,p) v = 2*metricSquare g p v := by
  have smooth := (S _ tgt).contDiffAt (B.chart.open_target.mem_nhds tgt)
  let F := normalSquare B
  let L := fun t : ℝ => (p,p+t • v)
  let W := fun t => (B.chart.symm (L t)).2
  have l0 : L 0 = (p,p) := by simp [L]
  have lD (t : ℝ) : HasDerivAt L (0,v) t := by
    apply (hasDerivAt_const t p).prodMk
    simpa using ((hasDerivAt_id t).smul_const v).const_add p
  have zeroW : W 0 = 0 := by simp [W,l0,inv]
  have logReg := (B.smooth_inverse _ tgt).contDiffAt (B.chart.open_target.mem_nhds tgt)
  have logAt : ContDiffAt ℝ ∞ W 0 := by
    have c : ContDiffAt ℝ ∞ L 0 := by dsimp [L]; fun_prop
    have rr : ContDiffAt ℝ ∞ (B.chart.symm : Phase m → Phase m) (L 0) := l0 ▸ logReg
    exact (rr.comp 0 c).snd
  have Hi : HasFDerivAt (B.chart.symm : Phase m → Phase m) (diagonalLinear m).symm.toContinuousLinearMap (L 0) := l0 ▸ H
  have wD : HasDerivAt W v 0 := by
    have h : HasDerivAt W (v-0) 0 := (Hi.comp_hasDerivAt 0 (lD 0)).snd
    rwa [sub_zero] at h
  have dW : DifferentiableAt ℝ (deriv W) 0 := by
    have df := ((logAt.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))).differentiableAt (by simp)
    exact df
  have dwD := dW.hasDerivAt
  have dG : HasDerivAt (fun _ : ℝ => g p) 0 0 := hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => hasDerivAt_const 0 (g p i j)
  have mult := rect_path_mul (rect_path_mul (path_transpose (path_col wD)) dG) (path_col dwD)
  have M := hasDerivAt_pi.mp (hasDerivAt_pi.mp mult ()) ()
  have cross : HasDerivAt (fun t => matrixPair (g p) (W t) (deriv W t)) (metricSquare g p v) 0 := by
    have c0 : col (0:Coord m) = 0 := rfl
    simpa only [metricSquare_eq,matrixPair,wD.deriv,zeroW,c0,Matrix.transpose_zero,Matrix.zero_mul,zero_add,add_zero] using M
  have germ : (fun t => fderiv ℝ F (L t) (0,v)) =ᶠ[𝓝 0] fun t => 2*matrixPair (g p) (W t) (deriv W t) := by
    have near := (lD 0).continuousAt.preimage_mem_nhds (B.chart.open_target.mem_nhds (l0 ▸ tgt))
    filter_upwards [near] with t ht
    have ww : DifferentiableAt ℝ W t := by
      have reg := ((B.smooth_inverse _ ht).contDiffAt (B.chart.open_target.mem_nhds ht)).differentiableAt (by simp)
      exact (reg.comp t (lD t).differentiableAt).snd
    have e := kinetic_curve sy ww.hasDerivAt
    have ff : DifferentiableAt ℝ F (L t) := by
      exact ((S _ ht).contDiffAt (B.chart.open_target.mem_nhds ht)).differentiableAt (by simp)
    exact (ff.hasFDerivAt.comp_hasDerivAt t (lD t)).unique (by simpa only [Function.comp_def,F,L,normalSquare,metricSquare_eq,W] using e)
  have hmap := ((smooth.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hmap0 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (p,p)) (L 0) := by rwa [l0]
  have d2 := (hmap0.comp_hasDerivAt 0 (lD 0)).clm_apply (hasDerivAt_const (0:ℝ) ((0,v):Phase m))
  have d2' : HasDerivAt (fun t => fderiv ℝ F (L t) (0,v)) (fderiv ℝ (fderiv ℝ F) (p,p) (0,v) (0,v)) 0 := by
    simpa only [Function.comp_def,map_zero,add_zero] using d2
  have exact2 := d2'.unique ((cross.const_mul 2).congr_of_eventuallyEq germ)
  let a := acceleration g p v
  let line := fun t : ℝ => (p,p+t • a)
  have dd : HasDerivAt line (0,a) 0 := by
    apply (hasDerivAt_const (0:ℝ) p).prodMk
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const a).const_add p
  have lz : line 0 = (p,p) := by simp [line]
  have Hd : HasFDerivAt (B.chart.symm : Phase m → Phase m) (diagonalLinear m).symm.toContinuousLinearMap (line 0) := lz ▸ H
  have dz := (Hd.comp_hasDerivAt 0 dd).snd
  have hk := kinetic_curve sy dz
  have Fd : HasFDerivAt F (fderiv ℝ F (p,p)) (line 0) := by rw [lz]; exact (smooth.differentiableAt (by simp)).hasFDerivAt
  have c0 : fderiv ℝ F (p,p) (0,a) = 0 := by
    apply (Fd.comp_hasDerivAt 0 dd).unique
    simpa [F,line,normalSquare,metricSquare_eq,Function.comp_def,lz,inv,matrixPair,col,Matrix.mul_apply] using hk
  change fderiv ℝ (fderiv ℝ F) (p,p) (0,v) (0,v) + fderiv ℝ F (p,p) (0,a) = _
  rw [c0,add_zero]; exact exact2
#print axioms actual_diagonal_log_derivative
#print axioms phase_energy_hessian
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
