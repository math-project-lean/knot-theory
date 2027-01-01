import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06NormalizedGauss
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
theorem kinetic_curve {G : Mat m} (sym : G.transpose = G) {v : ℝ → Coord m} {w : Coord m} {t : ℝ}
    (dv : HasDerivAt v w t) :
    HasDerivAt (fun r => matrixPair G (v r) (v r)) (2*matrixPair G (v t) w) t := by
  have dz : HasDerivAt (fun _ : ℝ => G) 0 t := hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => hasDerivAt_const t (G i j)
  have tm := rect_path_mul (rect_path_mul (path_transpose (path_col dv)) dz) (path_col dv)
  have h := hasDerivAt_pi.mp (hasDerivAt_pi.mp tm ()) ()
  simpa [matrixPair,Matrix.mul_zero,Matrix.add_apply,scalar_sym G sym (col w) (col (v t)),two_mul] using h
theorem gradient_normalSquare (A : GC04Data D) (B : GC05Data D) (hi : IsOpen I)
    (hs : ∀ p ∈ I, ∀ l j, DifferentiableAt ℝ (fun y => g y l j) p) (hp : ∀ p ∈ I, (g p).PosDef)
    (p : Coord m) {X : ℝ → Coord m} {t : ℝ} {dx : Coord m} (dX : HasDerivAt X dx t)
    (ht : (p,X t) ∈ B.chart.target) :
    let v := (B.chart.symm (p,X t)).2
    HasDerivAt (fun r => normalSquare B (p,X r))
      (2*matrixPair (g (X t)) (radialVelocity D p v) dx) t := by
  intro v
  let W := fun s => (B.chart.symm (p,X s)).2
  let E := normalizedExp D p (D.time/2)
  have pin := (B.target_box ht).1
  have sy : (g p).transpose = g p := by
    ext i j; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hp p pin).isHermitian i) j
  have inv (r) (hr : (p,X r) ∈ B.chart.target) : E (W r) = X r ∧ (B.chart.symm (p,X r)).1 = p := by
    have h := B.chart.right_inv hr
    rw [B.forward] at h
    have b := congrArg Prod.fst h
    change (B.chart.symm (p,X r)).1 = p at b
    have y := congrArg Prod.snd h
    change normalizedExp D (B.chart.symm (p,X r)).1 _ (W r) = X r at y
    rw [b] at y; exact ⟨y,b⟩
  have comp : HasDerivAt (fun r => (p,X r)) (0,dx) t := (hasDerivAt_const t p).prodMk dX
  have lreg := (B.smooth_inverse _ ht).contDiffAt (B.chart.open_target.mem_nhds ht)
  have El := (lreg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t comp
  let w := (fderiv ℝ (B.chart.symm : Phase m → Phase m) (p,X t) (0,dx)).2
  have Wd : HasDerivAt W w t := El.snd
  have hw := (B.tube_bound _ (B.chart.map_target ht)).2
  rw [(inv t ht).2] at hw
  have G := normalized_gauss A hi hs hp p v w hw
  have Ed := ((normalized_exp_smooth A p v hw).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t Wd
  have germ : X =ᶠ[𝓝 t] E ∘ W := by
    filter_upwards [comp.continuousAt.preimage_mem_nhds (B.chart.open_target.mem_nhds ht)] with r hr
    exact (inv r hr).1.symm
  have equiv : fderiv ℝ E v w = dx := (Ed.congr_of_eventuallyEq germ).unique dX
  change matrixPair (g (E v)) (radialVelocity D p v) (fderiv ℝ E v w) = _ at G
  rw [equiv,show E v = X t from (inv t ht).1] at G
  have H := kinetic_curve sy Wd
  rw [G]
  simpa only [normalSquare,metricSquare_eq,W] using H
theorem radial_speed_square (hi : IsOpen I) (hs : ∀ p ∈ I, ∀ l j, DifferentiableAt ℝ (fun y => g y l j) p)
    (hp : ∀ p ∈ I, (g p).PosDef) (p v : Coord m)
    (hw : (p,(D.time/2)⁻¹ • v) ∈ Metric.thickening D.radius (phaseZero K)) :
    metricSquare g (normalizedExp D p (D.time/2) v) (radialVelocity D p v) = metricSquare g p v := by
  let b := D.time/2
  let w : Phase m := (p,b⁻¹ • v)
  have hb : 0 < b := half_pos D.time_pos
  have H := constant_speed (fun r (hr : r ∈ Icc (-D.time) D.time) => ⟨D.chart_bound w hw r hr,D.equation w hw r hr⟩)
    hi hs hp (show (0:ℝ) ∈ Icc (-D.time) D.time from ⟨(neg_lt_zero.mpr D.time_pos).le,D.time_pos.le⟩)
    (show b ∈ Icc (-D.time) D.time from ⟨(neg_lt_zero.mpr D.time_pos).le.trans hb.le,(half_lt_self D.time_pos).le⟩)
  rw [D.initial _ hw] at H
  simp only [metricSquare_eq] at H ⊢
  change matrixPair _ (b • (D.flow w b).2) (b • (D.flow w b).2) = _
  rw [pair_smul]
  change matrixPair (g (D.flow w b).1) (D.flow w b).2 (D.flow w b).2 = matrixPair (g p) (b⁻¹ • v) (b⁻¹ • v) at H
  rw [pair_smul] at H
  change (b*b)*matrixPair (g (D.flow w b).1) _ _ = _
  rw [H]; field_simp
#print axioms gradient_normalSquare
#print axioms radial_speed_square
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
