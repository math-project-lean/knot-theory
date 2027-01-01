import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06GenuineGauss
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
def radialVelocity (D : GC03Data g K I O) (p v : Coord m) : Coord m :=
  (D.time/2) • (D.flow (p,(D.time/2)⁻¹ • v) (D.time/2)).2
theorem pair_smul (G : Mat m) (a b : ℝ) (v w : Coord m) :
    matrixPair G (a • v) (b • w) = (a*b)*matrixPair G v w := by
  simp only [matrixPair,col,Matrix.mul_apply,Matrix.transpose_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _; ring
theorem normalized_exp_smooth (A : GC04Data D) (p v : Coord m)
    (hw : (p,(D.time/2)⁻¹ • v) ∈ Metric.thickening D.radius (phaseZero K)) :
    ContDiffAt ℝ ∞ (normalizedExp D p (D.time/2)) v := by
  let b := D.time/2
  have ht : b ∈ Ioo (-D.time) D.time := ⟨by dsimp [b]; linarith [D.time_pos],half_lt_self D.time_pos⟩
  have h := (A.joint_smooth ((p,b⁻¹ • v),b) ⟨hw,ht⟩).contDiffAt
    ((Metric.isOpen_thickening.prod isOpen_Ioo).mem_nhds ⟨hw,ht⟩)
  have c : ContDiffAt ℝ ∞ (fun w : Coord m => ((p,b⁻¹ • w),b)) v := by fun_prop
  exact (h.comp v c).fst
theorem normalized_gauss (A : GC04Data D) (hi : IsOpen I)
    (hs : ∀ p ∈ I, ∀ l j, DifferentiableAt ℝ (fun y => g y l j) p) (hp : ∀ p ∈ I, (g p).PosDef)
    (p v w : Coord m) (hw : (p,(D.time/2)⁻¹ • v) ∈ Metric.thickening D.radius (phaseZero K)) :
    let E := normalizedExp D p (D.time/2)
    matrixPair (g (E v)) (radialVelocity D p v) (fderiv ℝ E v w) = matrixPair (g p) v w := by
  intro E
  let b := D.time/2
  have hb : 0 < b := half_pos D.time_pos
  have H := gauss_flow D A hi hs hp p (b⁻¹ • v) (b⁻¹ • w) hw b hb (half_lt_self D.time_pos)
  let V := (D.flow (p,b⁻¹ • v) b).2
  have hW : HasDerivAt (fun s : ℝ => v+s • w) w 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add v
  have expDer := ((normalized_exp_smooth A p v hw).differentiableAt (by simp)).hasFDerivAt
  have ein : HasFDerivAt E (fderiv ℝ E v) (v+(0:ℝ) • w) := by simpa using expDer
  have derivEq : deriv (fun s : ℝ => (D.flow (p,b⁻¹ • v + s • b⁻¹ • w) b).1) 0 = fderiv ℝ E v w := by
    have H' := (ein.comp_hasDerivAt 0 hW).deriv
    simpa only [E,normalizedExp,Function.comp_def,smul_add,smul_comm (b⁻¹ : ℝ),b] using H'
  rw [derivEq,pair_smul] at H
  change matrixPair (g (E v)) V (fderiv ℝ E v w) = b * ((b⁻¹*b⁻¹)*matrixPair (g p) v w) at H
  change matrixPair (g (E v)) (b • V) _ = _
  calc
    _ = (b*1) * matrixPair (g (E v)) V (fderiv ℝ E v w) := by
      simpa only [one_smul] using pair_smul (g (E v)) b 1 V (fderiv ℝ E v w)
    _ = _ := by change (b*1) * matrixPair _ _ _ = _; rw [H]; field_simp
#print axioms normalized_exp_smooth
#print axioms normalized_gauss
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
