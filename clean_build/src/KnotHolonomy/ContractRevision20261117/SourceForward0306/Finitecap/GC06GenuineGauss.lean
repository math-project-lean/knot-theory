import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06RadialLength
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06FirstVariation
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06VariationMixed
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter Matrix
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
open GC03 GC04 GC05
variable {m : ℕ} {g : MetricCoeff m} {K I O : Set (Coord m)}
theorem fixed_energy_deriv (G : Mat m) (sym : G.transpose = G) (v w : Coord m) :
    HasDerivAt (fun s : ℝ => matrixPair G (v+s • w) (v+s • w)) (2*matrixPair G v w) 0 := by
  let W := fun s : ℝ => v+s • w
  have hW : HasDerivAt W w 0 := by simpa [W] using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add v
  have dz : HasDerivAt (fun _ : ℝ => G) 0 0 := hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => hasDerivAt_const 0 (G i j)
  have tm := rect_path_mul (rect_path_mul (path_transpose (path_col hW)) dz) (path_col hW)
  have h := hasDerivAt_pi.mp (hasDerivAt_pi.mp tm ()) ()
  simpa [W,matrixPair,Matrix.mul_zero,Matrix.add_apply,scalar_sym G sym (col w) (col v),two_mul] using h
theorem gauss_flow (D : GC03Data g K I O) (A : GC04Data D) (hi : IsOpen I)
    (hs : ∀ q ∈ I, ∀ l j, DifferentiableAt ℝ (fun x => g x l j) q) (hp : ∀ q ∈ I, (g q).PosDef)
    (p v w : Coord m) (hw : (p,v) ∈ Metric.thickening D.radius (phaseZero K)) (T : ℝ)
    (hT : 0 < T) (hTD : T < D.time) :
    let γ := D.flow (p,v)
    matrixPair (g (γ T).1) (γ T).2 (deriv (fun s : ℝ => (D.flow (p,v+s • w) T).1) 0) =
      T * matrixPair (g p) v w := by
  intro γ
  let z := fun s : ℝ => (p,v+s • w)
  let Y := fun a : Param => D.flow (z a.1) a.2
  let Q := fun a : Param => (Y a).1
  let J := firstDirection Q 0
  have ze : z 0 = (p,v) := by simp [z]
  have inz : ∀ᶠ s in 𝓝 (0:ℝ), z s ∈ Metric.thickening D.radius (phaseZero K) := by
    have c : Continuous z := by dsimp [z]; fun_prop
    exact c.continuousAt.preimage_mem_nhds (Metric.isOpen_thickening.mem_nhds (ze ▸ hw))
  have reg (s t : ℝ) (hz : z s ∈ Metric.thickening D.radius (phaseZero K)) (ht : t ∈ Ioo (-D.time) D.time) :
      ContDiffAt ℝ ∞ Y (s,t) := by
    have h := (A.joint_smooth (z s,t) ⟨hz,ht⟩).contDiffAt
      ((Metric.isOpen_thickening.prod isOpen_Ioo).mem_nhds ⟨hz,ht⟩)
    have c : ContDiff ℝ ∞ (fun a : Param => (z a.1,a.2)) := by dsimp [z]; fun_prop
    have rr := h.comp (s,t) (c.contDiffAt (x := (s,t)))
    exact rr
  have box (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) : t ∈ Ioo (-D.time) D.time :=
    ⟨(neg_lt_zero.mpr D.time_pos).trans_le ht.1,ht.2.trans_lt hTD⟩
  have initial (s) (hz : z s ∈ Metric.thickening D.radius (phaseZero K)) : Y (s,0) = z s := D.initial _ hz
  have eqn (s t) (hz : z s ∈ Metric.thickening D.radius (phaseZero K)) (ht : t ∈ Icc (0:ℝ) T) :
      (Y (s,t)).1 ∈ I ∧ HasDerivAt (fun r => Y (s,r)) (spray g (Y (s,t))) t :=
    ⟨D.chart_bound _ hz t ⟨(box _ ht).1.le,(box _ ht).2.le⟩,D.equation _ hz t ⟨(box _ ht).1.le,(box _ ht).2.le⟩⟩
  have zeroT : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl,hT.le⟩
  have pI : p ∈ I := by simpa [initial _ (ze ▸ hw),z] using (eqn 0 0 (ze ▸ hw) zeroT).1
  have symm (x) (hx : x ∈ I) : (g x).transpose = g x := by
    ext i j; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hp x hx).isHermitian i) j
  have mix (t) (ht : t ∈ Icc (0:ℝ) T) := mixed_position_velocity Y 0 t (reg _ _ (ze ▸ hw) (box _ ht))
    (inz.mono fun s hz => ⟨reg _ _ hz (box _ ht),(eqn s t hz ht).2.fst⟩)
  have varEq (t) (ht : t ∈ Icc (0:ℝ) T) :
      HasDerivAt (fun r => matrixPair (g (Y (0,r)).1) (Y (0,r)).2 (J r)) (matrixPair (g p) v w) t := by
    obtain ⟨dJ,dZ⟩ := mix t ht
    have cur := eqn 0 t (ze ▸ hw) ht
    have hsym : ∀ᶠ x in 𝓝 (Y (0,t)).1, (g x).transpose = g x := by
      filter_upwards [hi.mem_nhds cur.1] with x hx; exact symm x hx
    have fv := first_variation J (fun r => Y (r,t)) _ cur.2 dJ rfl dZ (hs _ cur.1) hsym (hp _ cur.1).det_pos.ne'
    have energy : (fun s => metricSquare g (Y (s,t)).1 (Y (s,t)).2) =ᶠ[𝓝 0]
        fun s => matrixPair (g p) (v+s • w) (v+s • w) := by
      filter_upwards [inz] with s hz
      rw [constant_speed (eqn s · hz) hi hs hp zeroT ht,initial s hz,metricSquare_eq]
    rw [energy.deriv_eq,(fixed_energy_deriv _ (symm p pI) v w).deriv] at fv
    simpa using fv
  have hJ (t) (ht : t ∈ Icc (0:ℝ) T) : deriv (fun s : ℝ => (D.flow (p,v+s • w) t).1) 0 = J t := by
    have H : HasDerivAt (fun s => (Y (s,t)).1) (J t) 0 := (mix t ht).2.fst
    exact H.deriv
  have jzero : J 0 = 0 := by
    rw [←hJ 0 zeroT]
    have HH : (fun s : ℝ => (D.flow (p,v+s • w) 0).1) =ᶠ[𝓝 0] fun _ => p :=
      inz.mono fun s hz => congrArg Prod.fst (D.initial _ hz)
    rw [HH.deriv_eq,deriv_const]
  have topT : T ∈ Icc (0:ℝ) T := ⟨hT.le,le_rfl⟩
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => varEq t (by simpa [uIcc_of_le hT.le] using ht)) (intervalIntegrable_const (a := 0) (b := T))
  have zeroPair : matrixPair (g (Y (0,0)).1) (Y (0,0)).2 (J 0) = 0 := by
    rw [jzero]; simp [matrixPair,col,Matrix.mul_apply]
  rw [zeroPair,sub_zero] at ft
  rw [hJ T topT]
  simpa [Y,γ,ze] using ft.symm
#print axioms gauss_flow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
