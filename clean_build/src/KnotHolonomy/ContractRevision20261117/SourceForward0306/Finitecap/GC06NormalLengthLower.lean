import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06RadialIntegralBound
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
theorem continuous_derivative_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {t : ℝ} (h : ContDiffAt ℝ 1 f t) : ContinuousAt (deriv f) t := by
  exact (h.continuousAt_fderiv one_ne_zero).clm_apply (continuousAt_const (y := (1:ℝ)))
theorem point_sum {E ι : Type*} [TopologicalSpace E] {t : E} (s : Finset ι) (F : ι → E → ℝ) (hs : ∀ i ∈ s, ContinuousAt (F i) t) : ContinuousAt (fun x => ∑ i ∈ s, F i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousAt_const (x := t) (y := (0:ℝ)))
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha,Pi.add_def] using (hs a (Finset.mem_insert_self a s)).add (ih fun i hi => hs i (Finset.mem_insert_of_mem hi))
theorem normal_length_lower (A : GC04Data D) (B : GC05Data D) (hi : IsOpen I)
    (hs : ∀ p ∈ I, ∀ l j, ContDiffAt ℝ ∞ (fun y => g y l j) p) (hp : ∀ p ∈ I, (g p).PosDef)
    (p : Coord m) (X : ℝ → Coord m) (a b : ℝ) (hab : a ≤ b)
    (cX : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 X t) (inT : ∀ t ∈ Icc a b, (p,X t) ∈ B.chart.target) :
    Real.sqrt (normalSquare B (p,X b)) - Real.sqrt (normalSquare B (p,X a)) ≤ pathLength g X a b := by
  let E := fun t => normalSquare B (p,X t)
  let h := fun t => Real.sqrt (metricSquare g (X t) (deriv X t))
  let v := fun t => (B.chart.symm (p,X t)).2
  let k := fun t => matrixPair (g (X t)) (radialVelocity D p (v t)) (deriv X t)
  have H (t) (ht : t ∈ Icc a b) := gradient_normalSquare A B hi (fun x hx l j => (hs x hx l j).differentiableAt (by simp))
    hp p ((cX t ht).differentiableAt one_ne_zero).hasDerivAt (inT t ht)
  have Ereg (t) (ht : t ∈ Icc a b) : ContDiffAt ℝ 1 E t := by
    have c : ContDiffAt ℝ 1 (fun s => (p,X s)) t := contDiffAt_const.prodMk (cX t ht)
    have S : ContDiffAt ℝ 1 (normalSquare B) (p,X t) := (((normal_square_laws B hi hs).1 _ (inT t ht)).contDiffAt (B.chart.open_target.mem_nhds (inT t ht))).of_le (by simp)
    have H := S.comp t c
    exact H
  have keq (t) (ht : t ∈ Icc a b) : k t = deriv E t / 2 := by
    have H' : HasDerivAt E (2*k t) t := H t ht
    rw [H'.deriv]; ring
  apply sqrt_energy_integral E h k a b hab
  · exact fun t ht => (Ereg t ht).continuousAt.continuousWithinAt
  · intro t ht
    have dx : ContinuousAt (deriv X) t := continuous_derivative_at (cX t ht)
    have Xc := (cX t ht).continuousAt
    have gm (i j : Fin m) : ContinuousAt (fun x => g x i j) (X t) := (hs _ (B.target_box (inT t ht)).2 i j).continuousAt
    have gx (i j : Fin m) := (gm i j).comp Xc
    have ev (i : Fin m) : ContinuousAt (fun s => deriv X s i) t := (continuous_apply i).continuousAt.comp dx
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.sqrt
    apply point_sum; intro i _
    apply point_sum; intro j _
    exact ((ev i).mul (gx i j)).mul (ev j)
  · apply ContinuousOn.congr (f := fun t => deriv E t / 2)
    · exact fun t ht => (continuous_derivative_at (Ereg t ht)).continuousWithinAt.div_const _
    · exact fun t ht => keq t ht
  · intro t ht; change 0 ≤ metricSquare g p (v t)
    rw [metricSquare_eq]; exact pair_nonneg _ (hp p (B.target_box (inT t ht)).1) _
  · exact fun t _ => Real.sqrt_nonneg _
  · exact H
  · intro t ht
    have tw := B.tube_bound _ (B.chart.map_target (inT t ht))
    have ep := B.chart.right_inv (inT t ht)
    rw [B.forward] at ep
    have fst : (B.chart.symm (p,X t)).1 = p := by simpa only [endpointPair] using congrArg Prod.fst ep
    have snd : normalizedExp D p (D.time/2) (v t) = X t := by
      have e := congrArg Prod.snd ep
      simpa only [endpointPair,fst,v] using e
    have hw := tw.2
    rw [fst] at hw
    have sp := radial_speed_square hi (fun x hx l j => (hs x hx l j).differentiableAt (by simp)) hp p (v t) hw
    rw [snd] at sp
    have sch := metric_schwarz (g (X t)) (hp _ (B.target_box (inT t ht)).2) (radialVelocity D p (v t)) (deriv X t)
    simpa only [←metricSquare_eq,sp,k,h,E,v,normalSquare] using sch
#print axioms normal_length_lower
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
