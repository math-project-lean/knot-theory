import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04FlowTowerCore
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
universe u
private theorem quadratic_derivative {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E) (A : E →L[ℝ] E) (w : E) (C : ℝ)
    (H : ∀ᶠ h in 𝓝 (0:E), ‖G (w+h) - G w - A h‖ ≤ C*‖h‖^2) : HasFDerivAt G A w := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have hc : 0 < |C|+1 := by positivity
  filter_upwards [H,Metric.ball_mem_nhds (0:E) (div_pos hε hc)] with h h1 h2
  have small := (lt_div_iff₀ hc).mp (show ‖h‖ < ε/(|C|+1) from by simpa [Metric.mem_ball] using h2)
  calc
    _ ≤ C*‖h‖^2 := h1
    _ ≤ (|C|+1)*‖h‖^2 := mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (sq_nonneg _)
    _ = (‖h‖*(|C|+1))*‖h‖ := by ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right small.le (norm_nonneg _)

private theorem project_tangent_patch {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → E) (U : Set E) (hU : IsOpen U) (hs : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (z : E) (hz : z ∈ U) (n : ℕ)
    (P : FlowPatch n (tangentField f) (z,ContinuousLinearMap.id ℝ E)) : Nonempty (FlowPatch (n+1) f z) := by
  let idE := ContinuousLinearMap.id ℝ E
  let k := fun u : E × ℝ => ((u.1,idE),u.2)
  let F := fun u : E × ℝ => (P.F (k u)).1
  let J := fun u : E × ℝ => (P.F (k u)).2
  let W := Metric.ball z P.r ×ˢ Ioo (-P.T) P.T
  have Wo : IsOpen W := Metric.isOpen_ball.prod isOpen_Ioo
  have kb (x : E) (hx : x ∈ Metric.ball z P.r) : (x,idE) ∈ Metric.ball (z,idE) P.r := by
    simpa [Metric.mem_ball,Prod.dist_eq,P.hr] using Metric.mem_ball.mp hx
  have kC : ContDiff ℝ n k := (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
  have cfull : ContDiffOn ℝ n (fun u => P.F (k u)) W :=
    P.smooth.comp kC.contDiffOn fun u hu => ⟨kb _ hu.1,hu.2⟩
  have cF : ContDiffOn ℝ n F W := cfull.fst
  have cJ : ContDiffOn ℝ n J W := cfull.snd
  have ini (x) (hx : x ∈ Metric.ball z P.r) : F (x,0) = x ∧ J (x,0) = idE :=
    ⟨congrArg Prod.fst (P.start _ (kb x hx)),congrArg Prod.snd (P.start _ (kb x hx))⟩
  obtain ⟨r,hr,M,hM,L,hL,bd⟩ := local_quadratic_autonomous f U hU hs z hz
  have z0 : (z,(0:ℝ)) ∈ W := ⟨Metric.mem_ball_self P.hr,neg_lt_zero.mpr P.hT,P.hT⟩
  have zF := (ini z (Metric.mem_ball_self P.hr)).1
  have N : F ⁻¹' (Metric.ball z r ∩ U) ∈ 𝓝 (z,0) :=
    (cF.continuousOn.continuousAt (Wo.mem_nhds z0)).preimage_mem_nhds
      ((Metric.isOpen_ball.inter hU).mem_nhds (by rw [zF]; exact ⟨Metric.mem_ball_self hr,hz⟩))
  obtain ⟨d,hd,H⟩ := Metric.mem_nhds_iff.mp (inter_mem (Wo.mem_nhds z0) N)
  let a := d/2
  have ha : 0 < a := half_pos hd
  have had : a < d := half_lt_self hd
  let V := Metric.ball z a ×ˢ Ioo (-a) a
  have Vo : IsOpen V := Metric.isOpen_ball.prod isOpen_Ioo
  have good (x) (hx : x ∈ Metric.ball z a) (t : ℝ) (ht : t ∈ Icc (-a) a) :
      (x,t) ∈ W ∧ F (x,t) ∈ Metric.ball z r ∩ U := by
    apply @H (x,t)
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero]
    exact max_lt ((Metric.mem_ball.mp hx).trans had) ((abs_le.mpr ht).trans_lt had)
  have gV (q) (hq : q ∈ V) := good q.1 hq.1 q.2 ⟨hq.2.1.le,hq.2.2.le⟩
  have zero (x) (hx : x ∈ Metric.ball z a) := ini x (good x hx 0 ⟨(neg_lt_zero.mpr ha).le,ha.le⟩).1.1
  have sol (x) (hx : x ∈ Metric.ball z a) (t : ℝ) (ht : t ∈ Icc (-a) a) :=
    P.ode (x,idE) (kb x (good x hx t ht).1.1) t (good x hx t ht).1.2
  have HX (x) (hx : x ∈ Metric.ball z a) (s : ℝ) (hsc : s ∈ Icc (-a) a) :
      HasDerivAt (fun t => F (x,t)) (f (F (x,s))) s ∧ F (x,s) ∈ Metric.ball z r :=
    ⟨(sol x hx s hsc).fst,(good x hx s hsc).2.1⟩
  have HJ (x) (hx : x ∈ Metric.ball z a) (s : ℝ) (hsc : s ∈ Icc (-a) a) :
      HasDerivAt (fun t => J (x,t)) ((fderiv ℝ f (F (x,s))).comp (J (x,s))) s := (sol x hx s hsc).snd
  have hdx (q) (hq : q ∈ V) : HasFDerivAt (fun x => F (x,q.2)) (J q) q.1 := by
    apply quadratic_derivative _ _ _ (L * Real.exp (M*a)^2 / M * (Real.exp (M*a)-1))
    have nh : ∀ᶠ h in 𝓝 (0:E), q.1+h ∈ Metric.ball z a :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by simpa using hq.1))
    filter_upwards [nh] with h hh
    exact two_sided_gronwall f (fderiv ℝ f) (Metric.ball z r) M L a hM hL ha.le bd
      (fun s => F (q.1,s)) (fun s => F (q.1+h,s)) (fun s => J (q.1,s)) q.1 h
      (zero _ hq.1).1 (zero _ hh).1 (zero _ hq.1).2 (HX _ hq.1) (HX _ hh) (HJ _ hq.1) q.2 ⟨hq.2.1.le,hq.2.2.le⟩
  have hdt (q) (hq : q ∈ V) := (HX q.1 hq.1 q.2 ⟨hq.2.1.le,hq.2.2.le⟩).1
  have fSm : ContDiffOn ℝ n f U := fun x hx => ((hs x hx).of_le (show (n : WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top)).contDiffWithinAt
  have cfV := cF.mono (fun u (hu : u ∈ V) => (gV u hu).1)
  have cb : ContDiffOn ℝ n (fun u => f (F u)) V := fSm.comp cfV fun u hu => (gV u hu).2.2
  exact ⟨⟨a,ha,a,ha,F,fun x hx => (zero x hx).1,fun x hx t ht => hdt (x,t) ⟨hx,ht⟩,
    raise_patch_order V Vo F (fun u => f (F u)) J n cb
      (cJ.mono fun u hu => (gV u hu).1) hdx hdt⟩⟩

/-- Arbitrarily high jointly smooth finite-order Picard patches, by repeated
tangent lifts and actual identification using the quadratic Grönwall estimate.
The existence radii here may depend on n. -/
theorem finite_order_flow (n : ℕ) : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → E) (U : Set E), IsOpen U → (∀ x ∈ U, ContDiffAt ℝ ∞ f x) →
    ∀ z ∈ U, Nonempty (FlowPatch n f z) := by
  induction n with
  | zero => intro E _ _ _ f U _ hs z hz; exact patch_zero f z (hs z hz)
  | succ n ih =>
    intro E _ _ _ f U hu hs z hz
    let U' : Set (E × (E →L[ℝ] E)) := Prod.fst ⁻¹' U
    have S (w) (hw : w ∈ U') : ContDiffAt ℝ ∞ (tangentField f) w := tangentField_smooth f w (hs _ hw)
    obtain ⟨P⟩ := ih (tangentField f) U' (hu.preimage continuous_fst) S (z,ContinuousLinearMap.id ℝ E) hz
    exact project_tangent_patch f U hu hs z hz n P
#print axioms finite_order_flow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
