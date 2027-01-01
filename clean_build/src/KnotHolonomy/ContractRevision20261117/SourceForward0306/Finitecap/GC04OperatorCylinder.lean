import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04PhaseCylinder
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
open GC03
theorem operator_cylinder {m : ℕ} {g : MetricCoeff m} {K inner outer : Set (Coord m)}
    (D : GC03Data g K inner outer) (hio : inner ⊆ outer)
    (hs : ∀ p ∈ inner, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p)
    (hn : ∀ p ∈ inner, (g p).det ≠ 0) (z : Phase m)
    (hz : z ∈ Metric.thickening D.radius (phaseZero K)) (r : ℝ) (hr : 0 < r) :
    ∃ a > 0, ∃ T > 0, T < D.time ∧ ∃ J : Phase m × ℝ → Frame m,
      ContinuousOn J (Metric.ball z a ×ˢ Icc (-T) T) ∧
      ∀ w ∈ Metric.ball z a, w ∈ Metric.thickening D.radius (phaseZero K) ∧
        J (w,0) = ContinuousLinearMap.id ℝ _ ∧
        ∀ t ∈ Icc (-T) T, D.flow w t ∈ Metric.ball z r ∧
        HasDerivAt (fun s => J (w,s)) ((fderiv ℝ (spray g) (D.flow w t)).comp (J (w,t))) t := by
  obtain ⟨a,ha,b,hb,hbD,hC⟩ := phase_cylinder D hio hs hn z hz r hr
  have hi : z.1 ∈ inner := by simpa [D.initial _ hz] using D.chart_bound _ hz 0 ⟨(neg_lt_zero.mpr D.time_pos).le,D.time_pos.le⟩
  let I := ContinuousLinearMap.id ℝ (Phase m)
  let u : Phase m × Frame m := (z,I)
  have h := (liftedSpray_smooth g u (hs _ hi) (hn _ hi)).of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
  obtain ⟨e,he,A,k,L,K,hk,hP⟩ := IsPicardLindelof.of_contDiffAt_one h
  obtain ⟨F,hF,hcont⟩ := (hP 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  simp only [zero_sub,zero_add] at hF hcont
  let ρ := min a (k : ℝ)
  let d := min b e
  have hd : 0 < d := lt_min hb he
  have hρ : 0 < ρ := lt_min ha (by exact_mod_cast hk)
  let J := fun v : Phase m × ℝ => (F ((v.1,I),v.2)).2
  have init (w : Phase m) (hw : w ∈ Metric.ball z ρ) : w ∈ Metric.ball z a ∧ (w,I) ∈ Metric.closedBall u (k : ℝ) := by
    have hh := Metric.mem_ball.mp hw
    refine ⟨Metric.mem_ball.mpr (hh.trans_le (min_le_left _ _)),?_⟩
    simpa [u,Metric.mem_closedBall,Prod.dist_eq] using hh.le.trans (min_le_right _ _)
  have sub (t : ℝ) (ht : t ∈ Ioo (-d) d) : t ∈ Ioo (-e) e ∧ t ∈ Icc (-b) b :=
    ⟨⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1,ht.2.trans_le (min_le_right _ _)⟩,
    ⟨(neg_le_neg (min_le_left _ _)).trans ht.1.le,ht.2.le.trans (min_le_left _ _)⟩⟩
  have sub' (t : ℝ) (ht : t ∈ Icc (-(d/2)) (d/2)) : t ∈ Ioo (-d) d := by
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine ⟨ρ,hρ,d/2,half_pos hd,((half_lt_self hd).trans_le (min_le_left _ _)).trans hbD,J,?_,?_⟩
  · have C : Continuous (fun v : Phase m × ℝ => ((v.1,I),v.2)) :=
      (continuous_fst.prodMk continuous_const).prodMk continuous_snd
    exact hcont.snd.comp C.continuousOn fun v hv =>
      ⟨(init v.1 hv.1).2,(sub _ (sub' _ hv.2)).1.1.le,(sub _ (sub' _ hv.2)).1.2.le⟩
  · intro w hw
    have H := hF (w,I) (init _ hw).2
    have hw' := hC w (init _ hw).1
    have hder (t : ℝ) (ht : t ∈ Ioo (-d) d) := (H.2 t ⟨(sub _ ht).1.1.le,(sub _ ht).1.2.le⟩).hasDerivAt
      (Icc_mem_nhds (sub _ ht).1.1 (sub _ ht).1.2)
    have within (t : ℝ) (ht : t ∈ Ioo (-d) d) : t ∈ Icc (-D.time) D.time :=
      ⟨(neg_le_neg hbD.le).trans (sub _ ht).2.1,(sub _ ht).2.2.trans hbD.le⟩
    have eq : EqOn (D.flow w) (fun t => (F ((w,I),t)).1) (Ioo (-d) d) :=
      D.unique_in_chart (show 0 ∈ Ioo (-d) d from ⟨neg_lt_zero.mpr hd,hd⟩) _ _
        ((D.initial _ hw'.1).trans (congrArg Prod.fst H.1).symm)
        (fun t ht => hio (D.chart_bound _ hw'.1 t (within t ht)))
        (fun t ht => D.equation _ hw'.1 t (within t ht)) (fun t ht => (hder t ht).fst)
    refine ⟨hw'.1,congrArg Prod.snd H.1,?_⟩
    intro t ht
    refine ⟨hw'.2 t (sub t (sub' t ht)).2,?_⟩
    rw [eq (sub' t ht)]
    exact (hder t (sub' t ht)).snd
#print axioms operator_cylinder
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
