import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04SprayTimeJets
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
open GC03
/-- Jointly in every phase coordinate (including nonzero velocities) and time,
all pure time derivatives are continuous on the same open cylinder. -/
theorem actual_jointly_continuous_jets {m : ℕ} {g : MetricCoeff m} {K inner outer : Set (Coord m)}
    (D : GC03Data g K inner outer) (hio : inner ⊆ outer)
    (hs : ∀ p ∈ inner, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p)
    (hn : ∀ p ∈ inner, (g p).det ≠ 0) (z : Coord m × Coord m)
    (hz : z ∈ Metric.thickening D.radius (phaseZero K)) :
    ∃ r > 0, ∃ δ > 0, ∀ n : ℕ,
      ContinuousOn (fun u : (Coord m × Coord m) × ℝ => iteratedDeriv n (D.flow u.1) u.2)
        (Metric.ball z r ×ˢ Ioo (-δ) δ) := by
  have zi : z.1 ∈ inner := by
    simpa [D.initial _ hz] using D.chart_bound _ hz 0 ⟨(neg_lt_zero.mpr D.time_pos).le,D.time_pos.le⟩
  obtain ⟨r,hr,e,he,F,hC,hF⟩ := continuous_geodesic_family g z (hs _ zi) (hn _ zi)
  obtain ⟨a,ha,htube⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_thickening.mem_nhds hz)
  let δ := min e D.time
  have hδ : 0 < δ := lt_min he D.time_pos
  let S := Metric.ball z (min a r) ×ˢ Ioo (-δ) δ
  have sub (t : ℝ) (ht : t ∈ Ioo (-δ) δ) : t ∈ Ioo (-e) e ∧ t ∈ Ioo (-D.time) D.time :=
    ⟨⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1,ht.2.trans_le (min_le_left _ _)⟩,
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1,ht.2.trans_le (min_le_right _ _)⟩⟩
  have init (w) (hw : w ∈ Metric.ball z (min a r)) :
      w ∈ Metric.thickening D.radius (phaseZero K) ∧ w ∈ Metric.closedBall z r :=
    ⟨htube (Metric.mem_ball.mpr ((Metric.mem_ball.mp hw).trans_le (min_le_left _ _))),
     Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hw).le.trans (min_le_right _ _))⟩
  have eq (w) (hw : w ∈ Metric.ball z (min a r)) :
      EqOn (D.flow w) (fun t => F (w,t)) (Ioo (-δ) δ) := by
    have hw' := init w hw
    have hf := hF w hw'.2
    exact D.unique_in_chart (show 0 ∈ Ioo (-δ) δ from ⟨neg_lt_zero.mpr hδ,hδ⟩) _ _
      ((D.initial _ hw'.1).trans hf.1.symm)
      (fun t ht => hio (D.chart_bound _ hw'.1 t ⟨(sub _ ht).2.1.le,(sub _ ht).2.2.le⟩))
      (fun t ht => D.equation _ hw'.1 t ⟨(sub _ ht).2.1.le,(sub _ ht).2.2.le⟩)
      (fun t ht => hf.2 t (sub t ht).1)
  have cf : ContinuousOn (fun u : (Coord m × Coord m) × ℝ => D.flow u.1 u.2) S :=
    (hC.mono (fun u (hu : u ∈ S) => ⟨(init u.1 hu.1).2,(sub _ hu.2).1.1.le,(sub _ hu.2).1.2.le⟩)).congr
      (fun u hu => eq u.1 hu.1 hu.2)
  refine ⟨min a r,lt_min ha hr,δ,hδ,?_⟩
  intro n
  have cj : ContinuousOn (fun u : (Coord m × Coord m) × ℝ => timeJet g n (D.flow u.1 u.2)) S := by
    intro u hu
    have hi := D.chart_bound _ (init _ hu.1).1 u.2 ⟨(sub _ hu.2).2.1.le,(sub _ hu.2).2.2.le⟩
    exact (timeJet_smooth g _ (hs _ hi) (hn _ hi) n).continuousAt.comp_continuousWithinAt (f := fun u : (Coord m × Coord m) × ℝ => D.flow u.1 u.2) (cf u hu)
  exact cj.congr fun u hu => actual_iterated_time_deriv D hs hn u.1 (init _ hu.1).1 n (sub _ hu.2).2
#print axioms actual_jointly_continuous_jets
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
