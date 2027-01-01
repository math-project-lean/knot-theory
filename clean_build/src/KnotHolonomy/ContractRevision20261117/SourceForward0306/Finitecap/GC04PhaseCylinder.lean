import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04JointTimeJetContinuity
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04LocalTaylor
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
open GC03
theorem phase_cylinder {m : ℕ} {g : MetricCoeff m} {K inner outer : Set (Coord m)}
    (D : GC03Data g K inner outer) (hio : inner ⊆ outer)
    (hs : ∀ p ∈ inner, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p)
    (hn : ∀ p ∈ inner, (g p).det ≠ 0) (z : Phase m)
    (hz : z ∈ Metric.thickening D.radius (phaseZero K)) (r : ℝ) (hr : 0 < r) :
    ∃ a > 0, ∃ b > 0, b < D.time ∧ ∀ w ∈ Metric.ball z a,
      w ∈ Metric.thickening D.radius (phaseZero K) ∧
      ∀ t ∈ Icc (-b) b, D.flow w t ∈ Metric.ball z r := by
  obtain ⟨u,hu,e,he,H⟩ := actual_jointly_continuous_jets D hio hs hn z hz
  let F := fun s : Phase m × ℝ => D.flow s.1 s.2
  have C : ContinuousOn F (Metric.ball z u ×ˢ Ioo (-e) e) := by simpa only [iteratedDeriv_zero] using H 0
  have hm : (z,(0:ℝ)) ∈ Metric.ball z u ×ˢ Ioo (-e) e :=
    ⟨Metric.mem_ball_self hu,neg_lt_zero.mpr he,he⟩
  have hmem := (C.continuousAt ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds hm)).preimage_mem_nhds
    (Metric.isOpen_ball.mem_nhds (show F (z,0) ∈ Metric.ball z r by simpa [F,D.initial _ hz] using Metric.mem_ball_self (x := z) hr))
  obtain ⟨s,hs0,hS⟩ := Metric.mem_nhds_iff.mp hmem
  obtain ⟨v,hv,hV⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_thickening.mem_nhds hz)
  let b := min s D.time / 2
  have hb : 0 < b := half_pos (lt_min hs0 D.time_pos)
  have hbs : b < s := (half_lt_self (lt_min hs0 D.time_pos)).trans_le (min_le_left _ _)
  have hbD : b < D.time := (half_lt_self (lt_min hs0 D.time_pos)).trans_le (min_le_right _ _)
  refine ⟨min s v,lt_min hs0 hv,b,hb,hbD,?_⟩
  intro w hw
  have distw := Metric.mem_ball.mp hw
  refine ⟨hV (Metric.mem_ball.mpr (distw.trans_le (min_le_right _ _))),?_⟩
  intro t ht
  apply @hS (w,t)
  rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero]
  exact max_lt (distw.trans_le (min_le_left _ _)) ((abs_le.mpr ht).trans_lt hbs)
#print axioms phase_cylinder
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
