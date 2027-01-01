import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04FiniteOrderTower
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04PatchTransport
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
open GC03
/-- Cover the entire original interval, not an intersection of shrinking
Picard times. At each order spatial regularity is a locally constant property
along one trajectory: any good time transports through a neighboring actual
ODE patch, forwards or backwards. The full interval is connected. -/
theorem chosen_flow_all_orders {m : ℕ} {g : MetricCoeff m} {K inner outer : Set (Coord m)}
    (D : GC03Data g K inner outer) (hi : IsOpen inner) (hio : inner ⊆ outer)
    (hs : ∀ p ∈ inner, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p)
    (hn : ∀ p ∈ inner, (g p).det ≠ 0) :
    ContDiffOn ℝ ∞ (fun q : Phase m × ℝ => D.flow q.1 q.2)
      (Metric.thickening D.radius (phaseZero K) ×ˢ Ioo (-D.time) D.time) := by
  let I := Ioo (-D.time) D.time
  let U : Set (Phase m) := Prod.fst ⁻¹' inner
  have hU : IsOpen U := hi.preimage continuous_fst
  have sf (z : Phase m) (hz : z ∈ U) : ContDiffAt ℝ ∞ (spray g) z := spray_contDiffAt g z (hs _ hz) (hn _ hz)
  apply contDiffOn_infty.mpr
  intro n q hq
  let x := q.1
  have hx : x ∈ Metric.thickening D.radius (phaseZero K) := hq.1
  have patch (t : ℝ) (ht : t ∈ I) : Nonempty (FlowPatch n (spray g) (D.flow x t)) :=
    finite_order_flow n _ U hU sf _ (D.chart_bound x hx t ⟨ht.1.le,ht.2.le⟩)
  let A : Set I := {t | ContDiffAt ℝ n (fun y => D.flow y t.val) x}
  have equiv (t : I) : ∀ᶠ s : I in 𝓝 t, (s ∈ A ↔ t ∈ A) := by
    obtain ⟨P⟩ := patch t.val t.property
    have hcy := (D.equation _ hx t.val ⟨t.property.1.le,t.property.2.le⟩).continuousAt
    have hpos := Metric.ball_mem_nhds t.val P.hT
    have vb := hcy.preimage_mem_nhds (Metric.ball_mem_nhds (D.flow x t.val) P.hr)
    have near := continuous_subtype_val.continuousAt.preimage_mem_nhds (inter_mem hpos vb)
    filter_upwards [near] with s h
    have Hs : D.flow x s.val ∈ Metric.ball (D.flow x t.val) P.r := h.2
    have Ht : D.flow x t.val ∈ Metric.ball (D.flow x t.val) P.r := Metric.mem_ball_self P.hr
    have diff : s.val-t.val ∈ Ioo (-P.T) P.T := abs_lt.mp (by simpa [Real.dist_eq] using (Metric.mem_ball.mp h.1))
    have rev : t.val-s.val ∈ Ioo (-P.T) P.T := ⟨by linarith [diff.2],by linarith [diff.1]⟩
    constructor
    · intro hsrc
      exact (transport_regular D hio P x hx s.val t.val s.property t.property Hs rev hsrc).comp x
        (contDiffAt_id.prodMk contDiffAt_const)
    · intro hsrc
      exact (transport_regular D hio P x hx t.val s.val t.property s.property Ht diff hsrc).comp x
        (contDiffAt_id.prodMk contDiffAt_const)
  have ao : IsOpen A := isOpen_iff_mem_nhds.mpr fun t ht => (equiv t).mono fun _ h => h.mpr ht
  have ac : IsClosed A := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun t ht =>
    (equiv t).mono fun _ h he => ht (h.mp he))
  letI : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Ioo
  have t0 : (0:ℝ) ∈ I := ⟨neg_lt_zero.mpr D.time_pos,D.time_pos⟩
  have az : (⟨0,t0⟩ : I) ∈ A := by
    apply (contDiffAt_id : ContDiffAt ℝ n id x).congr_of_eventuallyEq
    exact Filter.mem_of_superset (Metric.isOpen_thickening.mem_nhds hx) fun y hy => D.initial y hy
  have all := (show IsClopen A from ⟨ac,ao⟩).eq_univ ⟨_,az⟩
  have ht : q.2 ∈ I := hq.2
  have reg : (⟨q.2,ht⟩ : I) ∈ A := all.symm ▸ mem_univ _
  obtain ⟨P⟩ := patch q.2 ht
  exact (transport_regular D hio P x hx q.2 q.2 ht ht (Metric.mem_ball_self P.hr)
    (by simpa using (show (0:ℝ) ∈ Ioo (-P.T) P.T from ⟨neg_lt_zero.mpr P.hT,P.hT⟩)) reg).contDiffWithinAt
#print axioms chosen_flow_all_orders
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
