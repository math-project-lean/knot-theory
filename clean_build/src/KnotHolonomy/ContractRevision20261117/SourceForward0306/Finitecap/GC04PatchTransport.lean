import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04FlowTowerCore
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
open GC03
/-- Strict chart/time restrictions, but no loss of time at each derivative:
the center time s can be anywhere along the original chosen trajectory. -/
theorem transport_patch {m n : ℕ} {g : MetricCoeff m} {K inner outer : Set (Coord m)}
    (D : GC03Data g K inner outer) (hio : inner ⊆ outer) {u : Phase m}
    (P : FlowPatch n (spray g) u) (x : Phase m) (hx : x ∈ Metric.thickening D.radius (phaseZero K))
    (s t : ℝ) (hs : s ∈ Ioo (-D.time) D.time) (ht : t ∈ Ioo (-D.time) D.time)
    (hxP : D.flow x s ∈ Metric.ball u P.r) (hts : t-s ∈ Ioo (-P.T) P.T) :
    D.flow x t = P.F (D.flow x s,t-s) := by
  let a := max (-D.time) (s-P.T)
  let b := min D.time (s+P.T)
  have hmem (v : ℝ) (h : v ∈ Ioo a b) : v ∈ Icc (-D.time) D.time ∧ v-s ∈ Ioo (-P.T) P.T := by
    obtain ⟨h1,h2⟩ := max_lt_iff.mp h.1
    obtain ⟨h3,h4⟩ := lt_min_iff.mp h.2
    exact ⟨⟨h1.le,h3.le⟩,by linarith,by linarith⟩
  have spl : s ∈ Ioo a b := ⟨max_lt hs.1 (by linarith [P.hT]),lt_min hs.2 (by linarith [P.hT])⟩
  have tpl : t ∈ Ioo a b := ⟨max_lt ht.1 (by linarith [hts.1]),lt_min ht.2 (by linarith [hts.2])⟩
  have eq := D.unique_in_chart spl (D.flow x) (fun v => P.F (D.flow x s,v-s))
    (by simpa only [sub_self] using (P.start _ hxP).symm)
    (fun v h => hio (D.chart_bound _ hx _ (hmem v h).1))
    (fun v h => D.equation _ hx _ (hmem v h).1)
    (fun v h => by
      have hd := P.ode _ hxP _ (hmem v h).2
      simpa only [id_eq,Function.comp_def,one_smul] using hd.scomp v ((hasDerivAt_id v).sub_const s))
  exact eq tpl

/-- Propagate known spatial regularity at time s to joint regularity at (x,t)
using a genuine finite-order ODE patch at D.flow x s (or any center whose
patch contains that state). The open patch can be traversed backwards. -/
theorem transport_regular {m n : ℕ} {g : MetricCoeff m} {K inner outer : Set (Coord m)}
    (D : GC03Data g K inner outer) (hio : inner ⊆ outer) {u : Phase m}
    (P : FlowPatch n (spray g) u) (x : Phase m) (hx : x ∈ Metric.thickening D.radius (phaseZero K))
    (s t : ℝ) (hs : s ∈ Ioo (-D.time) D.time) (ht : t ∈ Ioo (-D.time) D.time)
    (hxP : D.flow x s ∈ Metric.ball u P.r) (hts : t-s ∈ Ioo (-P.T) P.T)
    (H : ContDiffAt ℝ n (fun z => D.flow z s) x) :
    ContDiffAt ℝ n (fun q : Phase m × ℝ => D.flow q.1 q.2) (x,t) := by
  let G := fun q : Phase m × ℝ => (D.flow q.1 s,q.2-s)
  have cG : ContDiffAt ℝ n G (x,t) :=
    (H.comp (x,t) contDiffAt_fst).prodMk (contDiffAt_snd.sub contDiffAt_const)
  have hV : G (x,t) ∈ Metric.ball u P.r ×ˢ Ioo (-P.T) P.T := ⟨hxP,hts⟩
  have V := (Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds hV
  have near := cG.continuousAt.preimage_mem_nhds V
  have tube : ∀ᶠ q : Phase m × ℝ in 𝓝 (x,t), q.1 ∈ Metric.thickening D.radius (phaseZero K) :=
    continuous_fst.continuousAt.preimage_mem_nhds (Metric.isOpen_thickening.mem_nhds hx)
  have times : ∀ᶠ q : Phase m × ℝ in 𝓝 (x,t), q.2 ∈ Ioo (-D.time) D.time :=
    continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht)
  apply ((P.smooth.contDiffAt V).comp (x,t) cG).congr_of_eventuallyEq
  filter_upwards [tube,times,near] with q hq hqt hP
  exact transport_patch D hio P q.1 hq s q.2 hs hqt hP.1 hP.2
#print axioms transport_patch
#print axioms transport_regular
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
