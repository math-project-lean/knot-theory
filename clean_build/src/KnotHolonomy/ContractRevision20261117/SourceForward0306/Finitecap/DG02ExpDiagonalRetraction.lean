import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG02OriginalRadialPair
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
open GC03 GC04 GC05
variable {m : ℕ} {g : MetricCoeff m} {K I O : Set (Coord m)} {D : GC03Data g K I O}
theorem exp_zero_on_source (B : GC05Data D) (hio : I ⊆ O) (p : Coord m) (hp : (p,0) ∈ B.chart.source) :
    B.chart (p,0) = (p,p) := by
  have hz : (p,0) ∈ Metric.thickening D.radius (phaseZero K) := by simpa using (B.tube_bound _ hp).2
  let b := D.time/2
  have sc := flow_scale D hio p (0 : Coord m) 0 (by norm_num) hz (by simpa using hz) b
      ⟨(neg_lt_zero.mpr D.time_pos).trans (half_pos D.time_pos),half_lt_self D.time_pos⟩
  rw [B.forward]
  exact Prod.ext rfl (by simpa [endpointPair,normalizedExp,reparam,D.initial _ hz,b] using congrArg Prod.fst sc)
theorem retract_zero (B : GC05Data D) (hio : I ⊆ O) {w : Phase m} (hw : w ∈ B.chart.target) :
    radialPair B 0 w = (w.1,w.1) := by
  let z := B.chart.symm w
  have hz := radial_mem B (B.chart.map_target hw) (left_mem_Icc.mpr zero_le_one)
  have E := exp_zero_on_source B hio z.1 (by simpa [radial,z] using hz)
  have e : z.1 = w.1 := by
    have h := congrArg Prod.fst (B.chart.right_inv hw)
    rw [B.forward] at h
    exact h
  simpa [radialPair,radial,z] using E.trans (congrArg (fun p => (p,p)) e)
theorem joint_continuous_on (B : GC05Data D) :
    ContinuousOn (fun a : ℝ × Phase m => radialPair B a.1 a.2) ((Icc 0 1) ×ˢ B.chart.target) := by
  let U := (Icc (0:ℝ) 1) ×ˢ B.chart.target
  have hlog : ContinuousOn (fun a : ℝ × Phase m => B.chart.symm a.2) U :=
    B.chart.continuousOn_symm.comp continuous_snd.continuousOn (fun _ h => h.2)
  have hr : ContinuousOn (fun a : ℝ × Phase m => radial a.1 (B.chart.symm a.2)) U :=
    hlog.fst.prodMk (continuous_fst.continuousOn.smul hlog.snd)
  exact B.chart.continuousOn.comp hr (fun a ha => radial_mem B (B.chart.map_target ha.2) ha.1)
#print axioms exp_zero_on_source
#print axioms retract_zero
#print axioms joint_continuous_on
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
