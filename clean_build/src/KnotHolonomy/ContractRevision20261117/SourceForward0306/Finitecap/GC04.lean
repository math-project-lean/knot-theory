import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04ChosenOverlap
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open GC03 GC04
structure GC04Data {m : ℕ} {g : MetricCoeff m} {K I O : Set (Coord m)} (D : GC03Data g K I O) : Prop where
  joint_smooth : ContDiffOn ℝ ∞ (fun u : Phase m × ℝ => D.flow u.1 u.2)
    (Metric.thickening D.radius (phaseZero K) ×ˢ Ioo (-D.time) D.time)
  overlap : OverlapCompat D
  zero : ∀ p ∈ K, normalizedExp D p (D.time/2) 0 = p
  velocity : ∀ p ∈ K, HasFDerivAt (normalizedExp D p (D.time/2)) (ContinuousLinearMap.id ℝ (Coord m)) 0
  unit_endpoint : ∀ p ∈ K, ∀ v : Coord m, ‖v‖ < (D.time/2)*D.radius →
    ∃ Y : ℝ → Phase m, Y 0 = (p,v) ∧ (Y 1).1 = normalizedExp D p (D.time/2) v ∧
      ∀ t ∈ Icc (0:ℝ) 1, (Y t).1 ∈ I ∧ HasDerivAt Y (spray g (Y t)) t
namespace GC04
theorem buildGC04 {m : ℕ} {g : MetricCoeff m} {K I O : Set (Coord m)} (D : GC03Data g K I O)
    (hKI : K ⊆ I) (hi : IsOpen I) (hio : I ⊆ O)
    (hs : ∀ p ∈ I, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p)
    (hn : ∀ p ∈ I, (g p).det ≠ 0) : GC04Data D := by
  refine ⟨chosen_flow_all_orders D hi hio hs hn,chosen_overlap D,?_,?_,?_⟩
  · intro p hp
    have hz := in_tube (v := (0 : Coord m)) hp (by simpa using D.radius_pos)
    have ht : D.time/2 ∈ Ioo (-D.time) D.time := ⟨by linarith [D.time_pos],half_lt_self D.time_pos⟩
    have e := flow_scale D hio p (0 : Coord m) 0 (by norm_num) hz (by simpa using hz) _ ht
    simpa [normalizedExp,reparam,D.initial _ hz] using congrArg Prod.fst e
  · intro p hp
    exact normalizedExp_velocity_derivative D hio p hp (hs p (hKI hp)) (hn p (hKI hp))
      _ (half_pos D.time_pos) (half_lt_self D.time_pos)
  · intro p hp
    exact normalizedExp_is_unit_endpoint D p hp _ (half_pos D.time_pos) (half_lt_self D.time_pos)
#print axioms buildGC04
end GC04
end KnotHolonomy.ContractRevision20261117.SourceForward0306
