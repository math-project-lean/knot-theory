import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04OverlapSpray
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
open GC03
variable {m : ℕ} {g h : MetricCoeff m} {K I O L V W : Set (Coord m)}
def OverlapCompat (D : GC03Data g K I O) : Prop :=
  ∀ {L V W : Set (Coord m)} {h : MetricCoeff m} (F : GC03Data h L V W) (f : Coord m → Coord m)
    (U : Set (Coord m)), MapsTo f U W → (∀ q ∈ U, MetricOverlapAt g h f q) →
    ∀ (z : Phase m), z ∈ Metric.thickening D.radius (phaseZero K) →
    tangentChange f z ∈ Metric.thickening F.radius (phaseZero L) →
    ∀ {a b : ℝ}, (0:ℝ) ∈ Ioo a b → Ioo a b ⊆ Icc (-D.time) D.time →
    Ioo a b ⊆ Icc (-F.time) F.time → (∀ t ∈ Ioo a b, (D.flow z t).1 ∈ U) →
    EqOn (fun t => tangentChange f (D.flow z t)) (F.flow (tangentChange f z)) (Ioo a b)
theorem chosen_overlap (D : GC03Data g K I O) : OverlapCompat D := by
  intro L V W h F f U maps metrics z hz hw a b h0 hd hf within
  apply F.unique_in_chart h0
  · rw [D.initial z hz,F.initial _ hw]
  · exact fun t ht => maps (within t ht)
  · exact fun t ht => tangent_change_ode (metrics _ (within t ht)) (D.equation z hz t (hd ht))
  · exact fun t ht => F.equation _ hw t (hf ht)
#print axioms chosen_overlap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
