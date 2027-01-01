import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC03
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
open GC03
/-- GC04's exp(p,0)=p for the actual family produced from the supplied metric.
The fixed evaluation time is a strictly positive common coordinate time; no
smooth dependence or velocity-Jacobian assertion is imported or claimed. -/
theorem actual_zero_velocity_endpoint {m : ℕ} (g : MetricCoeff m) (K inner outer : Set (Coord m))
    (hK : IsCompact K) (hKi : K ⊆ inner) (hi : IsOpen inner)
    (hio : inner ⊆ outer) (ho : IsOpen outer)
    (hs : ∀ i j, ContDiffOn ℝ ∞ (fun y => g y i j) outer)
    (hp : ∀ p ∈ outer, (g p).PosDef) (p : Coord m) (hpk : p ∈ K) :
    let D := buildGC03 g K inner outer hK hKi hi hio ho hs hp
    ∀ t ∈ Ioo (-D.time) D.time, D.flow (p,0) t = (p,0) := by
  let D := buildGC03 g K inner outer hK hKi hi hio ho hs hp
  have hmem : (p,0) ∈ Metric.thickening D.radius (phaseZero K) :=
    Metric.self_subset_thickening D.radius_pos _ ⟨p,hpk,rfl⟩
  have hconst (t : ℝ) : HasDerivAt (fun _ : ℝ => (p,(0 : Coord m))) (spray g (p,0)) t := by
    rw [spray_zero]
    exact hasDerivAt_const t _
  have h0 : (0:ℝ) ∈ Ioo (-D.time) D.time := ⟨neg_lt_zero.mpr D.time_pos,D.time_pos⟩
  exact D.unique_in_chart h0 (D.flow (p,0)) (fun _ => (p,0)) (D.initial _ hmem)
    (fun t ht => hio (D.chart_bound _ hmem t ⟨ht.1.le,ht.2.le⟩))
    (fun t ht => D.equation _ hmem t ⟨ht.1.le,ht.2.le⟩) (fun t _ => hconst t)
/-- In particular this is an actual endpoint readback at time T/2, not merely
the initial condition at t=0. -/
theorem actual_half_time_base_readback {m : ℕ} (g : MetricCoeff m) (K inner outer : Set (Coord m))
    (hK : IsCompact K) (hKi : K ⊆ inner) (hi : IsOpen inner)
    (hio : inner ⊆ outer) (ho : IsOpen outer)
    (hs : ∀ i j, ContDiffOn ℝ ∞ (fun y => g y i j) outer)
    (hp : ∀ p ∈ outer, (g p).PosDef) (p : Coord m) (hpk : p ∈ K) :
    let D := buildGC03 g K inner outer hK hKi hi hio ho hs hp
    (D.flow (p,0) (D.time/2)).1 = p := by
  let D := buildGC03 g K inner outer hK hKi hi hio ho hs hp
  have ht : D.time/2 ∈ Ioo (-D.time) D.time :=
    ⟨by linarith [D.time_pos],by linarith [D.time_pos]⟩
  exact congrArg Prod.fst
    (actual_zero_velocity_endpoint g K inner outer hK hKi hi hio ho hs hp p hpk _ ht)
#print axioms actual_zero_velocity_endpoint
#print axioms actual_half_time_base_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04
