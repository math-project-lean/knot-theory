import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC03OpenBoxUniqueness
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open GC03
/-- The zero section over the actual compact set, in this coordinate box. -/
def phaseZero {m : ℕ} (K : Set (Coord m)) : Set (Coord m × Coord m) :=
  (fun p => (p,0)) '' K
/-- Geodesics from actual positive metric coefficients on one coordinate box.
The family is asserted only over the specified tube and time interval. -/
structure GC03Data {m : ℕ} (g : MetricCoeff m) (K inner outer : Set (Coord m)) where
  time : ℝ
  time_pos : 0 < time
  radius : ℝ
  radius_pos : 0 < radius
  flow : (Coord m × Coord m) → ℝ → Coord m × Coord m
  initial : ∀ z ∈ Metric.thickening radius (phaseZero K), flow z 0 = z
  chart_bound : ∀ z ∈ Metric.thickening radius (phaseZero K), ∀ t ∈ Icc (-time) time,
    (flow z t).1 ∈ inner
  equation : ∀ z ∈ Metric.thickening radius (phaseZero K), ∀ t ∈ Icc (-time) time,
    HasDerivAt (flow z) (spray g (flow z t)) t
  unique_in_chart : ∀ {a b s : ℝ}, s ∈ Ioo a b → ∀ Y Z : ℝ → Coord m × Coord m,
    Y s = Z s → (∀ t ∈ Ioo a b, (Y t).1 ∈ outer) →
    (∀ t ∈ Ioo a b, HasDerivAt Y (spray g (Y t)) t) →
    (∀ t ∈ Ioo a b, HasDerivAt Z (spray g (Z t)) t) → EqOn Y Z (Ioo a b)
/-- Stronger chartwise input interface: arbitrary ambient dimension, arbitrary
open nested subsets, no rectangular shape or extra ambient completion assumed.
Apply to each chart of the given local metric data, with its actual coefficients.
Outer-box compatibility with other charts is not needed by the ODE on this one. -/
def buildGC03 {m : ℕ} (g : MetricCoeff m) (K inner outer : Set (Coord m))
    (hK : IsCompact K) (hKi : K ⊆ inner) (hi : IsOpen inner)
    (hio : inner ⊆ outer) (ho : IsOpen outer)
    (hs : ∀ i j, ContDiffOn ℝ ∞ (fun y => g y i j) outer)
    (hp : ∀ p ∈ outer, (g p).PosDef) : GC03Data g K inner outer := by
  classical
  have hS (p : Coord m) (hx : p ∈ outer) (i j : Fin m) :
      ContDiffAt ℝ ∞ (fun y => g y i j) p :=
    ((hs i j) p hx).contDiffAt (ho.mem_nhds hx)
  have hn (p : Coord m) (hx : p ∈ outer) : (g p).det ≠ 0 := (hp p hx).det_pos.ne'
  have hc : IsCompact (phaseZero K) := hK.image (continuous_id.prodMk continuous_const)
  have hz (z : Coord m × Coord m) (h : z ∈ phaseZero K) : z.1 ∈ inner := by
    obtain ⟨p,hp,rfl⟩ := h
    exact hKi hp
  have ex := compact_geodesics_in_chart g (phaseZero K) hc inner hi hz
    (fun z h => hS _ (hio (hz z h))) (fun z h => hn _ (hio (hz z h)))
  let ε := ex.choose
  have he : 0 < ε := ex.choose_spec.1
  let V := ex.choose_spec.2.choose
  have hv := ex.choose_spec.2.choose_spec
  have thick := hc.exists_thickening_subset_open hv.1 hv.2.1
  let δ := thick.choose
  have hδ := thick.choose_spec
  let F := fun z => if h : z ∈ V then (hv.2.2 z h).choose else fun _ : ℝ => z
  have traj (z) (h : z ∈ Metric.thickening δ (phaseZero K)) :
      F z 0 = z ∧ ∀ t ∈ Ioo (-ε) ε, (F z t).1 ∈ inner ∧ HasDerivAt (F z) (spray g (F z t)) t := by
    have hvz : z ∈ V := hδ.2 h
    simpa only [F,dif_pos hvz] using (hv.2.2 z (hδ.2 h)).choose_spec
  have sub : Icc (-(ε/2)) (ε/2) ⊆ Ioo (-ε) ε := by
    intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact { time := ε/2, time_pos := by positivity, radius := δ, radius_pos := hδ.1, flow := F
          initial := fun z h => (traj z h).1
          chart_bound := fun z h t ht => ((traj z h).2 t (sub ht)).1
          equation := fun z h t ht => ((traj z h).2 t (sub ht)).2
          unique_in_chart := fun h Y Z => chart_interval_unique g outer hS hn h Y Z }
#print axioms buildGC03
end KnotHolonomy.ContractRevision20261117.SourceForward0306
