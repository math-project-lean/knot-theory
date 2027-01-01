import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06FromUniformLog
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
open GC03 GC04 GC05
theorem actual_normal_box {m : ℕ} (g : MetricCoeff m) (K I O : Set (Coord m))
    (hK : IsCompact K) (hKI : K ⊆ I) (hi : IsOpen I) (hio : I ⊆ O) (ho : IsOpen O)
    (hs : ∀ i j, ContDiffOn ℝ ∞ (fun y => g y i j) O)
    (hp : ∀ q ∈ O, (g q).PosDef) :
    let D := buildGC03 g K I O hK hKI hi hio ho hs hp
    let sm := fun q (hq : q ∈ I) i j => ((hs i j) q (hio hq)).contDiffAt (ho.mem_nhds (hio hq))
    let nd := fun q (hq : q ∈ I) => (hp q (hio hq)).det_pos.ne'
    let A := buildGC04 D hKI hi hio sm nd
    let B := buildGC05 D A hK hKI hi hio sm nd
    ContDiffOn ℝ ∞ (normalSquare B) B.chart.target ∧
    (∀ z ∈ B.chart.source, normalSquare B (endpointPair D z) = metricSquare g z.1 z.2) ∧
    ∀ u ∈ Metric.thickening B.targetRadius ((fun p => (p,p)) '' K),
      ∃ Y : ℝ → Phase m, Y 0 = (u.1,(B.chart.symm u).2) ∧ (Y 1).1 = u.2 ∧
        ∀ t ∈ Icc (0:ℝ) 1, (Y t).1 ∈ I ∧ HasDerivAt Y (spray g (Y t)) t := by
  intro D sm nd A B
  have C := normal_square_laws B hi sm
  exact ⟨C.1,C.2,fun u hu => normal_connector B u (B.target_uniform hu)⟩
#print axioms actual_normal_box
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
