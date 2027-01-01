import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG02AtlasLogWithSource
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG03OriginalExpPairIso
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
open GC02 GC03 GC04 GC05 GC06 GC07
variable {m : ℕ} {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold I ∞ Y] [FiniteDimensional ℝ E] [CompactSpace Y] [T2Space Y]
    {G : FibreTensor (M:=Y) I} {F M collar : Set Y} {height : Y → ℝ}
variable (Z : GC07Data I m G F M collar height)
    (sm : ChartSmoothTensorOn I G univ) (sym : ∀ q u v, G q u v = G q v u) (pos : ∀ q v, v ≠ 0 → 0 < G q v v)
theorem inverseChart_deriv_inj (e : OrdinaryChart (M:=Y) I m) {x : Coord m} (hx : x ∈ e.chart.target) :
    Function.Injective (mfderiv 𝓘(ℝ,Coord m) I e.chart.symm x) := by
  have hc := mfderiv_comp x ((e.smooth.contMDiffAt (e.chart.open_source.mem_nhds (e.chart.map_target hx))).mdifferentiableAt (by simp))
    ((e.inverse.contMDiffAt (e.chart.open_target.mem_nhds hx)).mdifferentiableAt (by simp))
  have eq : (e.chart ∘ (e.chart.symm : Coord m → Y)) =ᶠ[𝓝 x] id := e.chart.symm.eventually_left_inverse hx
  rw [eq.mfderiv_eq,mfderiv_id] at hc
  intro u v huv
  have hu := congrArg (fun L => L u) hc
  have hv := congrArg (fun L => L v) hc
  exact hu.trans ((congrArg (mfderiv I 𝓘(ℝ,Coord m) e.chart (e.chart.symm x)) huv).trans hv.symm)
theorem chart_log_fst {g : MetricCoeff m} {K J O : Set (Coord m)} {D : GC03Data g K J O}
    (B : GC05Data D) {w : Phase m} (hw : w ∈ B.chart.target) : (B.chart.symm w).1 = w.1 := by
  have h := congrArg Prod.fst (B.chart.right_inv hw)
  rw [B.forward] at h
  exact h
include sm sym pos in
theorem chosenPhase_inj_on_ball (i : F) :
    InjOn (chosenWindowPhase Z) {q : diagonalWindow Z | q.val.1 ∈ Z.ball i ∧ q.val.2 ∈ Z.ball i} := by
  obtain ⟨e,D,B,src,law⟩ := everyBall_log_domain Z sm sym pos i
  intro a ha b hb eq
  have p : a.val.1 = b.val.1 := congrArg Bundle.TotalSpace.proj eq
  have vel : chosenWindowLog Z a = chosenWindowLog Z b := congrArg (fun z : TangentBundle I Y => (show E from z.2)) eq
  obtain ⟨ta,va⟩ := law a ha.1 ha.2
  obtain ⟨tb,vb⟩ := law b hb.1 hb.2
  rw [va,vb,p] at vel
  have w := inverseChart_deriv_inj e (e.chart.map_source (src hb.1)) vel
  have f1 := chart_log_fst B ta
  have f2 := chart_log_fst B tb
  have leq : B.chart.symm (e.chart a.val.1,e.chart a.val.2) = B.chart.symm (e.chart b.val.1,e.chart b.val.2) :=
    Prod.ext (f1.trans ((congrArg e.chart p).trans f2.symm)) (by rw [p]; exact w)
  have y := congrArg Prod.snd (B.chart.symm.injOn ta tb leq)
  exact Subtype.ext (Prod.ext p (e.chart.injOn (src ha.2) (src hb.2) y))
#print axioms chosenPhase_inj_on_ball
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
