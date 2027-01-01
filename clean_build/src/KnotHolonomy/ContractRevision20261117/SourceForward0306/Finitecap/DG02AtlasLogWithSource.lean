import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG02InitialAtlasVelocity
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG02NormalizedOverlapExp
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
theorem everyBall_log_domain (Z : GC07Data I m G F M collar height)
    (sm : ChartSmoothTensorOn I G univ) (sym : ∀ q u v, G q u v = G q v u) (pos : ∀ q v, v ≠ 0 → 0 < G q v v)
    (i : F) :
    ∃ (e : OrdinaryChart (M:=Y) I m) (D : GC03Data (nativeChartMatrix I G e.chart) {e.chart i} e.chart.target e.chart.target)
      (B : GC05Data D), Z.ball i ⊆ e.chart.source ∧ ∀ q : diagonalWindow Z, q.val.1 ∈ Z.ball i → q.val.2 ∈ Z.ball i →
        (e.chart q.val.1,e.chart q.val.2) ∈ B.chart.target ∧
        chosenWindowLog Z q = mfderiv 𝓘(ℝ,Coord m) I e.chart.symm (e.chart q.val.1)
          (B.chart.symm (e.chart q.val.1,e.chart q.val.2)).2 := by
  obtain ⟨e,D,B,r,w,_,_,H,fit,eB⟩ := Z.literal i
  refine ⟨e,D,B,?_⟩
  let ball := pathBall (nativeChartMatrix I G e.chart) e.chart.target (e.chart i) r
  have loc (x) (hx : x ∈ Z.ball i) : x ∈ e.chart.source ∧ e.chart x ∈ ball := by
    rw [eB] at hx
    obtain ⟨z,hz,rfl⟩ := hx
    exact ⟨e.chart.map_target (fit hz),by rwa [e.chart.right_inv (fit hz)]⟩
  refine ⟨fun x hx => (loc x hx).1,?_⟩
  intro q q0 q1
  let u := (e.chart q.val.1,e.chart q.val.2)
  let P := normalPath B u
  let c := fun t : ℝ => e.chart.symm (P t).1
  have h := H.connects _ (loc _ q0).2 _ (loc _ q1).2
  have cg : NativeGeo (m:=m) I G c := geo_of_local_lift I G sm sym pos e P
    (fun t ht => ⟨fit ((h.2.2.2 t ht).1),(h.2.2.2 t ht).2⟩)
  have cm : MapsTo c (Icc 0 1) (Z.ball i) := by
    intro t ht; rw [eB]; exact ⟨_,(h.2.2.2 t ht).1,rfl⟩
  have eq := chosenWindowLog_eq Z q i q0 q1 c ((congrArg e.chart.symm h.2.1).trans (e.chart.left_inv (loc _ q0).1))
    ((congrArg e.chart.symm h.2.2.1).trans (e.chart.left_inv (loc _ q1).1)) cg cm
  have vel : P 0 = B.chart.symm u := (unitCurve_laws B (B.chart.map_target h.1)).1
  have dvel : HasDerivAt (fun t => (P t).1) (P 0).2 0 := (h.2.2.2 0 (by constructor <;> norm_num)).2.fst
  have ht0 : (P 0).1 ∈ e.chart.target := fit (h.2.2.2 0 (by constructor <;> norm_num)).1
  have hval := initial_tangent_value e _ _ dvel ht0
  refine ⟨h.1,eq.trans (hval.trans ?_)⟩
  change mfderiv _ _ e.chart.symm (P 0).1 (P 0).2 = _
  have p0 : (P 0).1 = e.chart q.val.1 := h.2.1
  rw [p0,vel]
#print axioms everyBall_log_domain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
