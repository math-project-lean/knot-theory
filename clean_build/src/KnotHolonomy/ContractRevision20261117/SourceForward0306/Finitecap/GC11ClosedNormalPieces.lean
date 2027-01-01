import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
open GC03 GC04 GC05 GC06
variable {m : ℕ} {g : MetricCoeff m} {K I O : Set (Coord m)} {D : GC03Data g K I O}
theorem closed_normal_segment (A : GC04Data D) (B : GC05Data D) {p : Coord m} {c r : ℝ}
    (H : StrongNormalBall B O p c r) {x y : Coord m}
    (hx : x ∈ closure (pathBall g O p c)) (hy : y ∈ closure (pathBall g O p c))
    (xy : (x,y) ∈ B.chart.target) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (normalPath B (x,y) t).1 ∈ closure (pathBall g O p c) := by
  let f := fun z : Phase m => (normalPath B z t).1
  have lift : ContinuousAt (fun z : Phase m => (z,t)) (x,y) := continuousAt_id.prodMk continuousAt_const
  have joint : ContinuousAt (fun z : Phase m × ℝ => (normalPath B z.1 z.2).1) ((x,y),t) := ((normalPath_laws A B _ xy).2.2 t ht).2.2.continuousAt.fst
  have cp : ContinuousAt f (x,y) := joint.comp (f:=fun z : Phase m => (z,t)) lift
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨V,hV,W,hW,sub⟩ := mem_nhds_prod_iff.mp (cp.preimage_mem_nhds hU)
  obtain ⟨a,ha,hsa⟩ := mem_closure_iff_nhds.mp hx _ hV
  obtain ⟨b,hb,hsb⟩ := mem_closure_iff_nhds.mp hy _ hW
  exact ⟨f (a,b),sub ⟨ha,hb⟩,((H.connects a hsa b hsb).2.2.2 t ht).1⟩
theorem closed_native_piece_in_window (A : GC04Data D) (B : GC05Data D) (C : GC06Data B)
    (p : Coord m) (hp : p ∈ K) (U : Set (Coord m)) (oU : IsOpen U) (pU : p ∈ U) :
    ∃ c > 0, ∃ r > 0, StrongNormalBall B O p c r ∧
      closure (pathBall g O p c) ⊆ U ∧ p ∈ interior (closure (pathBall g O p c)) ∧
      ∀ x ∈ closure (pathBall g O p c), ∀ y ∈ closure (pathBall g O p c),
        (x,y) ∈ B.chart.target ∧ ∀ t ∈ Icc (0:ℝ) 1, (normalPath B (x,y) t).1 ∈ closure (pathBall g O p c) := by
  obtain ⟨c₀,_,S₀⟩ := C.strong_balls 1 (by norm_num)
  have H₀ := S₀ p hp
  have tg := (H₀.connects p H₀.center p H₀.center).1
  obtain ⟨V,hV,W,hW,sub⟩ := mem_nhds_prod_iff.mp (B.chart.open_target.mem_nhds tg)
  obtain ⟨r,hr,fit⟩ := Metric.mem_nhds_iff.mp (inter_mem (oU.mem_nhds pU) (inter_mem hV hW))
  obtain ⟨c,hc,sc⟩ := C.strong_balls (r/2) (half_pos hr)
  have S := sc p hp
  have small : closure (pathBall g O p c) ⊆ Metric.ball p r := by
    have h := closure_minimal (S.contained.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
    exact fun x hx => lt_of_le_of_lt (show dist x p ≤ r/2 from h hx) (half_lt_self hr)
  refine ⟨c,hc,r/2,half_pos hr,S,fun x hx => (fit (small hx)).1,?_,?_⟩
  · exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (S.isOpen.mem_nhds S.center) subset_closure)
  · intro x hx y hy
    have hxy : (x,y) ∈ B.chart.target := sub ⟨(fit (small hx)).2.1,(fit (small hy)).2.2⟩
    exact ⟨hxy,fun _ ht => closed_normal_segment A B S hx hy hxy ht⟩
#print axioms closed_native_piece_in_window
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC11
