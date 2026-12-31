import KnotHolonomy.ProofExecution20261113.OriginalEveryDisjointChartHoleExposesExactlyOneSimplyConnectedAnnulus

noncomputable section
open Set Filter
open scoped Classical _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4)
open KnotHolonomy.Unknotting.KnotType (Representative)
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Dots.Development.ImmersedCobordism
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000
open KnotHolonomy.ProofExecution20261113.OriginalPositiveAnnuliAreActuallySimplyConnected
  (positiveAnnulus)
open KnotHolonomy.ProofExecution20261113.OriginalEveryDisjointChartHoleExposesExactlyOneSimplyConnectedAnnulus
  (every_disjoint_chart_hole_exposes_exactly_one_simply_connected_annulus)

namespace KnotHolonomy.ProofExecution20261113.OriginalThePunctureAndEveryDoublePointGiveExactlyTheDisjointExteriorHoles

private theorem shell_interior_formula {K : Representative} (d : ImmersedDisk K) :
    interior (PuncturedSpace d) =
      Metric.ball (0 : E4) 1 \
        (punctureGeometry d).chart '' Metric.closedBall (0 : E4) (punctureGeometry d).radius :=
  interior_ambientPuncturedBall (punctureGeometry d).chart
    (punctureGeometry d).smooth.continuous (punctureGeometry d).radius_pos

private theorem enlarged_puncture_source {K : Representative} (d : ImmersedDisk K) :
    Metric.ball (0 : E4) ((punctureGeometry d).radius + globalCollarWidth d) ⊆
      (punctureGeometry d).chart.source := by
  have hwidth := (globalCollarWidth_properties d).2.1
  have hcontain := (uniformCollarWidth_properties d).2.2.2.2.1
  exact Metric.ball_subset_closedBall.trans
    ((Metric.closedBall_subset_closedBall (show (punctureGeometry d).radius + globalCollarWidth d ≤
      (punctureGeometry d).radius + uniformCollarWidth d by linarith)).trans hcontain)

private theorem radial_avoidance {K : Representative} (d : ImmersedDisk K)
    (v : E4) (hmin : (punctureGeometry d).radius < ‖v‖)
    (hmax : ‖v‖ < (punctureGeometry d).radius + globalCollarWidth d) :
    (punctureGeometry d).chart v ∉ globalModificationSupport d := by
  have hv := (punctureGeometry d).radius_pos.trans hmin
  let s : UnitS3 := ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hv,
      inv_mul_cancel₀ hv.ne']⟩
  let t := ‖v‖ - (punctureGeometry d).radius
  have ht : 0 ≤ t := sub_nonneg.mpr hmin.le
  have ht' : t < globalCollarWidth d := by
    unfold t
    linarith
  have heq : ((punctureGeometry d).radius + t) • (s : E4) = v := by
    change ((punctureGeometry d).radius + (‖v‖ - (punctureGeometry d).radius)) •
      (‖v‖⁻¹ • v) = v
    rw [show (punctureGeometry d).radius + (‖v‖ - (punctureGeometry d).radius) = ‖v‖ by
      linarith, smul_smul, mul_inv_cancel₀ hv.ne', one_smul]
  have havoid := (globalCollarWidth_properties d).2.2.2 s t ht ht'
  rw [heq] at havoid
  exact havoid

private theorem enlarged_puncture_disjoint {K : Representative} (d : ImmersedDisk K)
    (y : ActualDoublePoint d) :
    Disjoint ((punctureGeometry d).chart ''
      Metric.ball (0 : E4) ((punctureGeometry d).radius + globalCollarWidth d))
      ((disjointDoublePointSites d y).chart ''
        Metric.ball (0 : E4) (disjointDoublePointSites d y).radius) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨v, hv, rfl⟩ hy
  have hclosed : (punctureGeometry d).chart v ∈ (disjointDoublePointSites d y).ambientClosed :=
    Set.image_mono Metric.ball_subset_closedBall hy
  have hinside := (disjointDoublePointSites d y).closed_image_interior hclosed
  rw [shell_interior_formula d] at hinside
  have hmin : (punctureGeometry d).radius < ‖v‖ := by
    by_contra! h
    exact hinside.2 ⟨v, by simpa only [Metric.mem_closedBall, dist_zero_right] using h, rfl⟩
  have hmax : ‖v‖ < (punctureGeometry d).radius + globalCollarWidth d := by
    simpa only [Metric.mem_ball, dist_zero_right] using hv
  exact radial_avoidance d v hmin hmax (Set.mem_iUnion.mpr ⟨y, hclosed⟩)

private theorem exterior_difference {K : Representative} (d : ImmersedDisk K)
    (C : Option (ActualDoublePoint d) → Set E4)
    (hzero : C none = (punctureGeometry d).chart ''
      Metric.closedBall (0 : E4) (punctureGeometry d).radius)
    (hsome : ∀ y, C (some y) = gluingInnerClosed d y) :
    Metric.ball (0 : E4) 1 \ ⋃ i, C i =
      interior (PuncturedSpace d) \ ⋃ y, gluingInnerClosed d y := by
  rw [shell_interior_formula d, ← hzero]
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    refine ⟨⟨hx, fun h => hn (Set.mem_iUnion.mpr ⟨none, h⟩)⟩, ?_⟩
    intro h
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp h
    exact hn (Set.mem_iUnion.mpr ⟨some y, (hsome y).symm ▸ hy⟩)
  · rintro ⟨⟨hx, hn⟩, hy⟩
    refine ⟨hx, ?_⟩
    intro h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
    cases i with
    | none => exact hn hi
    | some y =>
      rw [hsome] at hi
      exact hy (Set.mem_iUnion.mpr ⟨y, hi⟩)

theorem the_puncture_and_every_double_point_give_exactly_the_disjoint_exterior_holes :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let e : Option (ActualDoublePoint d) → OpenPartialHomeomorph E4 E4 :=
      fun i => i.elim (punctureGeometry d).chart (fun y => (disjointDoublePointSites d y).chart)
    let a : Option (ActualDoublePoint d) → ℝ :=
      fun i => i.elim (punctureGeometry d).radius (gluingInnerRadius d)
    let b : Option (ActualDoublePoint d) → ℝ :=
      fun i => i.elim ((punctureGeometry d).radius + globalCollarWidth d)
        (fun y => (disjointDoublePointSites d y).radius)
    let C : Option (ActualDoublePoint d) → Set E4 :=
      fun i => e i '' Metric.closedBall (0 : E4) (a i)
    let V : Option (ActualDoublePoint d) → Set E4 :=
      fun i => e i '' Metric.ball (0 : E4) (b i)
    let U := Metric.ball (0 : E4) 1 \ ⋃ i, C i
    (∀ i, 0 < a i ∧ a i < b i) ∧
    (∀ i, Metric.ball (0 : E4) (b i) ⊆ (e i).source) ∧
    (∀ i, V i ⊆ Metric.ball (0 : E4) 1) ∧
    Pairwise (fun i j => Disjoint (V i) (V j)) ∧
    U = interior (PuncturedSpace d) \ ⋃ y, gluingInnerClosed d y ∧
    IsOpen U ∧ (∀ i, IsOpen (V i)) ∧ Metric.ball (0 : E4) 1 ⊆ U ∪ ⋃ i, V i ∧
      ∀ i, U ∩ V i = e i '' positiveAnnulus (a i) (b i) ∧
        IsSimplyConnected (U ∩ V i) ∧ IsConnected (U ∩ V i) := by
  intro K d e a b C V U
  have hr : ∀ i, 0 < a i ∧ a i < b i := by
    intro i
    cases i with
    | none =>
      exact ⟨(punctureGeometry d).radius_pos,
        lt_add_of_pos_right _ (globalCollarWidth_properties d).1⟩
    | some y =>
      obtain ⟨h, hl, hh⟩ := gluing_radii_order d y
      exact ⟨h, hl.trans hh⟩
  have hs : ∀ i, Metric.ball (0 : E4) (b i) ⊆ (e i).source := by
    intro i
    cases i with
    | none => exact enlarged_puncture_source d
    | some y =>
      exact Metric.ball_subset_closedBall.trans (disjointDoublePointSites d y).closedBall_source
  have hsub : ∀ y : ActualDoublePoint d, V (some y) ⊆
      (disjointDoublePointSites d y).ambientClosed := by
    intro y
    exact Set.image_mono Metric.ball_subset_closedBall
  have hv : ∀ i, V i ⊆ Metric.ball (0 : E4) 1 := by
    intro i
    cases i with
    | none =>
      rintro x ⟨v, h, rfl⟩
      exact (punctureGeometry d).target ((e none).map_source (hs none h))
    | some y =>
      intro x hx
      have hi := (disjointDoublePointSites d y).closed_image_interior (hsub y hx)
      rw [shell_interior_formula d] at hi
      exact hi.1
  have hd : Pairwise (fun i j => Disjoint (V i) (V j)) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some y => exact enlarged_puncture_disjoint d y
    | some x =>
      cases j with
      | none => exact (enlarged_puncture_disjoint d x).symm
      | some y =>
        have hxy : x ≠ y := fun h => hij (congrArg some h)
        exact (disjointDoublePointSites_pairwise d hxy).mono (hsub x) (hsub y)
  exact ⟨hr, hs, hv, hd, exterior_difference d C rfl (fun _ => rfl),
    every_disjoint_chart_hole_exposes_exactly_one_simply_connected_annulus e a b hr hs hv hd⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let e : Option (ActualDoublePoint d) → OpenPartialHomeomorph E4 E4 :=
      fun i => i.elim (punctureGeometry d).chart (fun y => (disjointDoublePointSites d y).chart)
    let a : Option (ActualDoublePoint d) → ℝ :=
      fun i => i.elim (punctureGeometry d).radius (gluingInnerRadius d)
    let b : Option (ActualDoublePoint d) → ℝ :=
      fun i => i.elim ((punctureGeometry d).radius + globalCollarWidth d)
        (fun y => (disjointDoublePointSites d y).radius)
    let C : Option (ActualDoublePoint d) → Set E4 :=
      fun i => e i '' Metric.closedBall (0 : E4) (a i)
    let V : Option (ActualDoublePoint d) → Set E4 :=
      fun i => e i '' Metric.ball (0 : E4) (b i)
    let U := Metric.ball (0 : E4) 1 \ ⋃ i, C i
    (∀ i, 0 < a i ∧ a i < b i) ∧
    (∀ i, Metric.ball (0 : E4) (b i) ⊆ (e i).source) ∧
    (∀ i, V i ⊆ Metric.ball (0 : E4) 1) ∧
    Pairwise (fun i j => Disjoint (V i) (V j)) ∧
    U = interior (PuncturedSpace d) \ ⋃ y, gluingInnerClosed d y ∧
    IsOpen U ∧ (∀ i, IsOpen (V i)) ∧ Metric.ball (0 : E4) 1 ⊆ U ∪ ⋃ i, V i ∧
      ∀ i, U ∩ V i = e i '' positiveAnnulus (a i) (b i) ∧
        IsSimplyConnected (U ∩ V i) ∧ IsConnected (U ∩ V i) := the_puncture_and_every_double_point_give_exactly_the_disjoint_exterior_holes

end KnotHolonomy.ProofExecution20261113.OriginalThePunctureAndEveryDoublePointGiveExactlyTheDisjointExteriorHoles
