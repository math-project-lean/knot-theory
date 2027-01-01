import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
open GC03 GC04 GC05 GC06
theorem actual_finite_convex_cover {m : ℕ} (g : MetricCoeff m) (K I O : Set (Coord m))
    (hK : IsCompact K) (hKI : K ⊆ I) (hi : IsOpen I) (hio : I ⊆ O) (ho : IsOpen O)
    (hs : ∀ i j, ContDiffOn ℝ ∞ (fun y => g y i j) O) (hp : ∀ q ∈ O, (g q).PosDef) :
    let D := buildGC03 g K I O hK hKI hi hio ho hs hp
    let sm := fun q (hq : q ∈ I) i j => ((hs i j) q (hio hq)).contDiffAt (ho.mem_nhds (hio hq))
    let nd := fun q (hq : q ∈ I) => (hp q (hio hq)).det_pos.ne'
    let A := buildGC04 D hKI hi hio sm nd
    let B := buildGC05 D A hK hKI hi hio sm nd
    ∃ c > 0, ∃ s : Finset K,
      K ⊆ ⋃ p ∈ s, pathBall g O p.val c ∧
      (∀ p ∈ s, IsOpen (pathBall g O p.val c) ∧ pathBall g O p.val c ⊆ I) ∧
      ∀ j : Finset K, j ⊆ s → j.Nonempty → ∀ x y : Coord m,
        (∀ p ∈ j, x ∈ pathBall g O p.val c) → (∀ p ∈ j, y ∈ pathBall g O p.val c) →
        (x,y) ∈ B.chart.target ∧ (normalPath B (x,y) 0).1 = x ∧ (normalPath B (x,y) 1).1 = y ∧
        (∀ t ∈ Icc (0:ℝ) 1, (∀ p ∈ j, (normalPath B (x,y) t).1 ∈ pathBall g O p.val c) ∧
          HasDerivAt (normalPath B (x,y)) (spray g (normalPath B (x,y) t)) t) ∧
        ∀ Y : ℝ → Phase m, (Y 0).1 = x → (Y 1).1 = y →
          (∀ t ∈ Icc (0:ℝ) 1, (∀ p ∈ j, (Y t).1 ∈ pathBall g O p.val c) ∧ HasDerivAt Y (spray g (Y t)) t) →
          EqOn Y (normalPath B (x,y)) (Icc 0 1) := by
  intro D sm nd A B
  let C := buildGC06 D A B hK hKI hi hio ho hs hp
  obtain ⟨r,hr,inside⟩ := hK.exists_thickening_subset_open hi hKI
  obtain ⟨c,hc,balls⟩ := C.strong_balls r hr
  let V := fun p : K => pathBall g O p.val c
  have cover : K ⊆ ⋃ p : K, V p := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,(balls x hx).center⟩
  obtain ⟨s,sub⟩ := hK.elim_finite_subcover V (fun p => (balls p.val p.property).isOpen) cover
  refine ⟨c,hc,s,sub,?_,?_⟩
  · intro p _
    refine ⟨(balls p p.property).isOpen,?_⟩
    intro x hx; apply inside
    exact Metric.mem_thickening_iff.mpr ⟨p,p.property,(balls p p.property).contained hx⟩
  · intro j _ ne x y hx hy
    obtain ⟨p,hj⟩ := ne
    have base := (balls p p.property).connects x (hx p hj) y (hy p hj)
    refine ⟨base.1,base.2.1,base.2.2.1,?_,?_⟩
    · intro t ht
      exact ⟨fun q hq => (((balls q q.property).connects x (hx q hq) y (hy q hq)).2.2.2 t ht).1,(base.2.2.2 t ht).2⟩
    · intro Y Y0 Y1 Yd
      simpa only [Y0,Y1] using (balls p p.property).unique Y (fun t ht => ⟨(Yd t ht).1 p hj,(Yd t ht).2⟩)
#print axioms actual_finite_convex_cover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
