import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06UniformInterpolation
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06ShellCost
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06ConvexGeodesic
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
open GC03 GC04 GC05
variable {m : ℕ} {g : MetricCoeff m} {K I O : Set (Coord m)} {D : GC03Data g K I O}
theorem small_path_balls (A : GC04Data D) (B : GC05Data D) (hK : IsCompact K) (hKI : K ⊆ I) (hi : IsOpen I) (hio : I ⊆ O)
    (hs : ∀ p ∈ I, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p) (hp : ∀ p ∈ I, (g p).PosDef)
    (window : ℝ) (hWindow : 0 < window) (U : Set (Coord m)) (iU : I ⊆ U) (gu : ∀ x ∈ U, ∀ i j, ContinuousAt (fun y => g y i j) x) :
    ∃ c > 0, ∀ p ∈ K, pathBall g U p c ⊆ Metric.ball p window ∧ ∀ x ∈ pathBall g U p c, ∀ y ∈ pathBall g U p c,
      (x,y) ∈ B.chart.target ∧ (normalPath B (x,y) 0).1 = x ∧ (normalPath B (x,y) 1).1 = y ∧
      ∀ t ∈ Icc (0:ℝ) 1, (normalPath B (x,y) t).1 ∈ pathBall g U p c ∧
        HasDerivAt (normalPath B (x,y)) (spray g (normalPath B (x,y) t)) t := by
  obtain ⟨H,hH,hess⟩ := compact_positive_covariant_hessian A B hK hio hi hKI hs hp
  let R := min (min H window) (B.targetRadius/2)
  have hr : 0 < R := lt_min (lt_min hH hWindow) (half_pos B.targetPositive)
  have cover (p) (pk : p ∈ K) (q : Coord m) (h : dist q p ≤ R) : (p,q) ∈ B.chart.target := by
    apply B.target_uniform
    have d := h.trans_lt ((min_le_right (min H window) (B.targetRadius/2)).trans_lt (half_lt_self B.targetPositive))
    exact Metric.mem_thickening_iff.mpr ⟨(p,p),⟨p,pk,rfl⟩,by simpa [Prod.dist_eq,B.targetPositive] using d⟩
  obtain ⟨δ,hd,bound⟩ := uniform_interpolation_bound A B hK hio R hr
  let r := min δ R
  obtain ⟨c,hc,shell⟩ := shell_cost A B hK hi hs hp r R (lt_min hd hr) cover
  refine ⟨c,hc,?_⟩
  intro p pk
  have calcBall := pathBall_iff_local A B hi hs hp U iU gu p pk hr hc (cover _ pk)
    (fun q h => shell p pk q ((min_le_right δ R).trans h.ge) h.le)
  have small (x) (hx : x ∈ pathBall g U p c) : dist x p < δ := by
    have h := (calcBall x).mp hx
    apply lt_of_lt_of_le _ (min_le_left δ R)
    by_contra! big
    exact (not_le.mpr h.2) (shell p pk x big h.1.le)
  refine ⟨fun x hx => ((calcBall x).mp hx).1.trans_le ((min_le_left _ _).trans (min_le_right H window)),?_⟩
  intro x hx y hy
  obtain ⟨tg,inside⟩ := bound p pk x y (small x hx) (small y hy)
  let Y := normalPath B (x,y)
  obtain ⟨zero,one,laws⟩ := normalPath_laws A B (x,y) tg
  have y0 : (Y 0).1 = x := congrArg Prod.fst zero
  have y1 : (Y 1).1 = y := one
  refine ⟨tg,y0,y1,?_⟩
  have hpos (t) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ geodesicHessian g (normalSquare B) (p,(Y t).1) (Y t).2 := by
    by_cases z : (Y t).2 = 0
    · rw [z]; have zz := Hess_smul (g := g) (normalSquare B) (p,(Y t).1) (0:Coord m) 0
      simpa using (le_of_eq zz.symm)
    · exact (hess p pk _ ((inside t ht).trans_le ((min_le_left _ _).trans (min_le_left H window))) _ z).le
  have cv := hessian_geodesic_convex (normalSquare B) p Y 0 1 (fun t ht => (laws t ht).2.1)
    (fun t ht => ((normal_square_laws B hi hs).1 _ (cover p pk _ (inside t ht).le)).contDiffAt
      (B.chart.open_target.mem_nhds (cover p pk _ (inside t ht).le))) hpos
  intro t ht
  have maxBound := cv.le_max_of_mem_Icc (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) (show (1:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) ht
  change normalSquare B (p,(Y t).1) ≤ max (normalSquare B (p,(Y 0).1)) (normalSquare B (p,(Y 1).1)) at maxBound
  rw [y0,y1] at maxBound
  have lx := (calcBall x).mp hx
  have ly := (calcBall y).mp hy
  have mx : Real.sqrt (normalSquare B (p,(Y t).1)) < c := by
    apply (Real.sqrt_le_sqrt maxBound).trans_lt
    rcases le_total (normalSquare B (p,x)) (normalSquare B (p,y)) with le | le
    · rw [max_eq_right le]; exact ly.2
    · rw [max_eq_left le]; exact lx.2
  exact ⟨(calcBall _).mpr ⟨inside t ht,mx⟩,(laws t ht).2.1⟩
#print axioms small_path_balls
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
