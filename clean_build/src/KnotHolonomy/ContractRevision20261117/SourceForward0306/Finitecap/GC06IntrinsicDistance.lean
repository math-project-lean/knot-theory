import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06FirstExit
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06UniformBarrier
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06ActualRadialCurve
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
theorem piecewise_mono {U V : Set (Coord m)} (sub : U ⊆ V) {p q : Coord m} {l : ℝ}
    (h : PiecewiseLength g U p q l) : PiecewiseLength g V p q l := by
  induction h with
  | seg X a b hab reg inside => exact .seg X a b hab reg (fun t ht => sub (inside ht))
  | join _ _ l r => exact .join l r
theorem integrated_barrier (A : GC04Data D) (B : GC05Data D) (hi : IsOpen I)
    (hs : ∀ p ∈ I, ∀ l j, ContDiffAt ℝ ∞ (fun y => g y l j) p) (hp : ∀ p ∈ I, (g p).PosDef)
    (U : Set (Coord m)) (gu : ∀ x ∈ U, ∀ i j, ContinuousAt (fun y => g y i j) x)
    (p : Coord m) (R c : ℝ) (cover : ∀ q, dist q p ≤ R → (p,q) ∈ B.chart.target)
    (bar : ∀ q, dist q p = R → c ≤ rho B p q)
    {x y : Coord m} {l : ℝ} (h : PiecewiseLength g U x y l) :
    cutRadius c R (dist y p) (rho B p y) - cutRadius c R (dist x p) (rho B p x) ≤ l := by
  induction h with
  | join _ _ l r => linarith
  | seg X a b hab reg inside =>
    let speed := fun t => Real.sqrt (metricSquare g (X t) (deriv X t))
    have sp : ContinuousOn speed (Icc a b) := by
      intro t ht
      have dx := continuous_derivative_at (reg t ht)
      have gx (i j : Fin m) := (gu _ (inside ht) i j).comp (reg t ht).continuousAt
      have ev (i : Fin m) : ContinuousAt (fun s => deriv X s i) t := (continuous_apply i).continuousAt.comp dx
      apply ContinuousAt.continuousWithinAt
      apply ContinuousAt.sqrt
      apply point_sum; intro i _
      apply point_sum; intro j _
      exact ((ev i).mul (gx i j)).mul (ev j)
    apply barrier_segment a b R c (fun t => dist (X t) p) (fun t => rho B p (X t)) (fun t => pathLength g X a t) hab
    · intro t ht; have dd : ContinuousAt (fun t => dist (X t) p) t := (reg t ht).continuousAt.dist (continuousAt_const (y := p)); exact dd.continuousWithinAt
    · exact intervalIntegral.integral_nonneg_of_forall hab (fun t => Real.sqrt_nonneg _)
    · intro t ht
      exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Filter.Eventually.of_forall (fun t => Real.sqrt_nonneg _)) (sp.intervalIntegrable_of_Icc hab)
    · exact fun t _ => bar (X t)
    · intro t ht hh
      exact normal_length_lower A B hi hs hp p X a t ht.1 (fun x hx => reg x ⟨hx.1,hx.2.trans ht.2⟩)
        (fun x hx => cover _ (hh x hx))
theorem actual_distance_square (A : GC04Data D) (B : GC05Data D) (hK : IsCompact K) (hi : IsOpen I)
    (hs : ∀ p ∈ I, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p) (hp : ∀ p ∈ I, (g p).PosDef)
    (U : Set (Coord m)) (iU : I ⊆ U) (gu : ∀ x ∈ U, ∀ i j, ContinuousAt (fun y => g y i j) x) :
    ∃ δ > 0, ∀ p ∈ K, ∀ q, dist q p < δ →
      (p,q) ∈ B.chart.target ∧
      IsLeast {l | PiecewiseLength g U p q l} (rho B p q) ∧
      intrinsicBoxDistance g U p q = rho B p q ∧ (intrinsicBoxDistance g U p q)^2 = normalSquare B (p,q) := by
  obtain ⟨R,hr,c,hc,δ,hd,dr,cover,bar,small⟩ := uniform_radial_barrier A B hK hi hs hp
  refine ⟨δ,hd,?_⟩
  intro p pk q hq
  have qr := hq.trans_le dr
  have tgt := cover p pk q qr.le
  have H0 := normal_zero A B p pk
  have n := small p pk q hq
  have least : IsLeast {l | PiecewiseLength g U p q l} (rho B p q) := by
    refine ⟨piecewise_mono iU (genuine_competitor A B hi (fun y hy i j => (hs y hy i j).differentiableAt (by simp)) hp p q tgt),?_⟩
    intro l hl
    have L := integrated_barrier A B hi hs hp U gu p R c (cover p pk) (bar p pk) hl
    simpa [cutRadius,qr,hr,H0,hc.le,min_eq_right n.le] using L
  have eq : intrinsicBoxDistance g U p q = rho B p q := least.csInf_eq
  refine ⟨tgt,least,eq,?_⟩
  rw [eq]; apply Real.sq_sqrt
  change 0 ≤ metricSquare g p _
  rw [metricSquare_eq]; exact pair_nonneg _ (hp _ (B.target_box tgt).1) _
#print axioms actual_distance_square
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
