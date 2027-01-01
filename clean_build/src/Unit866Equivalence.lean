import Unit866Affine
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
open GC03
variable {m : ℕ}

theorem unit866_to_piecewise {g : MetricCoeff m} {U : Set (Coord m)}
    {x y : Coord m} {l : ℝ} (h : Unit866Length g U x y l) :
    PiecewiseLength g U x y l := by
  induction h with
  | seg X reg inside => exact PiecewiseLength.seg X 0 1 (by norm_num) reg inside
  | join _ _ ih jk => exact PiecewiseLength.join ih jk

theorem unit866_constant (g : MetricCoeff m) (U : Set (Coord m)) (x : Coord m) (hx : x∈U) :
    Unit866Length g U x x 0 := by
  have h := Unit866Length.seg (g:=g) (U:=U) (fun _ : ℝ => x)
    (fun _ _ => contDiffAt_const) (fun _ _ => hx)
  simpa [pathLength,metricSquare] using h
theorem piecewise_seg_to_unit866 (g : MetricCoeff m) (U : Set (Coord m))
    (X : ℝ → Coord m) (a b : ℝ) (hab : a≤b)
    (reg : ∀ t∈Icc a b,ContDiffAt ℝ 1 X t) (inside : MapsTo X (Icc a b) U) :
    Unit866Length g U (X a) (X b) (pathLength g X a b) := by
  rcases eq_or_lt_of_le hab with h | h
  · subst b
    simpa [pathLength] using unit866_constant g U (X a) (inside ⟨le_rfl,le_rfl⟩)
  · have hh := Unit866Length.seg (g:=g) (U:=U) (unit866Curve X a b)
      (unit866Curve_regular X a b h.le reg)
      (fun t ht => inside (unit866Time_mem a b h.le t ht))
    rw [unit866Curve_length g X a b h reg] at hh
    simpa [unit866Curve] using hh

/-- Exact cost-set equality for arbitrary metric coefficients, including nonintegrable speeds. -/
theorem piecewise_iff_unit866 {g : MetricCoeff m} {U : Set (Coord m)}
    {x y : Coord m} {l : ℝ} :
    PiecewiseLength g U x y l ↔ Unit866Length g U x y l := by
  constructor
  · intro h
    induction h with
    | seg X a b hab reg inside => exact piecewise_seg_to_unit866 g U X a b hab reg inside
    | join _ _ ih jk => exact Unit866Length.join ih jk
  · exact unit866_to_piecewise

theorem piecewise_cost_set_eq_unit866 (g : MetricCoeff m) (U : Set (Coord m))
    (x y : Coord m) :
    {l | PiecewiseLength g U x y l}={l | Unit866Length g U x y l} := by
  ext l
  exact piecewise_iff_unit866
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
