import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06CompactMinimizers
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
def CompactMinimum (B : GC05Data D) (U : Set (Coord m)) (p q : Coord m) (C : Set (Coord m)) : Prop :=
  let d := intrinsicBoxDistance g U p q
  IsLeast (brokenCost B p q '' C) d ∧
  (∃ z : ℕ → Coord m, (∀ n, z n ∈ C) ∧ Tendsto (brokenCost B p q ∘ z) atTop (𝓝 d)) ∧
  ∀ z : ℕ → Coord m, (∀ n, z n ∈ C) → Tendsto (brokenCost B p q ∘ z) atTop (𝓝 d) →
    ∃ S : Set (Coord m), IsCompact S ∧ IsClosed S ∧ S ⊆ I ∧
      (∀ x ∈ C, ∀ t ∈ Icc (0:ℝ) 1, (broken B p q x t).1 ∈ S ∧ (broken B p q x t).2 ∈ S) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, dist s t < δ →
        dist (broken B p q (z n) s) (broken B p q (z n) t) < ε) ∧
      ∃ x ∈ C, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        pathLength g (fun t => (broken B p q x t).1) 0 1 + pathLength g (fun t => (broken B p q x t).2) 0 1 = d ∧
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) 1, dist (broken B p q (z (φ n)) t) (broken B p q x t) < ε
theorem compact_minimum_actual (A : GC04Data D) (B : GC05Data D) (hK : IsCompact K) (hi : IsOpen I)
    (hs : ∀ p ∈ I, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p) (hp : ∀ p ∈ I, (g p).PosDef)
    (U : Set (Coord m)) (iU : I ⊆ U) (gu : ∀ x ∈ U, ∀ i j, ContinuousAt (fun y => g y i j) x) :
    ∃ R > 0, ∀ p ∈ K, ∀ q, dist q p < R → CompactMinimum B U p q (Metric.closedBall p R) := by
  classical
  obtain ⟨δ,hd,small⟩ := actual_distance_square A B hK hi hs hp U iU gu
  let R := min δ (B.targetRadius/2)
  have hr : 0 < R := lt_min hd (half_pos B.targetPositive)
  have Rb : R < B.targetRadius := (min_le_right _ _).trans_lt (half_lt_self B.targetPositive)
  refine ⟨R,hr,?_⟩
  intro p pk q hq
  let C := Metric.closedBall p R
  obtain ⟨_,least,de,_⟩ := small p pk q (hq.trans_le (min_le_left _ _))
  have tg (x) (hx : x ∈ C) : (p,x) ∈ B.chart.target ∧ (x,q) ∈ B.chart.target := by
    have xb : dist x p < B.targetRadius := (Metric.mem_closedBall.mp hx).trans_lt Rb
    refine ⟨B.target_uniform (Metric.mem_thickening_iff.mpr ⟨(p,p),⟨p,pk,rfl⟩,by simpa [Prod.dist_eq,B.targetPositive] using xb⟩),
      B.target_uniform (Metric.mem_thickening_iff.mpr ⟨(p,p),⟨p,pk,rfl⟩,by simpa [Prod.dist_eq] using And.intro xb (hq.trans Rb)⟩)⟩
  have dd := fun x (hx : x ∈ I) i j => (hs x hx i j).differentiableAt (by simp)
  have eqmin : IsLeast (brokenCost B p q '' C) (intrinsicBoxDistance g U p q) := by
    rw [de]
    refine ⟨⟨p,Metric.mem_closedBall_self hr.le,?_⟩,?_⟩
    · simp [brokenCost,normal_zero A B p pk]
    · rintro _ ⟨x,hx,rfl⟩
      exact least.2 (piecewise_mono iU (.join (genuine_competitor A B hi dd hp p x (tg x hx).1)
        (genuine_competitor A B hi dd hp x q (tg x hx).2)))
  have approximate (n : ℕ) : ∃ x ∈ C, brokenCost B p q x < intrinsicBoxDistance g U p q + 1/(n+1:ℝ) := by
    by_contra! H
    have min := eqmin.1
    obtain ⟨x,hx,ex⟩ := min
    have h := H x hx
    rw [ex] at h
    linarith [show (0:ℝ) < 1/(n+1:ℝ) by positivity]
  choose z hz approx using approximate
  have conv : Tendsto (brokenCost B p q ∘ z) atTop (𝓝 (intrinsicBoxDistance g U p q)) := by
    have upper := (tendsto_const_nhds (x := intrinsicBoxDistance g U p q)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using upper)
      (fun n => eqmin.2 ⟨z n,hz n,rfl⟩) (fun n => (approx n).le)
  exact ⟨eqmin,⟨z,hz,conv⟩,fun x hx hl => minimizing_curve_limit A B hi hs hp p q C (isCompact_closedBall _ _) tg x hx _ hl⟩
#print axioms compact_minimum_actual
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
