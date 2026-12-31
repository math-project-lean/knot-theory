import KnotHolonomy.Family.DoubleTwistLayout
import Mathlib.Data.Nat.Find
import Mathlib.Order.Fin.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic

/-!
# The actual double-twist source-clock partition

The eight rounded corners and nine straight runs use the explicit clocks of
`DoubleTwistLayout`. Their closed intervals cover the entire source period and
meet only at the prescribed adjacent endpoints. Their half-open intervals form
a disjoint partition of `[0, period)`. All ordering statements follow from the
actual clocks; no coverage or embedding certificate is an input.
-/

noncomputable section
open Set

namespace KnotHolonomy.Family.DoubleTwistIntervals
open DoubleTwistLayout

/-- Beginning of the actual rounded-corner clock interval. -/
def cornerStart (m : ℕ) (i : Fin 8) : ℝ := cornerTime m i - radius

/-- End of the actual rounded-corner clock interval. -/
def cornerEnd (m : ℕ) (i : Fin 8) : ℝ := cornerTime m i + radius

/-- The eight actual closed rounded-corner source intervals. -/
def cornerInterval (m : ℕ) (i : Fin 8) : Set ℝ :=
  Icc (cornerStart m i) (cornerEnd m i)

/-- Starts of the nine actual straight runs, including the initial seam. -/
def runStart (m : ℕ) : Fin 9 → ℝ :=
  ![0, cornerEnd m 0, cornerEnd m 1, cornerEnd m 2, cornerEnd m 3,
    cornerEnd m 4, cornerEnd m 5, cornerEnd m 6, cornerEnd m 7]

/-- Ends of the nine actual straight runs, including the final seam. -/
def runEnd (m : ℕ) : Fin 9 → ℝ :=
  ![cornerStart m 0, cornerStart m 1, cornerStart m 2, cornerStart m 3,
    cornerStart m 4, cornerStart m 5, cornerStart m 6, cornerStart m 7, period m]

/-- The nine actual closed straight-run source intervals. -/
def runInterval (m : ℕ) (r : Fin 9) : Set ℝ := Icc (runStart m r) (runEnd m r)

@[simp] theorem runStart_zero (m : ℕ) : runStart m 0 = 0 := rfl
@[simp] theorem runEnd_last (m : ℕ) : runEnd m 8 = period m := rfl

@[simp] theorem runEnd_castSucc (m : ℕ) (i : Fin 8) :
    runEnd m i.castSucc = cornerStart m i := by
  fin_cases i <;> rfl

@[simp] theorem runStart_succ (m : ℕ) (i : Fin 8) :
    runStart m i.succ = cornerEnd m i := by
  fin_cases i <;> rfl

/-- All eighteen endpoints, in the actual alternating run/corner order. -/
def boundaryTime (m : ℕ) : Fin 18 → ℝ :=
  ![0, cornerStart m 0, cornerEnd m 0,
    cornerStart m 1, cornerEnd m 1, cornerStart m 2, cornerEnd m 2,
    cornerStart m 3, cornerEnd m 3, cornerStart m 4, cornerEnd m 4,
    cornerStart m 5, cornerEnd m 5, cornerStart m 6, cornerEnd m 6,
    cornerStart m 7, cornerEnd m 7, period m]

@[simp] theorem boundaryTime_zero (m : ℕ) : boundaryTime m 0 = 0 := rfl
@[simp] theorem boundaryTime_last (m : ℕ) : boundaryTime m 17 = period m := rfl

/-- The seventeen successive closed source intervals. -/
def sourceInterval (m : ℕ) (p : Fin 17) : Set ℝ :=
  Icc (boundaryTime m p.castSucc) (boundaryTime m p.succ)

/-- The endpoint convention that assigns each internal seam to its outgoing piece. -/
def sourceHalfOpenInterval (m : ℕ) (p : Fin 17) : Set ℝ :=
  Ico (boundaryTime m p.castSucc) (boundaryTime m p.succ)

/-- Index of a straight run in the alternating seventeen-piece partition. -/
def runPiece (r : Fin 9) : Fin 17 := ⟨2 * r.val, by omega⟩

/-- Index of a rounded corner in the alternating seventeen-piece partition. -/
def cornerPiece (i : Fin 8) : Fin 17 := ⟨2 * i.val + 1, by omega⟩

@[simp] theorem boundaryTime_runStart (m : ℕ) (r : Fin 9) :
    boundaryTime m (runPiece r).castSucc = runStart m r := by
  fin_cases r <;> rfl

@[simp] theorem boundaryTime_runEnd (m : ℕ) (r : Fin 9) :
    boundaryTime m (runPiece r).succ = runEnd m r := by
  fin_cases r <;> rfl

@[simp] theorem boundaryTime_cornerStart (m : ℕ) (i : Fin 8) :
    boundaryTime m (cornerPiece i).castSucc = cornerStart m i := by
  fin_cases i <;> rfl

@[simp] theorem boundaryTime_cornerEnd (m : ℕ) (i : Fin 8) :
    boundaryTime m (cornerPiece i).succ = cornerEnd m i := by
  fin_cases i <;> rfl

@[simp] theorem sourceInterval_run (m : ℕ) (r : Fin 9) :
    sourceInterval m (runPiece r) = runInterval m r := by
  fin_cases r <;> rfl

@[simp] theorem sourceInterval_corner (m : ℕ) (i : Fin 8) :
    sourceInterval m (cornerPiece i) = cornerInterval m i := by
  fin_cases i <;> rfl

/-- Strict ordering of the actual endpoints, with positive run and corner lengths. -/
theorem boundaryTime_strictMono (m : ℕ) : StrictMono (boundaryTime m) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro p
  have hA := width_ge_two m
  fin_cases p <;>
    norm_num [boundaryTime, cornerStart, cornerEnd, cornerTime, radius, period] <;>
    linarith

theorem boundaryTime_bounds (m : ℕ) (k : Fin 18) :
    0 ≤ boundaryTime m k ∧ boundaryTime m k ≤ period m := by
  have h := (boundaryTime_strictMono m).monotone
  constructor
  · simpa using h (show (0 : Fin 18) ≤ k from Fin.zero_le k)
  · simpa using h (show k ≤ (17 : Fin 18) from by omega)

theorem sourceInterval_endpoints (m : ℕ) (p : Fin 17) :
    0 ≤ boundaryTime m p.castSucc ∧
      boundaryTime m p.castSucc < boundaryTime m p.succ ∧
      boundaryTime m p.succ ≤ period m := by
  exact ⟨(boundaryTime_bounds m p.castSucc).1,
    boundaryTime_strictMono m (by simp), (boundaryTime_bounds m p.succ).2⟩

theorem runInterval_endpoints (m : ℕ) (r : Fin 9) :
    0 ≤ runStart m r ∧ runStart m r < runEnd m r ∧ runEnd m r ≤ period m := by
  have h := sourceInterval_endpoints m (runPiece r)
  fin_cases r <;> exact h

theorem cornerInterval_endpoints (m : ℕ) (i : Fin 8) :
    0 < cornerStart m i ∧ cornerStart m i < cornerEnd m i ∧
      cornerEnd m i < period m := by
  have hfirst := first_corner_after_seam m
  have hlast := last_corner_before_seam m
  have hlo := cornerTime_ge_first m i
  have hhi := cornerTime_le_last m i
  dsimp [cornerStart, cornerEnd]
  constructor
  · linarith
  constructor
  · linarith [radius_pos]
  · linarith

theorem sourceInterval_subset (m : ℕ) (p : Fin 17) :
    sourceInterval m p ⊆ Icc 0 (period m) := by
  intro t ht
  have h := sourceInterval_endpoints m p
  exact ⟨h.1.trans ht.1, ht.2.trans h.2.2⟩

theorem runInterval_subset (m : ℕ) (r : Fin 9) :
    runInterval m r ⊆ Icc 0 (period m) := by
  rw [← sourceInterval_run]
  exact sourceInterval_subset m (runPiece r)

theorem cornerInterval_subset (m : ℕ) (i : Fin 8) :
    cornerInterval m i ⊆ Ioo 0 (period m) := by
  intro t ht
  have h := cornerInterval_endpoints m i
  exact ⟨h.1.trans_le ht.1, ht.2.trans_lt h.2.2⟩

/-- Every source clock before the terminal seam lies in an actual half-open piece. -/
theorem sourceHalfOpenInterval_cover (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    ∃ p : Fin 17, t ∈ sourceHalfOpenInterval m p := by
  classical
  let P : ℕ → Prop := fun n => ∃ hn : n < 18, t < boundaryTime m ⟨n, hn⟩
  have hex : ∃ n, P n := ⟨17, by simpa [P] using ht.2⟩
  obtain ⟨hn, hupper⟩ := Nat.find_spec hex
  have hpos : 0 < Nat.find hex := by
    by_contra h
    have hz : Nat.find hex = 0 := by omega
    have : t < 0 := by simpa [hz] using hupper
    linarith [ht.1]
  let p : Fin 17 := ⟨Nat.find hex - 1, by omega⟩
  refine ⟨p, ?_, ?_⟩
  · change boundaryTime m p.castSucc ≤ t
    by_contra h
    have hprev : P (Nat.find hex - 1) := ⟨by omega, lt_of_not_ge h⟩
    exact Nat.find_min hex (by omega) hprev
  · change t < boundaryTime m p.succ
    convert hupper using 1
    congr 1
    apply Fin.ext
    dsimp [p]
    omega

theorem sourceInterval_cover_closed (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 (period m)) :
    ∃ p : Fin 17, t ∈ sourceInterval m p := by
  rcases lt_or_eq_of_le ht.2 with hlt | heq
  · obtain ⟨p, hp⟩ := sourceHalfOpenInterval_cover m t ⟨ht.1, hlt⟩
    exact ⟨p, hp.1, hp.2.le⟩
  · refine ⟨16, ?_⟩
    subst t
    exact ⟨(sourceInterval_endpoints m 16).2.1.le, le_rfl⟩

theorem sourceInterval_kind (m : ℕ) (p : Fin 17) :
    (∃ r : Fin 9, sourceInterval m p = runInterval m r) ∨
      ∃ i : Fin 8, sourceInterval m p = cornerInterval m i := by
  fin_cases p
  · exact Or.inl ⟨0, rfl⟩
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inl ⟨2, rfl⟩
  · exact Or.inr ⟨2, rfl⟩
  · exact Or.inl ⟨3, rfl⟩
  · exact Or.inr ⟨3, rfl⟩
  · exact Or.inl ⟨4, rfl⟩
  · exact Or.inr ⟨4, rfl⟩
  · exact Or.inl ⟨5, rfl⟩
  · exact Or.inr ⟨5, rfl⟩
  · exact Or.inl ⟨6, rfl⟩
  · exact Or.inr ⟨6, rfl⟩
  · exact Or.inl ⟨7, rfl⟩
  · exact Or.inr ⟨7, rfl⟩
  · exact Or.inl ⟨8, rfl⟩

/-- Actual closed run/corner coverage, including both representatives of the seam. -/
theorem source_interval_cover_closed (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 (period m)) :
    (∃ r : Fin 9, t ∈ runInterval m r) ∨ ∃ i : Fin 8, t ∈ cornerInterval m i := by
  obtain ⟨p, hp⟩ := sourceInterval_cover_closed m t ht
  rcases sourceInterval_kind m p with ⟨r, hr⟩ | ⟨i, hi⟩
  · exact Or.inl ⟨r, hr ▸ hp⟩
  · exact Or.inr ⟨i, hi ▸ hp⟩

/-- Actual coverage on the one-period source domain used for a closed family. -/
theorem source_interval_cover (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    (∃ r : Fin 9, t ∈ runInterval m r) ∨ ∃ i : Fin 8, t ∈ cornerInterval m i :=
  source_interval_cover_closed m t ⟨ht.1, ht.2.le⟩

/-- The closed interval union is exactly the entire source period. -/
theorem closed_interval_union (m : ℕ) :
    (⋃ r : Fin 9, runInterval m r) ∪ (⋃ i : Fin 8, cornerInterval m i) =
      Icc 0 (period m) := by
  ext t
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro (⟨r, hr⟩ | ⟨i, hi⟩)
    · exact runInterval_subset m r hr
    · have h := cornerInterval_subset m i hi
      exact ⟨h.1.le, h.2.le⟩
  · exact source_interval_cover_closed m t

theorem halfOpen_interval_union (m : ℕ) :
    (⋃ p : Fin 17, sourceHalfOpenInterval m p) = Ico 0 (period m) := by
  ext t
  simp only [mem_iUnion]
  constructor
  · rintro ⟨p, hp⟩
    have h := sourceInterval_endpoints m p
    exact ⟨h.1.trans hp.1, hp.2.trans_le h.2.2⟩
  · exact sourceHalfOpenInterval_cover m t

theorem sourceInterval_ordered (m : ℕ) (p q : Fin 17) (hpq : p < q) :
    boundaryTime m p.succ ≤ boundaryTime m q.castSucc :=
  (boundaryTime_strictMono m).monotone (by
    change p.val + 1 ≤ q.val
    change p.val < q.val at hpq
    omega)

/-- Nonadjacent closed pieces are separated by at least one positive piece. -/
theorem sourceInterval_nonadjacent_disjoint (m : ℕ) (p q : Fin 17)
    (hpq : p.val + 1 < q.val) : Disjoint (sourceInterval m p) (sourceInterval m q) := by
  have hord : boundaryTime m p.succ < boundaryTime m q.castSucc :=
    boundaryTime_strictMono m (by exact hpq)
  apply Set.disjoint_left.mpr
  intro t hp hq
  linarith [hp.2, hq.1]

@[simp] theorem sourceInterval_interior (m : ℕ) (p : Fin 17) :
    interior (sourceInterval m p) =
      Ioo (boundaryTime m p.castSucc) (boundaryTime m p.succ) := interior_Icc

/-- Distinct pieces have disjoint topological interiors. -/
theorem sourceInterval_interiors_disjoint (m : ℕ) (p q : Fin 17) (hpq : p ≠ q) :
    Disjoint (interior (sourceInterval m p)) (interior (sourceInterval m q)) := by
  apply Set.disjoint_left.mpr
  intro t hp hq
  rw [sourceInterval_interior] at hp hq
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · linarith [sourceInterval_ordered m p q hlt, hp.2, hq.1]
  · linarith [sourceInterval_ordered m q p hgt, hq.2, hp.1]

/-- The half-open endpoint convention gives complete pairwise disjointness. -/
theorem sourceHalfOpenInterval_disjoint (m : ℕ) (p q : Fin 17) (hpq : p ≠ q) :
    Disjoint (sourceHalfOpenInterval m p) (sourceHalfOpenInterval m q) := by
  apply Set.disjoint_left.mpr
  intro t hp hq
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · linarith [sourceInterval_ordered m p q hlt, hp.2, hq.1]
  · linarith [sourceInterval_ordered m q p hgt, hq.2, hp.1]

theorem sourceHalfOpenInterval_unique (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    ∃! p : Fin 17, t ∈ sourceHalfOpenInterval m p := by
  obtain ⟨p, hp⟩ := sourceHalfOpenInterval_cover m t ht
  refine ⟨p, hp, ?_⟩
  intro q hq
  by_contra hne
  exact Set.disjoint_left.mp (sourceHalfOpenInterval_disjoint m q p hne) hq hp

/-- Distinct straight runs are separated by a positive rounded-corner interval. -/
theorem runInterval_ordered (m : ℕ) (r s : Fin 9) (hrs : r < s) :
    runEnd m r < runStart m s := by
  have h : (runPiece r).succ < (runPiece s).castSucc := by
    change 2 * r.val + 1 < 2 * s.val
    change r.val < s.val at hrs
    omega
  simpa using boundaryTime_strictMono m h

/-- Distinct rounded corners leave a positive straight-run interval between them. -/
theorem cornerInterval_ordered (m : ℕ) (i j : Fin 8) (hij : i < j) :
    cornerEnd m i < cornerStart m j := by
  have h := cornerTime_gap m i j hij
  norm_num [cornerEnd, cornerStart, radius]
  linarith

theorem runInterval_disjoint (m : ℕ) (r s : Fin 9) (hrs : r ≠ s) :
    Disjoint (runInterval m r) (runInterval m s) := by
  apply Set.disjoint_left.mpr
  intro t hr hs
  rcases lt_or_gt_of_ne hrs with hlt | hgt
  · linarith [runInterval_ordered m r s hlt, hr.2, hs.1]
  · linarith [runInterval_ordered m s r hgt, hs.2, hr.1]

theorem cornerInterval_disjoint (m : ℕ) (i j : Fin 8) (hij : i ≠ j) :
    Disjoint (cornerInterval m i) (cornerInterval m j) := by
  apply Set.disjoint_left.mpr
  intro t hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · linarith [cornerInterval_ordered m i j hlt, hi.2, hj.1]
  · linarith [cornerInterval_ordered m j i hgt, hj.2, hi.1]

theorem runInterval_interiors_disjoint (m : ℕ) (r s : Fin 9) (hrs : r ≠ s) :
    Disjoint (interior (runInterval m r)) (interior (runInterval m s)) := by
  rw [← sourceInterval_run, ← sourceInterval_run]
  apply sourceInterval_interiors_disjoint
  intro h
  apply hrs
  apply Fin.ext
  have hv := congrArg Fin.val h
  dsimp [runPiece] at hv
  omega

theorem cornerInterval_interiors_disjoint (m : ℕ) (i j : Fin 8) (hij : i ≠ j) :
    Disjoint (interior (cornerInterval m i)) (interior (cornerInterval m j)) := by
  rw [← sourceInterval_corner, ← sourceInterval_corner]
  apply sourceInterval_interiors_disjoint
  intro h
  apply hij
  apply Fin.ext
  have hv := congrArg Fin.val h
  dsimp [cornerPiece] at hv
  omega

theorem run_corner_interiors_disjoint (m : ℕ) (r : Fin 9) (i : Fin 8) :
    Disjoint (interior (runInterval m r)) (interior (cornerInterval m i)) := by
  rw [← sourceInterval_run, ← sourceInterval_corner]
  apply sourceInterval_interiors_disjoint
  intro h
  have hv := congrArg Fin.val h
  dsimp [runPiece, cornerPiece] at hv
  omega

/-- Each incoming run meets its corner exactly at the smoothing start. -/
theorem run_corner_intersection_incoming (m : ℕ) (i : Fin 8) :
    runInterval m i.castSucc ∩ cornerInterval m i = {cornerStart m i} := by
  ext t
  have hr := runInterval_endpoints m i.castSucc
  have hc := cornerInterval_endpoints m i
  simp only [runInterval, cornerInterval, mem_inter_iff, mem_Icc, mem_singleton_iff,
    runEnd_castSucc]
  constructor
  · intro h
    linarith [h.1.2, h.2.1]
  · intro h
    subst t
    constructor
    · exact ⟨by simpa using hr.2.1.le, le_rfl⟩
    · exact ⟨le_rfl, hc.2.1.le⟩

/-- Each corner meets its outgoing run exactly at the smoothing end. -/
theorem corner_run_intersection_outgoing (m : ℕ) (i : Fin 8) :
    cornerInterval m i ∩ runInterval m i.succ = {cornerEnd m i} := by
  ext t
  have hr := runInterval_endpoints m i.succ
  have hc := cornerInterval_endpoints m i
  simp only [runInterval, cornerInterval, mem_inter_iff, mem_Icc, mem_singleton_iff,
    runStart_succ]
  constructor
  · intro h
    linarith [h.1.2, h.2.1]
  · intro h
    subst t
    constructor
    · exact ⟨hc.2.1.le, le_rfl⟩
    · exact ⟨le_rfl, by simpa using hr.2.1.le⟩

/-- A run has no closed intersection with any nonadjacent corner. -/
theorem run_corner_nonadjacent_disjoint (m : ℕ) (r : Fin 9) (i : Fin 8)
    (hin : r ≠ i.castSucc) (hout : r ≠ i.succ) :
    Disjoint (runInterval m r) (cornerInterval m i) := by
  have hinval : r.val ≠ i.val := by
    intro h
    exact hin (Fin.ext h)
  have houtval : r.val ≠ i.val + 1 := by
    intro h
    exact hout (Fin.ext h)
  rw [← sourceInterval_run, ← sourceInterval_corner]
  rcases lt_or_gt_of_ne hinval with hlt | hgt
  · apply sourceInterval_nonadjacent_disjoint
    dsimp [runPiece, cornerPiece]
    omega
  · apply Disjoint.symm
    apply sourceInterval_nonadjacent_disjoint
    dsimp [runPiece, cornerPiece]
    omega

/-- Every mixed closed intersection is exactly the prescribed adjacent endpoint. -/
theorem run_corner_intersection (m : ℕ) (r : Fin 9) (i : Fin 8) :
    runInterval m r ∩ cornerInterval m i =
      if r = i.castSucc then {cornerStart m i}
      else if r = i.succ then {cornerEnd m i} else ∅ := by
  by_cases hin : r = i.castSucc
  · simp only [hin, ite_eq_left, run_corner_intersection_incoming]
  · by_cases hout : r = i.succ
    · simp only [ite_eq_right hin, ite_eq_left hout]
      rw [hout, inter_comm, corner_run_intersection_outgoing]
    · simp only [ite_eq_right hin, ite_eq_right hout]
      exact Set.disjoint_iff_inter_eq_empty.mp (run_corner_nonadjacent_disjoint m r i hin hout)

@[simp] theorem initial_seam_mem (m : ℕ) : (0 : ℝ) ∈ runInterval m 0 :=
  ⟨le_rfl, (runInterval_endpoints m 0).2.1.le⟩

@[simp] theorem terminal_seam_mem (m : ℕ) : period m ∈ runInterval m 8 :=
  ⟨(runInterval_endpoints m 8).2.1.le, le_rfl⟩

theorem initial_seam_collar (m : ℕ) : Icc (0 : ℝ) 1 ⊆ runInterval m 0 := by
  intro t ht
  exact ⟨ht.1, ht.2.trans (first_corner_after_seam m).le⟩

theorem terminal_seam_collar (m : ℕ) :
    Icc (period m - 1) (period m) ⊆ runInterval m 8 := by
  intro t ht
  exact ⟨(last_corner_before_seam m).le.trans ht.1, ht.2⟩

@[simp] theorem sourceHalfOpenInterval_start_mem (m : ℕ) (p : Fin 17) :
    boundaryTime m p.castSucc ∈ sourceHalfOpenInterval m p :=
  ⟨le_rfl, (sourceInterval_endpoints m p).2.1⟩

@[simp] theorem sourceHalfOpenInterval_end_not_mem (m : ℕ) (p : Fin 17) :
    boundaryTime m p.succ ∉ sourceHalfOpenInterval m p := by
  intro h
  exact lt_irrefl _ h.2

end KnotHolonomy.Family.DoubleTwistIntervals
