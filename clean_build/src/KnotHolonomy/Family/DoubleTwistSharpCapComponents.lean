import KnotHolonomy.Family.DoubleTwistCapCornerStraightening
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Connected.Clopen

/-!
Literal sharp cap arc sets and their actual planar complementary components.
Every cap set is derived from the actual sharp source image. No free-group or
universal-property conclusion is assumed as input data.
-/
noncomputable section
open Set Function Topology
open scoped BigOperators unitInterval
set_option maxHeartbeats 1800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Family.DoubleTwistSharpCapComponents
open SmoothTwistBox DoubleTwistLayout DoubleTwistIntervals DoubleTwistPieceData
open DoubleTwistCapCornerStraightening

/-- Actual sharp source edges begin at the literal unsmoothed corner clocks. -/
def sharpRunStart (m : ℕ) : Fin 9 → ℝ :=
  ![0, cornerTime m 0, cornerTime m 1, cornerTime m 2, cornerTime m 3,
    cornerTime m 4, cornerTime m 5, cornerTime m 6, cornerTime m 7]
def sharpRunEnd (m : ℕ) : Fin 9 → ℝ :=
  ![cornerTime m 0, cornerTime m 1, cornerTime m 2, cornerTime m 3,
    cornerTime m 4, cornerTime m 5, cornerTime m 6, cornerTime m 7, period m]
def sharpRunInterval (m : ℕ) (r : Fin 9) : Set ℝ := Icc (sharpRunStart m r) (sharpRunEnd m r)

theorem runInterval_subset_sharpRunInterval (m : ℕ) (r : Fin 9) :
    runInterval m r ⊆ sharpRunInterval m r := by
  intro t ht
  have hl := ht.1
  have hu := ht.2
  fin_cases r <;> constructor <;>
    norm_num [sharpRunInterval, sharpRunStart, sharpRunEnd, runStart, runEnd,
      cornerStart, cornerEnd, radius] at * <;> linarith

theorem sharpRunInterval_subset_source (m : ℕ) (r : Fin 9) :
    sharpRunInterval m r ⊆ Icc 0 (period m) := by
  intro t ht
  have hl := ht.1
  have hu := ht.2
  have hw := width_ge_two m
  fin_cases r <;> constructor <;>
    norm_num [sharpRunInterval, sharpRunStart, sharpRunEnd, cornerTime, period] at * <;> linarith

theorem source_sharpRun_cover (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 (period m)) :
    ∃ r : Fin 9, t ∈ sharpRunInterval m r := by
  rcases source_interval_cover_closed m t ht with ⟨r, hr⟩ | ⟨i, hi⟩
  · exact ⟨r, runInterval_subset_sharpRunInterval m r hr⟩
  · have hl := hi.1
    have hu := hi.2
    have hw := width_ge_two m
    by_cases h : t ≤ cornerTime m i
    · refine ⟨i.castSucc, ?_⟩
      fin_cases i <;> constructor <;>
        norm_num [sharpRunInterval, sharpRunStart, sharpRunEnd, cornerStart, cornerEnd,
          cornerTime, radius] at * <;> linarith
    · refine ⟨i.succ, ?_⟩
      fin_cases i <;> constructor <;>
        norm_num [sharpRunInterval, sharpRunStart, sharpRunEnd, cornerStart, cornerEnd,
          cornerTime, radius, period] at * <;> linarith

private theorem sharpWeight_on_sharpRun (m : ℕ) (r : Fin 9) (i : Fin 8) (t : ℝ)
    (ht : t ∈ sharpRunInterval m r) :
    max 0 (t - cornerTime m i) = if i.val < r.val then t - cornerTime m i else 0 := by
  have hl := ht.1
  have hu := ht.2
  have hw := width_ge_two m
  fin_cases i <;> fin_cases r <;>
    norm_num [sharpRunStart, sharpRunEnd, cornerTime, period] at * <;>
    linarith

/-- The actual max-hinge source is affine on every complete sharp edge. -/
theorem sharpBaseline_eq_sharpRun (m : ℕ) (r : Fin 9) (t : ℝ)
    (ht : t ∈ sharpRunInterval m r) : sharpBaseline m t = runAffine m r t := by
  unfold sharpBaseline
  simp_rw [sharpWeight_on_sharpRun m r _ t ht]
  fin_cases r <;> ext j <;> fin_cases j <;>
    simp [runAffine, Fin.sum_univ_succ, startPoint, runVelocity, velocityJump, cornerTime, period] <;> ring

theorem runAffine_mem_sharpImage (m : ℕ) (r : Fin 9) (t : ℝ)
    (ht : t ∈ sharpRunInterval m r) : runAffine m r t ∈ sharpImage m :=
  ⟨t, sharpRunInterval_subset_source m r ht, sharpBaseline_eq_sharpRun m r t ht⟩

/-- The actual eight closed polygon segments; the two y=1 seam pieces are joined. -/
def literalPolygon (m : ℕ) : Set Space := {p | p 2 = 0 ∧
  ((-3 ≤ p 0 ∧ p 0 ≤ 2 * width m + 6 ∧ p 1 = 1) ∨
   (p 0 = 2 * width m + 6 ∧ -1 ≤ p 1 ∧ p 1 ≤ 1) ∨
   (-2 ≤ p 0 ∧ p 0 ≤ 2 * width m + 6 ∧ p 1 = -1) ∨
   (p 0 = -2 ∧ -3 ≤ p 1 ∧ p 1 ≤ -1) ∨
   (-2 ≤ p 0 ∧ p 0 ≤ 2 * width m + 7 ∧ p 1 = -3) ∨
   (p 0 = 2 * width m + 7 ∧ -3 ≤ p 1 ∧ p 1 ≤ 4) ∨
   (-3 ≤ p 0 ∧ p 0 ≤ 2 * width m + 7 ∧ p 1 = 4) ∨
   (p 0 = -3 ∧ 1 ≤ p 1 ∧ p 1 ≤ 4))}

theorem runAffine_mem_literalPolygon (m : ℕ) (r : Fin 9) (t : ℝ)
    (ht : t ∈ sharpRunInterval m r) : runAffine m r t ∈ literalPolygon m := by
  have hl := ht.1
  have hu := ht.2
  have hw := width_ge_two m
  change _ = 0 ∧ _
  constructor
  · fin_cases r <;> simp [runAffine]
  fin_cases r
  · left
    norm_num [runAffine, sharpRunStart, sharpRunEnd, cornerTime] at *
    constructor <;> linarith
  · right; left
    norm_num [runAffine, sharpRunStart, sharpRunEnd, cornerTime] at *
    constructor <;> linarith
  · right; right; left
    norm_num [runAffine, sharpRunStart, sharpRunEnd, cornerTime] at *
    constructor <;> linarith
  · right; right; right; left
    norm_num [runAffine, sharpRunStart, sharpRunEnd, cornerTime] at *
    constructor <;> linarith
  · right; right; right; right; left
    norm_num [runAffine, sharpRunStart, sharpRunEnd, cornerTime] at *
    constructor <;> linarith
  · right; right; right; right; right; left
    norm_num [runAffine, sharpRunStart, sharpRunEnd, cornerTime] at *
    constructor <;> linarith
  · right; right; right; right; right; right; left
    norm_num [runAffine, sharpRunStart, sharpRunEnd, cornerTime] at *
    constructor <;> linarith
  · right; right; right; right; right; right; right
    norm_num [runAffine, sharpRunStart, sharpRunEnd, cornerTime] at *
    constructor <;> linarith
  · left
    norm_num [runAffine, sharpRunStart, sharpRunEnd, cornerTime, period] at *
    constructor <;> linarith

/-- Whole actual sharp source image is contained in the literal closed polygon. -/
theorem sharpImage_subset_literalPolygon (m : ℕ) : sharpImage m ⊆ literalPolygon m := by
  rintro p ⟨t, ht, rfl⟩
  obtain ⟨r, hr⟩ := source_sharpRun_cover m t ht
  rw [sharpBaseline_eq_sharpRun m r t hr]
  exact runAffine_mem_literalPolygon m r t hr




/-- Every literal segment is attained by an actual closed source clock. -/
theorem literalPolygon_subset_sharpImage (m : ℕ) : literalPolygon m ⊆ sharpImage m := by
  intro p hp
  obtain ⟨hz, hs⟩ := hp
  have hw := width_ge_two m
  rcases hs with h | h | h | h | h | h | h | h
  · by_cases hx : 0 ≤ p 0
    · have ht : p 0 ∈ sharpRunInterval m 0 := by
        constructor <;> norm_num [sharpRunStart, sharpRunEnd, cornerTime] <;> linarith
      have he : runAffine m 0 (p 0) = p := by
        ext j
        fin_cases j <;> simp [runAffine] <;> linarith
      rw [← he]
      exact runAffine_mem_sharpImage m 0 _ ht
    · have ht : period m + p 0 ∈ sharpRunInterval m 8 := by
        constructor <;> norm_num [sharpRunStart, sharpRunEnd, cornerTime, period] <;> linarith
      have he : runAffine m 8 (period m + p 0) = p := by
        ext j
        fin_cases j <;> simp [runAffine, period] <;> linarith
      rw [← he]
      exact runAffine_mem_sharpImage m 8 _ ht
  · have ht : 2 * width m + 7 - p 1 ∈ sharpRunInterval m 1 := by
      constructor <;> norm_num [sharpRunStart, sharpRunEnd, cornerTime] <;> linarith
    have he : runAffine m 1 (2 * width m + 7 - p 1) = p := by
      ext j
      fin_cases j <;> simp [runAffine] <;> linarith
    rw [← he]
    exact runAffine_mem_sharpImage m 1 _ ht
  · have ht : 4 * width m + 14 - p 0 ∈ sharpRunInterval m 2 := by
      constructor <;> norm_num [sharpRunStart, sharpRunEnd, cornerTime] <;> linarith
    have he : runAffine m 2 (4 * width m + 14 - p 0) = p := by
      ext j
      fin_cases j <;> simp [runAffine] <;> linarith
    rw [← he]
    exact runAffine_mem_sharpImage m 2 _ ht
  · have ht : 4 * width m + 15 - p 1 ∈ sharpRunInterval m 3 := by
      constructor <;> norm_num [sharpRunStart, sharpRunEnd, cornerTime] <;> linarith
    have he : runAffine m 3 (4 * width m + 15 - p 1) = p := by
      ext j
      fin_cases j <;> simp [runAffine] <;> linarith
    rw [← he]
    exact runAffine_mem_sharpImage m 3 _ ht
  · have ht : p 0 + 4 * width m + 20 ∈ sharpRunInterval m 4 := by
      constructor <;> norm_num [sharpRunStart, sharpRunEnd, cornerTime] <;> linarith
    have he : runAffine m 4 (p 0 + 4 * width m + 20) = p := by
      ext j
      fin_cases j <;> simp [runAffine] <;> linarith
    rw [← he]
    exact runAffine_mem_sharpImage m 4 _ ht
  · have ht : p 1 + 6 * width m + 30 ∈ sharpRunInterval m 5 := by
      constructor <;> norm_num [sharpRunStart, sharpRunEnd, cornerTime] <;> linarith
    have he : runAffine m 5 (p 1 + 6 * width m + 30) = p := by
      ext j
      fin_cases j <;> simp [runAffine] <;> linarith
    rw [← he]
    exact runAffine_mem_sharpImage m 5 _ ht
  · have ht : 8 * width m + 41 - p 0 ∈ sharpRunInterval m 6 := by
      constructor <;> norm_num [sharpRunStart, sharpRunEnd, cornerTime] <;> linarith
    have he : runAffine m 6 (8 * width m + 41 - p 0) = p := by
      ext j
      fin_cases j <;> simp [runAffine] <;> linarith
    rw [← he]
    exact runAffine_mem_sharpImage m 6 _ ht
  · have ht : 8 * width m + 48 - p 1 ∈ sharpRunInterval m 7 := by
      constructor <;> norm_num [sharpRunStart, sharpRunEnd, cornerTime] <;> linarith
    have he : runAffine m 7 (8 * width m + 48 - p 1) = p := by
      ext j
      fin_cases j <;> simp [runAffine] <;> linarith
    rw [← he]
    exact runAffine_mem_sharpImage m 7 _ ht

/-- Actual sharpImage is exactly the literal eight-segment polygon for every m. -/
theorem sharpImage_eq_literalPolygon (m : ℕ) : sharpImage m = literalPolygon m :=
  Set.Subset.antisymm (sharpImage_subset_literalPolygon m) (literalPolygon_subset_sharpImage m)

/-- The cap plane uses actual spatial coordinates (x,y), with height z=0. -/
abbrev CapPlane := Fin 2 → ℝ
def toSpatial (p : CapPlane) : Space := ![p 0, p 1, 0]

def leftUArc (a b d : ℝ) (p : CapPlane) : Prop :=
  (a ≤ p 0 ∧ p 1 = b) ∨ (a ≤ p 0 ∧ p 1 = d) ∨ (p 0 = a ∧ b ≤ p 1 ∧ p 1 ≤ d)
def rightUArc (a b d : ℝ) (p : CapPlane) : Prop :=
  (p 0 ≤ a ∧ p 1 = b) ∨ (p 0 ≤ a ∧ p 1 = d) ∨ (p 0 = a ∧ b ≤ p 1 ∧ p 1 ≤ d)

def leftArcs (p : CapPlane) : Prop := leftUArc (-2) (-3) (-1) p ∨ leftUArc (-3) 1 4 p
def rightArcs (m : ℕ) (p : CapPlane) : Prop :=
  rightUArc (2 * width m + 6) (-1) 1 p ∨ rightUArc (2 * width m + 7) (-3) 4 p

def leftCapArcSet (m : ℕ) : Set CapPlane := {p | p 0 < width m + 3 ∧ leftArcs p}
def rightCapArcSet (m : ℕ) : Set CapPlane := {p | width m + 1 < p 0 ∧ rightArcs m p}

def leftCapComplementSet (m : ℕ) : Set CapPlane :=
  {p | p 0 < width m + 3 ∧ toSpatial p ∉ sharpImage m}
def rightCapComplementSet (m : ℕ) : Set CapPlane :=
  {p | width m + 1 < p 0 ∧ toSpatial p ∉ sharpImage m}

/-- Actual literal three left component regions: lower, upper, exterior. -/
def leftComponentRegion (m : ℕ) : Fin 3 → Set CapPlane :=
  ![{p | p 0 < width m + 3 ∧ -2 < p 0 ∧ -3 < p 1 ∧ p 1 < -1},
    {p | p 0 < width m + 3 ∧ -3 < p 0 ∧ 1 < p 1 ∧ p 1 < 4},
    {p | p 0 < width m + 3 ∧ (p 0 < -2 ∨ p 1 < -3 ∨ -1 < p 1) ∧
      (p 0 < -3 ∨ p 1 < 1 ∨ 4 < p 1)}]

/-- Actual literal three right component regions: inner, between, exterior. -/
def rightComponentRegion (m : ℕ) : Fin 3 → Set CapPlane :=
  ![{p | width m + 1 < p 0 ∧ p 0 < 2 * width m + 6 ∧ -1 < p 1 ∧ p 1 < 1},
    {p | width m + 1 < p 0 ∧ p 0 < 2 * width m + 7 ∧ -3 < p 1 ∧ p 1 < 4 ∧
      (2 * width m + 6 < p 0 ∨ p 1 < -1 ∨ 1 < p 1)},
    {p | width m + 1 < p 0 ∧ (2 * width m + 7 < p 0 ∨ p 1 < -3 ∨ 4 < p 1)}]

def leftAnchorPoint : Fin 3 → CapPlane := ![![-1, -2], ![-2, 2], ![-4, 0]]
def rightAnchorPoint (m : ℕ) : Fin 3 → CapPlane :=
  ![![width m + 2, 0], ![2 * width m + 13 / 2, 0], ![2 * width m + 8, 0]]



/-- On the literal left halfspace the actual sharp image is exactly the two cap arcs. -/
theorem leftCap_mem_iff (m : ℕ) (p : CapPlane) (hp : p 0 < width m + 3) :
    toSpatial p ∈ sharpImage m ↔ leftArcs p := by
  rw [sharpImage_eq_literalPolygon]
  simp [literalPolygon, toSpatial]
  have hw := width_ge_two m
  constructor
  · intro h
    rcases h with h | h | h | h | h | h | h | h
    · exact Or.inr (Or.inl ⟨h.1, h.2.2⟩)
    · exfalso; linarith [h.1]
    · exact Or.inl (Or.inr (Or.inl ⟨h.1, h.2.2⟩))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inl (Or.inl ⟨h.1, h.2.2⟩)
    · exfalso; linarith [h.1]
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.2⟩))
    · exact Or.inr (Or.inr (Or.inr h))
  · intro h
    rcases h with (h | h | h) | (h | h | h)
    · right; right; right; right; left
      exact ⟨h.1, by linarith, h.2⟩
    · right; right; left
      exact ⟨h.1, by linarith, h.2⟩
    · right; right; right; left
      exact h
    · left
      exact ⟨h.1, by linarith, h.2⟩
    · right; right; right; right; right; right; left
      exact ⟨h.1, by linarith, h.2⟩
    · right; right; right; right; right; right; right
      exact h

/-- On the literal right halfspace the actual sharp image is exactly the nested cap arcs. -/
theorem rightCap_mem_iff (m : ℕ) (p : CapPlane) (hp : width m + 1 < p 0) :
    toSpatial p ∈ sharpImage m ↔ rightArcs m p := by
  rw [sharpImage_eq_literalPolygon]
  simp [literalPolygon, toSpatial]
  have hw := width_ge_two m
  constructor
  · intro h
    rcases h with h | h | h | h | h | h | h | h
    · exact Or.inl (Or.inr (Or.inl ⟨h.2.1, h.2.2⟩))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inl (Or.inl ⟨h.2.1, h.2.2⟩)
    · exfalso; linarith [h.1]
    · exact Or.inr (Or.inl ⟨h.2.1, h.2.2⟩)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl ⟨h.2.1, h.2.2⟩))
    · exfalso; linarith [h.1]
  · intro h
    rcases h with (h | h | h) | (h | h | h)
    · right; right; left
      exact ⟨by linarith, h.1, h.2⟩
    · left
      exact ⟨by linarith, h.1, h.2⟩
    · right; left
      exact h
    · right; right; right; right; left
      exact ⟨by linarith, h.1, h.2⟩
    · right; right; right; right; right; right; left
      exact ⟨by linarith, h.1, h.2⟩
    · right; right; right; right; right; left
      exact h

/-- Actual point-set equality after restricting to the left spatial halfspace. -/
theorem leftCapArcSet_eq (m : ℕ) :
    leftCapArcSet m = {p | p 0 < width m + 3 ∧ toSpatial p ∈ sharpImage m} := by
  ext p
  constructor
  · rintro ⟨hp, ha⟩
    exact ⟨hp, (leftCap_mem_iff m p hp).mpr ha⟩
  · rintro ⟨hp, ha⟩
    exact ⟨hp, (leftCap_mem_iff m p hp).mp ha⟩

theorem rightCapArcSet_eq (m : ℕ) :
    rightCapArcSet m = {p | width m + 1 < p 0 ∧ toSpatial p ∈ sharpImage m} := by
  ext p
  constructor
  · rintro ⟨hp, ha⟩
    exact ⟨hp, (rightCap_mem_iff m p hp).mpr ha⟩
  · rintro ⟨hp, ha⟩
    exact ⟨hp, (rightCap_mem_iff m p hp).mp ha⟩

private theorem leftUArc_complement_iff (a b d : ℝ) (hbd : b < d) (p : CapPlane) :
    ¬ leftUArc a b d p ↔
      (a < p 0 ∧ b < p 1 ∧ p 1 < d) ∨ (p 0 < a ∨ p 1 < b ∨ d < p 1) := by
  constructor
  · intro h
    by_cases hx : p 0 < a
    · exact Or.inr (Or.inl hx)
    by_cases hb : p 1 < b
    · exact Or.inr (Or.inr (Or.inl hb))
    by_cases hd : d < p 1
    · exact Or.inr (Or.inr (Or.inr hd))
    have hxle : a ≤ p 0 := le_of_not_gt hx
    have hble : b ≤ p 1 := le_of_not_gt hb
    have hdle : p 1 ≤ d := le_of_not_gt hd
    have hxl : a < p 0 := by
      by_contra hn
      have he : p 0 = a := le_antisymm (le_of_not_gt hn) hxle
      exact h (Or.inr (Or.inr ⟨he, hble, hdle⟩))
    have hbl : b < p 1 := by
      by_contra hn
      have he : p 1 = b := le_antisymm (le_of_not_gt hn) hble
      exact h (Or.inl ⟨hxle, he⟩)
    have hdl : p 1 < d := by
      by_contra hn
      have he : p 1 = d := le_antisymm hdle (le_of_not_gt hn)
      exact h (Or.inr (Or.inl ⟨hxle, he⟩))
    exact Or.inl ⟨hxl, hbl, hdl⟩
  · intro h ha
    rcases h with h | h | h | h <;> rcases ha with ha | ha | ha <;> linarith

private theorem rightUArc_complement_iff (a b d : ℝ) (hbd : b < d) (p : CapPlane) :
    ¬ rightUArc a b d p ↔
      (p 0 < a ∧ b < p 1 ∧ p 1 < d) ∨ (a < p 0 ∨ p 1 < b ∨ d < p 1) := by
  simpa [leftUArc, rightUArc] using
    leftUArc_complement_iff (-a) b d hbd (![ -p 0, p 1] : CapPlane)

private theorem leftArcs_complement_iff (p : CapPlane) : ¬ leftArcs p ↔
    (-2 < p 0 ∧ -3 < p 1 ∧ p 1 < -1) ∨
    (-3 < p 0 ∧ 1 < p 1 ∧ p 1 < 4) ∨
    ((p 0 < -2 ∨ p 1 < -3 ∨ -1 < p 1) ∧ (p 0 < -3 ∨ p 1 < 1 ∨ 4 < p 1)) := by
  have hl := leftUArc_complement_iff (-2) (-3) (-1) (by norm_num) p
  have hu := leftUArc_complement_iff (-3) 1 4 (by norm_num) p
  constructor
  · intro h
    have hh := not_or.mp h
    rcases hl.mp hh.1 with hp | he
    · exact Or.inl hp
    · rcases hu.mp hh.2 with hp | he'
      · exact Or.inr (Or.inl hp)
      · exact Or.inr (Or.inr ⟨he, he'⟩)
  · intro h
    apply not_or.mpr
    rcases h with hp | hp | ⟨he, he'⟩
    · exact ⟨hl.mpr (Or.inl hp), hu.mpr (Or.inr (Or.inr (Or.inl (by linarith [hp.2.2]))))⟩
    · exact ⟨hl.mpr (Or.inr (Or.inr (Or.inr (by linarith [hp.2.1])))), hu.mpr (Or.inl hp)⟩
    · exact ⟨hl.mpr (Or.inr he), hu.mpr (Or.inr he')⟩

private theorem rightArcs_complement_iff (m : ℕ) (p : CapPlane) : ¬ rightArcs m p ↔
    (p 0 < 2 * width m + 6 ∧ -1 < p 1 ∧ p 1 < 1) ∨
    (p 0 < 2 * width m + 7 ∧ -3 < p 1 ∧ p 1 < 4 ∧
      (2 * width m + 6 < p 0 ∨ p 1 < -1 ∨ 1 < p 1)) ∨
    (2 * width m + 7 < p 0 ∨ p 1 < -3 ∨ 4 < p 1) := by
  have hi := rightUArc_complement_iff (2 * width m + 6) (-1) 1 (by norm_num) p
  have ho := rightUArc_complement_iff (2 * width m + 7) (-3) 4 (by norm_num) p
  constructor
  · intro h
    have hh := not_or.mp h
    rcases hi.mp hh.1 with hp | he
    · exact Or.inl hp
    · rcases ho.mp hh.2 with hp | he'
      · exact Or.inr (Or.inl ⟨hp.1, hp.2.1, hp.2.2, he⟩)
      · exact Or.inr (Or.inr he')
  · intro h
    apply not_or.mpr
    rcases h with hp | hp | he
    · exact ⟨hi.mpr (Or.inl hp), ho.mpr (Or.inl ⟨by linarith [hp.1],
        by linarith [hp.2.1], by linarith [hp.2.2]⟩)⟩
    · exact ⟨hi.mpr (Or.inr hp.2.2.2), ho.mpr (Or.inl ⟨hp.1, hp.2.1, hp.2.2.1⟩)⟩
    · refine ⟨hi.mpr (Or.inr ?_), ho.mpr (Or.inr he)⟩
      rcases he with hx | hy | hy
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))

/-- Exact three-region partition of the actual left cap-plane complement. -/
theorem leftCapComplement_partition (m : ℕ) (p : CapPlane) :
    p ∈ leftCapComplementSet m ↔ ∃ j : Fin 3, p ∈ leftComponentRegion m j := by
  constructor
  · rintro ⟨hH, hn⟩
    have hna : ¬ leftArcs p := fun ha => hn ((leftCap_mem_iff m p hH).mpr ha)
    rcases leftArcs_complement_iff p |>.mp hna with hl | hu | he
    · exact ⟨0, hH, hl⟩
    · exact ⟨1, hH, hu⟩
    · exact ⟨2, hH, he⟩
  · rintro ⟨j, hj⟩
    fin_cases j
    all_goals have hH : p 0 < width m + 3 := hj.1
    all_goals refine ⟨hH, ?_⟩
    all_goals intro h
    all_goals have ha := (leftCap_mem_iff m p hH).mp h
    · exact (leftArcs_complement_iff p).mpr (Or.inl hj.2) ha
    · exact (leftArcs_complement_iff p).mpr (Or.inr (Or.inl hj.2)) ha
    · exact (leftArcs_complement_iff p).mpr (Or.inr (Or.inr hj.2)) ha

/-- Exact three-region partition of the actual right cap-plane complement. -/
theorem rightCapComplement_partition (m : ℕ) (p : CapPlane) :
    p ∈ rightCapComplementSet m ↔ ∃ j : Fin 3, p ∈ rightComponentRegion m j := by
  constructor
  · rintro ⟨hH, hn⟩
    have hna : ¬ rightArcs m p := fun ha => hn ((rightCap_mem_iff m p hH).mpr ha)
    rcases rightArcs_complement_iff m p |>.mp hna with hi | hb | he
    · exact ⟨0, hH, hi⟩
    · exact ⟨1, hH, hb⟩
    · exact ⟨2, hH, he⟩
  · rintro ⟨j, hj⟩
    fin_cases j
    all_goals have hH : width m + 1 < p 0 := hj.1
    all_goals refine ⟨hH, ?_⟩
    all_goals intro h
    all_goals have ha := (rightCap_mem_iff m p hH).mp h
    · exact (rightArcs_complement_iff m p).mpr (Or.inl hj.2) ha
    · exact (rightArcs_complement_iff m p).mpr (Or.inr (Or.inl hj.2)) ha
    · exact (rightArcs_complement_iff m p).mpr (Or.inr (Or.inr hj.2)) ha



/-- Actual affine interpolation in one coordinate. -/
def blend (t x a : ℝ) : ℝ := (1 - t) * x + t * a

private theorem blend_lt (t : unitInterval) {x a b : ℝ} (hx : x < b) (ha : a < b) :
    blend t.val x a < b := by
  simpa [blend, smul_eq_mul] using
    (convex_Iio (𝕜 := ℝ) b) hx ha (by linarith [t.property.2]) t.property.1 (by ring)

private theorem blend_gt (t : unitInterval) {x a b : ℝ} (hx : b < x) (ha : b < a) :
    b < blend t.val x a := by
  simpa [blend, smul_eq_mul] using
    (convex_Ioi (𝕜 := ℝ) b) hx ha (by linarith [t.property.2]) t.property.1 (by ring)

abbrev LeftComponent (m : ℕ) (j : Fin 3) := ↥(leftComponentRegion m j)
abbrev RightComponent (m : ℕ) (j : Fin 3) := ↥(rightComponentRegion m j)

theorem leftAnchorPoint_mem (m : ℕ) (j : Fin 3) : leftAnchorPoint j ∈ leftComponentRegion m j := by
  have hw := width_ge_two m
  fin_cases j <;> norm_num [leftAnchorPoint, leftComponentRegion] <;> linarith

theorem rightAnchorPoint_mem (m : ℕ) (j : Fin 3) : rightAnchorPoint m j ∈ rightComponentRegion m j := by
  have hw := width_ge_two m
  fin_cases j <;> norm_num [rightAnchorPoint, rightComponentRegion] <;> linarith

def leftAnchor (m : ℕ) (j : Fin 3) : LeftComponent m j := ⟨leftAnchorPoint j, leftAnchorPoint_mem m j⟩
def rightAnchor (m : ℕ) (j : Fin 3) : RightComponent m j := ⟨rightAnchorPoint m j, rightAnchorPoint_mem m j⟩

def leftHorizontal (j : Fin 3) (t : unitInterval) (p : CapPlane) : CapPlane :=
  ![blend t.val (p 0) (leftAnchorPoint j 0), p 1]
def leftVertical (j : Fin 3) (t : unitInterval) (p : CapPlane) : CapPlane :=
  ![leftAnchorPoint j 0, blend t.val (p 1) (leftAnchorPoint j 1)]
def rightHorizontal (m : ℕ) (j : Fin 3) (t : unitInterval) (p : CapPlane) : CapPlane :=
  ![blend t.val (p 0) (rightAnchorPoint m j 0), p 1]
def rightVertical (m : ℕ) (j : Fin 3) (t : unitInterval) (p : CapPlane) : CapPlane :=
  ![rightAnchorPoint m j 0, blend t.val (p 1) (rightAnchorPoint m j 1)]

/-- The actual horizontal stage stays in each left component. -/
theorem leftHorizontal_mem (m : ℕ) (j : Fin 3) (t : unitInterval) (p : CapPlane)
    (hp : p ∈ leftComponentRegion m j) : leftHorizontal j t p ∈ leftComponentRegion m j := by
  have hw := width_ge_two m
  fin_cases j
  · change p 0 < width m + 3 ∧ -2 < p 0 ∧ -3 < p 1 ∧ p 1 < -1 at hp
    change blend t.val (p 0) (-1) < width m + 3 ∧ -2 < blend t.val (p 0) (-1) ∧ -3 < p 1 ∧ p 1 < -1
    exact ⟨blend_lt t hp.1 (by linarith), blend_gt t hp.2.1 (by norm_num), hp.2.2⟩
  · change p 0 < width m + 3 ∧ -3 < p 0 ∧ 1 < p 1 ∧ p 1 < 4 at hp
    change blend t.val (p 0) (-2) < width m + 3 ∧ -3 < blend t.val (p 0) (-2) ∧ 1 < p 1 ∧ p 1 < 4
    exact ⟨blend_lt t hp.1 (by linarith), blend_gt t hp.2.1 (by norm_num), hp.2.2⟩
  · change p 0 < width m + 3 ∧ (p 0 < -2 ∨ p 1 < -3 ∨ -1 < p 1) ∧
        (p 0 < -3 ∨ p 1 < 1 ∨ 4 < p 1) at hp
    change blend t.val (p 0) (-4) < width m + 3 ∧
      (blend t.val (p 0) (-4) < -2 ∨ p 1 < -3 ∨ -1 < p 1) ∧
      (blend t.val (p 0) (-4) < -3 ∨ p 1 < 1 ∨ 4 < p 1)
    refine ⟨blend_lt t hp.1 (by linarith), ?_, ?_⟩
    · rcases hp.2.1 with hx | hy | hy
      · exact Or.inl (blend_lt t hx (by norm_num))
      · exact Or.inr (Or.inl hy)
      · exact Or.inr (Or.inr hy)
    · rcases hp.2.2 with hx | hy | hy
      · exact Or.inl (blend_lt t hx (by norm_num))
      · exact Or.inr (Or.inl hy)
      · exact Or.inr (Or.inr hy)

/-- The actual vertical stage stays in each left component. -/
theorem leftVertical_mem (m : ℕ) (j : Fin 3) (t : unitInterval) (p : CapPlane)
    (hp : p ∈ leftComponentRegion m j) : leftVertical j t p ∈ leftComponentRegion m j := by
  have hw := width_ge_two m
  fin_cases j
  · change p 0 < width m + 3 ∧ -2 < p 0 ∧ -3 < p 1 ∧ p 1 < -1 at hp
    change -1 < width m + 3 ∧ (-2 : ℝ) < -1 ∧
      -3 < blend t.val (p 1) (-2) ∧ blend t.val (p 1) (-2) < -1
    exact ⟨by linarith, by norm_num, blend_gt t hp.2.2.1 (by norm_num), blend_lt t hp.2.2.2 (by norm_num)⟩
  · change p 0 < width m + 3 ∧ -3 < p 0 ∧ 1 < p 1 ∧ p 1 < 4 at hp
    change -2 < width m + 3 ∧ (-3 : ℝ) < -2 ∧
      1 < blend t.val (p 1) 2 ∧ blend t.val (p 1) 2 < 4
    exact ⟨by linarith, by norm_num, blend_gt t hp.2.2.1 (by norm_num), blend_lt t hp.2.2.2 (by norm_num)⟩
  · change -4 < width m + 3 ∧
      ((-4 : ℝ) < -2 ∨ blend t.val (p 1) 0 < -3 ∨ -1 < blend t.val (p 1) 0) ∧
      ((-4 : ℝ) < -3 ∨ blend t.val (p 1) 0 < 1 ∨ 4 < blend t.val (p 1) 0)
    exact ⟨by linarith, Or.inl (by norm_num), Or.inl (by norm_num)⟩

theorem rightHorizontal_mem (m : ℕ) (j : Fin 3) (t : unitInterval) (p : CapPlane)
    (hp : p ∈ rightComponentRegion m j) : rightHorizontal m j t p ∈ rightComponentRegion m j := by
  have hw := width_ge_two m
  fin_cases j
  · change width m + 1 < p 0 ∧ p 0 < 2 * width m + 6 ∧ -1 < p 1 ∧ p 1 < 1 at hp
    change width m + 1 < blend t.val (p 0) (width m + 2) ∧
      blend t.val (p 0) (width m + 2) < 2 * width m + 6 ∧ -1 < p 1 ∧ p 1 < 1
    exact ⟨blend_gt t hp.1 (by linarith), blend_lt t hp.2.1 (by linarith), hp.2.2⟩
  · change width m + 1 < p 0 ∧ p 0 < 2 * width m + 7 ∧ -3 < p 1 ∧ p 1 < 4 ∧
      (2 * width m + 6 < p 0 ∨ p 1 < -1 ∨ 1 < p 1) at hp
    change width m + 1 < blend t.val (p 0) (2 * width m + 13 / 2) ∧
      blend t.val (p 0) (2 * width m + 13 / 2) < 2 * width m + 7 ∧ -3 < p 1 ∧ p 1 < 4 ∧
      (2 * width m + 6 < blend t.val (p 0) (2 * width m + 13 / 2) ∨ p 1 < -1 ∨ 1 < p 1)
    refine ⟨blend_gt t hp.1 (by linarith), blend_lt t hp.2.1 (by linarith), hp.2.2.1, hp.2.2.2.1, ?_⟩
    rcases hp.2.2.2.2 with hx | hy | hy
    · exact Or.inl (blend_gt t hx (by linarith))
    · exact Or.inr (Or.inl hy)
    · exact Or.inr (Or.inr hy)
  · change width m + 1 < p 0 ∧ (2 * width m + 7 < p 0 ∨ p 1 < -3 ∨ 4 < p 1) at hp
    change width m + 1 < blend t.val (p 0) (2 * width m + 8) ∧
      (2 * width m + 7 < blend t.val (p 0) (2 * width m + 8) ∨ p 1 < -3 ∨ 4 < p 1)
    refine ⟨blend_gt t hp.1 (by linarith), ?_⟩
    rcases hp.2 with hx | hy | hy
    · exact Or.inl (blend_gt t hx (by linarith))
    · exact Or.inr (Or.inl hy)
    · exact Or.inr (Or.inr hy)

theorem rightVertical_mem (m : ℕ) (j : Fin 3) (t : unitInterval) (p : CapPlane)
    (hp : p ∈ rightComponentRegion m j) : rightVertical m j t p ∈ rightComponentRegion m j := by
  have hw := width_ge_two m
  fin_cases j
  · change width m + 1 < p 0 ∧ p 0 < 2 * width m + 6 ∧ -1 < p 1 ∧ p 1 < 1 at hp
    change width m + 1 < width m + 2 ∧ width m + 2 < 2 * width m + 6 ∧
      -1 < blend t.val (p 1) 0 ∧ blend t.val (p 1) 0 < 1
    exact ⟨by linarith, by linarith, blend_gt t hp.2.2.1 (by norm_num), blend_lt t hp.2.2.2 (by norm_num)⟩
  · change width m + 1 < p 0 ∧ p 0 < 2 * width m + 7 ∧ -3 < p 1 ∧ p 1 < 4 ∧
      (2 * width m + 6 < p 0 ∨ p 1 < -1 ∨ 1 < p 1) at hp
    change width m + 1 < 2 * width m + 13 / 2 ∧ 2 * width m + 13 / 2 < 2 * width m + 7 ∧
      -3 < blend t.val (p 1) 0 ∧ blend t.val (p 1) 0 < 4 ∧
      (2 * width m + 6 < 2 * width m + 13 / 2 ∨ blend t.val (p 1) 0 < -1 ∨ 1 < blend t.val (p 1) 0)
    exact ⟨by linarith, by linarith, blend_gt t hp.2.2.1 (by norm_num),
      blend_lt t hp.2.2.2.1 (by norm_num), Or.inl (by linarith)⟩
  · change width m + 1 < 2 * width m + 8 ∧
      (2 * width m + 7 < 2 * width m + 8 ∨ blend t.val (p 1) 0 < -3 ∨ 4 < blend t.val (p 1) 0)
    exact ⟨by linarith, Or.inl (by linarith)⟩



private theorem leftHorizontal_continuous (j : Fin 3) :
    Continuous (fun tp : unitInterval × CapPlane => leftHorizontal j tp.1 tp.2) := by
  have ht : Continuous (fun tp : unitInterval × CapPlane => tp.1.val) := continuous_subtype_val.comp continuous_fst
  have hx : Continuous (fun tp : unitInterval × CapPlane => tp.2 0) := (continuous_apply 0).comp continuous_snd
  have hy : Continuous (fun tp : unitInterval × CapPlane => tp.2 1) := (continuous_apply 1).comp continuous_snd
  apply continuous_pi
  intro k
  fin_cases k
  · exact ((continuous_const.sub ht).mul hx).add (ht.mul continuous_const)
  · exact hy

private theorem leftVertical_continuous (j : Fin 3) :
    Continuous (fun tp : unitInterval × CapPlane => leftVertical j tp.1 tp.2) := by
  have ht : Continuous (fun tp : unitInterval × CapPlane => tp.1.val) := continuous_subtype_val.comp continuous_fst
  have hy : Continuous (fun tp : unitInterval × CapPlane => tp.2 1) := (continuous_apply 1).comp continuous_snd
  apply continuous_pi
  intro k
  fin_cases k
  · exact continuous_const
  · exact ((continuous_const.sub ht).mul hy).add (ht.mul continuous_const)

private theorem rightHorizontal_continuous (m : ℕ) (j : Fin 3) :
    Continuous (fun tp : unitInterval × CapPlane => rightHorizontal m j tp.1 tp.2) := by
  have ht : Continuous (fun tp : unitInterval × CapPlane => tp.1.val) := continuous_subtype_val.comp continuous_fst
  have hx : Continuous (fun tp : unitInterval × CapPlane => tp.2 0) := (continuous_apply 0).comp continuous_snd
  have hy : Continuous (fun tp : unitInterval × CapPlane => tp.2 1) := (continuous_apply 1).comp continuous_snd
  apply continuous_pi
  intro k
  fin_cases k
  · exact ((continuous_const.sub ht).mul hx).add (ht.mul continuous_const)
  · exact hy

private theorem rightVertical_continuous (m : ℕ) (j : Fin 3) :
    Continuous (fun tp : unitInterval × CapPlane => rightVertical m j tp.1 tp.2) := by
  have ht : Continuous (fun tp : unitInterval × CapPlane => tp.1.val) := continuous_subtype_val.comp continuous_fst
  have hy : Continuous (fun tp : unitInterval × CapPlane => tp.2 1) := (continuous_apply 1).comp continuous_snd
  apply continuous_pi
  intro k
  fin_cases k
  · exact continuous_const
  · exact ((continuous_const.sub ht).mul hy).add (ht.mul continuous_const)
def leftProjectionMap (m : ℕ) (j : Fin 3) : C(LeftComponent m j, LeftComponent m j) where
  toFun p := ⟨leftHorizontal j 1 p.val, leftHorizontal_mem m j 1 p.val p.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (leftHorizontal_continuous j).comp (continuous_const.prodMk continuous_subtype_val)

def rightProjectionMap (m : ℕ) (j : Fin 3) : C(RightComponent m j, RightComponent m j) where
  toFun p := ⟨rightHorizontal m j 1 p.val, rightHorizontal_mem m j 1 p.val p.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (rightHorizontal_continuous m j).comp (continuous_const.prodMk continuous_subtype_val)

/-- Actual first-stage homotopy from the identity to the anchor-x sheet. -/
def leftHorizontalHomotopy (m : ℕ) (j : Fin 3) :
    (ContinuousMap.id (LeftComponent m j)).Homotopy (leftProjectionMap m j) where
  toFun tp := ⟨leftHorizontal j tp.1 tp.2.val, leftHorizontal_mem m j tp.1 tp.2.val tp.2.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (leftHorizontal_continuous j).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  map_zero_left p := by
    apply Subtype.ext
    ext k
    fin_cases k <;> simp [leftHorizontal, blend]
  map_one_left p := by rfl

def rightHorizontalHomotopy (m : ℕ) (j : Fin 3) :
    (ContinuousMap.id (RightComponent m j)).Homotopy (rightProjectionMap m j) where
  toFun tp := ⟨rightHorizontal m j tp.1 tp.2.val, rightHorizontal_mem m j tp.1 tp.2.val tp.2.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (rightHorizontal_continuous m j).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  map_zero_left p := by
    apply Subtype.ext
    ext k
    fin_cases k <;> simp [rightHorizontal, blend]
  map_one_left p := by rfl

/-- Actual second-stage homotopy from the anchor-x sheet to the fixed anchor. -/
def leftVerticalHomotopy (m : ℕ) (j : Fin 3) :
    (leftProjectionMap m j).Homotopy (ContinuousMap.const _ (leftAnchor m j)) where
  toFun tp := ⟨leftVertical j tp.1 tp.2.val, leftVertical_mem m j tp.1 tp.2.val tp.2.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (leftVertical_continuous j).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  map_zero_left p := by
    apply Subtype.ext
    ext k
    fin_cases k <;> simp [leftVertical, leftProjectionMap, leftHorizontal, blend]
  map_one_left p := by
    apply Subtype.ext
    ext k
    fin_cases k <;> simp [leftVertical, leftAnchor, blend]

def rightVerticalHomotopy (m : ℕ) (j : Fin 3) :
    (rightProjectionMap m j).Homotopy (ContinuousMap.const _ (rightAnchor m j)) where
  toFun tp := ⟨rightVertical m j tp.1 tp.2.val, rightVertical_mem m j tp.1 tp.2.val tp.2.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (rightVertical_continuous m j).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  map_zero_left p := by
    apply Subtype.ext
    ext k
    fin_cases k <;> simp [rightVertical, rightProjectionMap, rightHorizontal, blend]
  map_one_left p := by
    apply Subtype.ext
    ext k
    fin_cases k <;> simp [rightVertical, rightAnchor, blend]

/-- Actual two-stage contraction of every left component to its literal anchor. -/
def leftContraction (m : ℕ) (j : Fin 3) :
    (ContinuousMap.id (LeftComponent m j)).Homotopy (ContinuousMap.const _ (leftAnchor m j)) :=
  (leftHorizontalHomotopy m j).trans (leftVerticalHomotopy m j)

def rightContraction (m : ℕ) (j : Fin 3) :
    (ContinuousMap.id (RightComponent m j)).Homotopy (ContinuousMap.const _ (rightAnchor m j)) :=
  (rightHorizontalHomotopy m j).trans (rightVerticalHomotopy m j)

theorem leftHorizontal_anchor (j : Fin 3) (t : unitInterval) :
    leftHorizontal j t (leftAnchorPoint j) = leftAnchorPoint j := by
  ext k
  fin_cases k <;> simp [leftHorizontal, blend]
  all_goals ring

theorem leftVertical_anchor (j : Fin 3) (t : unitInterval) :
    leftVertical j t (leftAnchorPoint j) = leftAnchorPoint j := by
  ext k
  fin_cases k <;> simp [leftVertical, blend]
  all_goals ring

theorem rightHorizontal_anchor (m : ℕ) (j : Fin 3) (t : unitInterval) :
    rightHorizontal m j t (rightAnchorPoint m j) = rightAnchorPoint m j := by
  ext k
  fin_cases k <;> simp [rightHorizontal, blend]
  all_goals ring

theorem rightVertical_anchor (m : ℕ) (j : Fin 3) (t : unitInterval) :
    rightVertical m j t (rightAnchorPoint m j) = rightAnchorPoint m j := by
  ext k
  fin_cases k <;> simp [rightVertical, blend]
  all_goals ring

/-- The actual anchor is fixed at all times of the left contraction. -/
theorem leftContraction_anchor (m : ℕ) (j : Fin 3) (t : unitInterval) :
    leftContraction m j (t, leftAnchor m j) = leftAnchor m j := by
  rw [leftContraction, ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · apply Subtype.ext
    change leftHorizontal j _ (leftAnchorPoint j) = leftAnchorPoint j
    exact leftHorizontal_anchor j _
  · apply Subtype.ext
    change leftVertical j _ (leftAnchorPoint j) = leftAnchorPoint j
    exact leftVertical_anchor j _

theorem rightContraction_anchor (m : ℕ) (j : Fin 3) (t : unitInterval) :
    rightContraction m j (t, rightAnchor m j) = rightAnchor m j := by
  rw [rightContraction, ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · apply Subtype.ext
    change rightHorizontal m j _ (rightAnchorPoint m j) = rightAnchorPoint m j
    exact rightHorizontal_anchor m j _
  · apply Subtype.ext
    change rightVertical m j _ (rightAnchorPoint m j) = rightAnchorPoint m j
    exact rightVertical_anchor m j _

instance leftComponent_contractible (m : ℕ) (j : Fin 3) : ContractibleSpace (LeftComponent m j) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨leftAnchor m j, ⟨leftContraction m j⟩⟩

instance rightComponent_contractible (m : ℕ) (j : Fin 3) : ContractibleSpace (RightComponent m j) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨rightAnchor m j, ⟨rightContraction m j⟩⟩

private theorem open_x_lt (a : ℝ) : IsOpen {p : CapPlane | p 0 < a} :=
  isOpen_lt (continuous_apply 0) continuous_const
private theorem open_x_gt (a : ℝ) : IsOpen {p : CapPlane | a < p 0} :=
  isOpen_lt continuous_const (continuous_apply 0)
private theorem open_y_lt (a : ℝ) : IsOpen {p : CapPlane | p 1 < a} :=
  isOpen_lt (continuous_apply 1) continuous_const
private theorem open_y_gt (a : ℝ) : IsOpen {p : CapPlane | a < p 1} :=
  isOpen_lt continuous_const (continuous_apply 1)

/-- Each actual left component region is open in the literal cap plane. -/
theorem leftComponentRegion_isOpen (m : ℕ) (j : Fin 3) : IsOpen (leftComponentRegion m j) := by
  fin_cases j
  · exact (open_x_lt _).inter ((open_x_gt _).inter ((open_y_gt _).inter (open_y_lt _)))
  · exact (open_x_lt _).inter ((open_x_gt _).inter ((open_y_gt _).inter (open_y_lt _)))
  · exact (open_x_lt _).inter (((open_x_lt _).union ((open_y_lt _).union (open_y_gt _))).inter
      ((open_x_lt _).union ((open_y_lt _).union (open_y_gt _))))

theorem rightComponentRegion_isOpen (m : ℕ) (j : Fin 3) : IsOpen (rightComponentRegion m j) := by
  fin_cases j
  · exact (open_x_gt _).inter ((open_x_lt _).inter ((open_y_gt _).inter (open_y_lt _)))
  · exact (open_x_gt _).inter ((open_x_lt _).inter ((open_y_gt _).inter ((open_y_lt _).inter
      ((open_x_gt _).union ((open_y_lt _).union (open_y_gt _))))))
  · exact (open_x_gt _).inter ((open_x_gt _).union ((open_y_lt _).union (open_y_gt _)))

private theorem pairwise_three {s : Fin 3 → Set CapPlane}
    (h01 : Disjoint (s 0) (s 1)) (h02 : Disjoint (s 0) (s 2)) (h12 : Disjoint (s 1) (s 2)) :
    Pairwise (fun i j => Disjoint (s i) (s j)) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;>
    first | exact h01 | exact h02 | exact h12 | exact h01.symm | exact h02.symm | exact h12.symm

theorem leftComponentRegion_pairwise_disjoint (m : ℕ) :
    Pairwise (fun i j : Fin 3 => Disjoint (leftComponentRegion m i) (leftComponentRegion m j)) := by
  apply pairwise_three
  · apply Set.disjoint_left.mpr
    intro p hp hq
    have h := hp.2.2.2
    have h' := hq.2.2.1
    linarith
  · apply Set.disjoint_left.mpr
    intro p hp hq
    rcases hq.2.1 with h | h | h <;> linarith [hp.2.1, hp.2.2.1, hp.2.2.2]
  · apply Set.disjoint_left.mpr
    intro p hp hq
    rcases hq.2.2 with h | h | h <;> linarith [hp.2.1, hp.2.2.1, hp.2.2.2]

theorem rightComponentRegion_pairwise_disjoint (m : ℕ) :
    Pairwise (fun i j : Fin 3 => Disjoint (rightComponentRegion m i) (rightComponentRegion m j)) := by
  apply pairwise_three
  · apply Set.disjoint_left.mpr
    intro p hp hq
    rcases hq.2.2.2.2 with h | h | h <;> linarith [hp.2.1, hp.2.2.1, hp.2.2.2]
  · apply Set.disjoint_left.mpr
    intro p hp hq
    rcases hq.2 with h | h | h <;> linarith [hp.2.1, hp.2.2.1, hp.2.2.2]
  · apply Set.disjoint_left.mpr
    intro p hp hq
    rcases hq.2 with h | h | h <;> linarith [hp.2.1, hp.2.2.1, hp.2.2.2.1]



/-- Actual cap-plane complement carriers. -/
abbrev LeftCapPlane (m : ℕ) := ↥(leftCapComplementSet m)
abbrev RightCapPlane (m : ℕ) := ↥(rightCapComplementSet m)

def leftComponentIn (m : ℕ) (j : Fin 3) : Set (LeftCapPlane m) :=
  {p | p.val ∈ leftComponentRegion m j}
def rightComponentIn (m : ℕ) (j : Fin 3) : Set (RightCapPlane m) :=
  {p | p.val ∈ rightComponentRegion m j}

/-- Explicit actual subtype homeomorphism, justified by the proved cap partition. -/
def leftComponentHomeomorph (m : ℕ) (j : Fin 3) : LeftComponent m j ≃ₜ ↥(leftComponentIn m j) where
  toFun p := ⟨⟨p.val, (leftCapComplement_partition m p.val).mpr ⟨j, p.property⟩⟩, p.property⟩
  invFun p := ⟨p.val.val, p.property⟩
  left_inv p := rfl
  right_inv p := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val

def rightComponentHomeomorph (m : ℕ) (j : Fin 3) : RightComponent m j ≃ₜ ↥(rightComponentIn m j) where
  toFun p := ⟨⟨p.val, (rightCapComplement_partition m p.val).mpr ⟨j, p.property⟩⟩, p.property⟩
  invFun p := ⟨p.val.val, p.property⟩
  left_inv p := rfl
  right_inv p := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val

instance leftComponentIn_contractible (m : ℕ) (j : Fin 3) : ContractibleSpace ↥(leftComponentIn m j) :=
  (leftComponentHomeomorph m j).symm.contractibleSpace
instance rightComponentIn_contractible (m : ℕ) (j : Fin 3) : ContractibleSpace ↥(rightComponentIn m j) :=
  (rightComponentHomeomorph m j).symm.contractibleSpace

theorem leftComponentIn_isOpen (m : ℕ) (j : Fin 3) : IsOpen (leftComponentIn m j) :=
  (leftComponentRegion_isOpen m j).preimage continuous_subtype_val

theorem rightComponentIn_isOpen (m : ℕ) (j : Fin 3) : IsOpen (rightComponentIn m j) :=
  (rightComponentRegion_isOpen m j).preimage continuous_subtype_val

/-- Each actual component is also closed in the actual cap complement. -/
theorem leftComponentIn_isClopen (m : ℕ) (j : Fin 3) : IsClopen (leftComponentIn m j) := by
  have hc : (leftComponentIn m j)ᶜ = ⋃ k : Fin 3, ⋃ (_ : k ≠ j), leftComponentIn m k := by
    ext p
    constructor
    · intro hp
      obtain ⟨k, hk⟩ := (leftCapComplement_partition m p.val).mp p.property
      have hkj : k ≠ j := by
        intro he
        subst k
        exact hp hk
      exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hkj, hk⟩⟩
    · intro hp hj
      obtain ⟨k, hk⟩ := mem_iUnion.mp hp
      obtain ⟨hkj, hk⟩ := mem_iUnion.mp hk
      exact Set.disjoint_left.mp (leftComponentRegion_pairwise_disjoint m hkj) hk hj
  have ho : IsOpen ((leftComponentIn m j)ᶜ) := by
    rw [hc]
    exact isOpen_iUnion (fun k => isOpen_iUnion (fun _ => leftComponentIn_isOpen m k))
  exact ⟨by simpa only [compl_compl] using ho.isClosed_compl, leftComponentIn_isOpen m j⟩

theorem rightComponentIn_isClopen (m : ℕ) (j : Fin 3) : IsClopen (rightComponentIn m j) := by
  have hc : (rightComponentIn m j)ᶜ = ⋃ k : Fin 3, ⋃ (_ : k ≠ j), rightComponentIn m k := by
    ext p
    constructor
    · intro hp
      obtain ⟨k, hk⟩ := (rightCapComplement_partition m p.val).mp p.property
      have hkj : k ≠ j := by
        intro he
        subst k
        exact hp hk
      exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hkj, hk⟩⟩
    · intro hp hj
      obtain ⟨k, hk⟩ := mem_iUnion.mp hp
      obtain ⟨hkj, hk⟩ := mem_iUnion.mp hk
      exact Set.disjoint_left.mp (rightComponentRegion_pairwise_disjoint m hkj) hk hj
  have ho : IsOpen ((rightComponentIn m j)ᶜ) := by
    rw [hc]
    exact isOpen_iUnion (fun k => isOpen_iUnion (fun _ => rightComponentIn_isOpen m k))
  exact ⟨by simpa only [compl_compl] using ho.isClosed_compl, rightComponentIn_isOpen m j⟩

def leftCapAnchor (m : ℕ) (j : Fin 3) : LeftCapPlane m :=
  ⟨leftAnchorPoint j, (leftCapComplement_partition m _).mpr ⟨j, leftAnchorPoint_mem m j⟩⟩
def rightCapAnchor (m : ℕ) (j : Fin 3) : RightCapPlane m :=
  ⟨rightAnchorPoint m j, (rightCapComplement_partition m _).mpr ⟨j, rightAnchorPoint_mem m j⟩⟩

theorem leftCapAnchor_mem (m : ℕ) (j : Fin 3) : leftCapAnchor m j ∈ leftComponentIn m j :=
  leftAnchorPoint_mem m j

theorem rightCapAnchor_mem (m : ℕ) (j : Fin 3) : rightCapAnchor m j ∈ rightComponentIn m j :=
  rightAnchorPoint_mem m j

/-- Literal region j is the actual connected component of its actual anchor. -/
theorem leftCap_connectedComponent (m : ℕ) (j : Fin 3) :
    connectedComponent (leftCapAnchor m j) = leftComponentIn m j := by
  apply Set.Subset.antisymm
  · exact (leftComponentIn_isClopen m j).connectedComponent_subset (leftCapAnchor_mem m j)
  · have hc : IsPreconnected (leftComponentIn m j) :=
      isPreconnected_iff_preconnectedSpace.mpr inferInstance
    exact hc.subset_connectedComponent (leftCapAnchor_mem m j)

theorem rightCap_connectedComponent (m : ℕ) (j : Fin 3) :
    connectedComponent (rightCapAnchor m j) = rightComponentIn m j := by
  apply Set.Subset.antisymm
  · exact (rightComponentIn_isClopen m j).connectedComponent_subset (rightCapAnchor_mem m j)
  · have hc : IsPreconnected (rightComponentIn m j) :=
      isPreconnected_iff_preconnectedSpace.mpr inferInstance
    exact hc.subset_connectedComponent (rightCapAnchor_mem m j)
/-- Every actual left cap-plane point lies in exactly one of the three regions. -/
theorem leftCap_unique_component (m : ℕ) (p : LeftCapPlane m) :
    ∃! j : Fin 3, p ∈ leftComponentIn m j := by
  obtain ⟨j, hj⟩ := (leftCapComplement_partition m p.val).mp p.property
  refine ⟨j, hj, ?_⟩
  intro k hk
  by_contra hn
  exact Set.disjoint_left.mp (leftComponentRegion_pairwise_disjoint m hn) hk hj

theorem rightCap_unique_component (m : ℕ) (p : RightCapPlane m) :
    ∃! j : Fin 3, p ∈ rightComponentIn m j := by
  obtain ⟨j, hj⟩ := (rightCapComplement_partition m p.val).mp p.property
  refine ⟨j, hj, ?_⟩
  intro k hk
  by_contra hn
  exact Set.disjoint_left.mp (rightComponentRegion_pairwise_disjoint m hn) hk hj

end KnotHolonomy.Family.DoubleTwistSharpCapComponents


