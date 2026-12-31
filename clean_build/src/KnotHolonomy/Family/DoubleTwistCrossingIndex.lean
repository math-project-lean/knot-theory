import KnotHolonomy.Family.TwistCrossings
import KnotHolonomy.Family.DoubleTwistEmbedding
import KnotHolonomy.Unknotting.DiagramEquivalence.PlanarLift

/-!
# Explicit crossings of the actual embedded closed double-twist curve

Two physical boxes, each with the actual `2*m` cosine roots, specify literal
Circle preimages in the proved closed spatial embedding. This module proves
coordinate equality, source-point distinctness, uniqueness of the listed
crossings, finite cardinality, and the actual alternating height order.
Exhaustion of global projected collisions and the regular-diagram construction
are separate obligations; no diagram-family or unknotting assertion is made.
-/

noncomputable section
open Set Function
open scoped Manifold ContDiff
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Family.DoubleTwistCrossingIndex
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistEmbedding TwistCrossings
open KnotHolonomy.Unknotting.DiagramEquivalence

/-- A physical box (0 = k, 1 = l) and one of its actual half-cell roots. -/
abbrev CrossingIndex (m : ℕ) := Fin 2 × Fin (2 * m)

/-- The proved cosine root in half-cell k. -/
def rootParameter (m : ℕ) (k : Fin (2 * m)) : ℝ := (k.val : ℝ) + 1 / 2

/-- Physical box and strand label select one of the four actual traversals. -/
def physicalBoxTraversal (p i : Fin 2) : Fin 4 :=
  ⟨2 * i.val + p.val, by have hp := p.isLt; have hi := i.isLt; omega⟩

/-- Inverse of the actual affine phase clock on each of the four traversals. -/
def traversalClock (m : ℕ) (b : Fin 4) (s : ℝ) : ℝ :=
  (![s + 1, 3 * width m + 9 - s, 4 * width m + 13 - s,
      5 * width m + 25 + s] : Fin 4 → ℝ) b

/-- The common physical translation of both branches in one box. -/
def physicalTranslation (m : ℕ) (p : Fin 2) : Space :=
  (![![1, 0, 0], ![width m + 5, -2, 0]] : Fin 2 → Space) p

/-- Literal source clock of a listed crossing branch in the single closed cycle. -/
def sourceClock (m : ℕ) (q : CrossingIndex m) (i : Fin 2) : ℝ :=
  traversalClock m (physicalBoxTraversal q.1 i) (rootParameter m q.2)

@[simp] theorem sourceClock_k_upper (m : ℕ) (k : Fin (2 * m)) :
    sourceClock m (0, k) 0 = rootParameter m k + 1 := rfl

@[simp] theorem sourceClock_k_lower (m : ℕ) (k : Fin (2 * m)) :
    sourceClock m (0, k) 1 = 4 * width m + 13 - rootParameter m k := rfl

@[simp] theorem sourceClock_l_upper (m : ℕ) (k : Fin (2 * m)) :
    sourceClock m (1, k) 0 = 3 * width m + 9 - rootParameter m k := rfl

@[simp] theorem sourceClock_l_lower (m : ℕ) (k : Fin (2 * m)) :
    sourceClock m (1, k) 1 = 5 * width m + 25 + rootParameter m k := rfl

/-- Actual Circle source point, using the actual scaled-exponential clock. -/
def sourcePoint (m : ℕ) (q : CrossingIndex m) (i : Fin 2) : Circle :=
  Circle.exp (2 * Real.pi / period m * sourceClock m q i)

/-- Actual xy projection of the proved closed spatial embedding. -/
def planarCurve (m : ℕ) (z : Circle) : Plane := PlanarLift.projection (circleCurve m z)

/-- Actual spatial height of the same closed embedding. -/
def actualHeight (m : ℕ) (z : Circle) : ℝ := circleCurve m z 2

/-- The actual planar location of a listed crossing. -/
def crossingLocation (m : ℕ) (q : CrossingIndex m) : Plane :=
  ![physicalTranslation m q.1 0 + rootParameter m q.2, physicalTranslation m q.1 1]

@[simp] theorem physicalBoxTraversal_label (p i : Fin 2) :
    boxLabel (physicalBoxTraversal p i) = i := by
  fin_cases p <;> fin_cases i <;> rfl

@[simp] theorem physicalBoxTraversal_translation (m : ℕ) (p i : Fin 2) :
    boxTranslation m (physicalBoxTraversal p i) = physicalTranslation m p := by
  fin_cases p <;> fin_cases i <;> rfl

@[simp] theorem traversalClock_parameter (m : ℕ) (b : Fin 4) (s : ℝ) :
    boxParameter m b (traversalClock m b s) = s := by
  fin_cases b <;>
    simp [traversalClock, boxParameter, boxOrientation, boxStart, boxPhaseStart] <;> ring

/-- The inverse clock stays in the actual full box interval, collars included. -/
theorem traversalClock_mem_box (m : ℕ) (b : Fin 4) (s : ℝ)
    (hs : s ∈ Icc (-1) (width m - 1)) :
    traversalClock m b s ∈ Icc (boxStart m b) (boxStart m b + width m) := by
  fin_cases b <;> norm_num [traversalClock, boxStart] at hs ⊢ <;>
    constructor <;> linarith [hs.1, hs.2]

theorem rootParameter_bounds (m : ℕ) (k : Fin (2 * m)) :
    0 < rootParameter m k ∧ rootParameter m k < 2 * (m : ℝ) := by
  have hk : (k.val : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast k.isLt
  have hk0 := Nat.cast_nonneg (α := ℝ) k.val
  dsimp [rootParameter]
  constructor <;> linarith

@[simp] theorem rootParameter_cos (m : ℕ) (k : Fin (2 * m)) :
    Real.cos (fullPhase m (rootParameter m k)) = 0 :=
  (cos_fullPhase_zero_iff m _).mpr ⟨k, rfl⟩

theorem rootParameter_eq_crossingParameter (m : ℕ) (k : Fin (2 * m)) :
    rootParameter m k = crossingParameter m (pairOfHalfIndex m k) := by
  rw [crossingParameter_halfIndex, halfIndex_pairOfHalfIndex]
  rfl

/-- The actual sine alternates -1,+1 with the parity of the half-cell. -/
theorem rootParameter_sin (m : ℕ) (k : Fin (2 * m)) :
    Real.sin (fullPhase m (rootParameter m k)) = 2 * ((k.val % 2 : ℕ) : ℝ) - 1 := by
  rw [rootParameter_eq_crossingParameter, sin_fullPhase_crossing]
  rfl

/-- Every listed source lies strictly inside its actual traversal interval. -/
theorem sourceClock_mem_box_interior (m : ℕ) (q : CrossingIndex m) (i : Fin 2) :
    sourceClock m q i ∈ Ioo (boxStart m (physicalBoxTraversal q.1 i))
      (boxStart m (physicalBoxTraversal q.1 i) + width m) := by
  have hs := rootParameter_bounds m q.2
  rcases q with ⟨p, k⟩
  fin_cases p <;> fin_cases i <;>
    norm_num [sourceClock, physicalBoxTraversal, traversalClock, boxStart, width] at hs ⊢ <;>
    constructor <;> linarith [hs.1, hs.2]

theorem sourceClock_mem_box (m : ℕ) (q : CrossingIndex m) (i : Fin 2) :
    sourceClock m q i ∈ Icc (boxStart m (physicalBoxTraversal q.1 i))
      (boxStart m (physicalBoxTraversal q.1 i) + width m) :=
  ⟨(sourceClock_mem_box_interior m q i).1.le, (sourceClock_mem_box_interior m q i).2.le⟩

theorem sourceClock_mem_Ico (m : ℕ) (q : CrossingIndex m) (i : Fin 2) :
    sourceClock m q i ∈ Ico 0 (period m) :=
  box_source_mem_Ico m _ _ (sourceClock_mem_box m q i)

/-- Literal evaluation of each actual closed-curve branch at each listed point. -/
theorem circleCurve_sourcePoint (m : ℕ) (q : CrossingIndex m) (i : Fin 2) :
    circleCurve m (sourcePoint m q i) =
      physicalTranslation m q.1 + strand (fullPhase m) i (rootParameter m q.2) := by
  rw [sourcePoint, circleCurve_scaled_exp m _ (sourceClock_mem_Ico m q i),
    rawCurve_box_source m _ _ (sourceClock_mem_box m q i)]
  simp only [physicalBoxTraversal_translation, physicalBoxTraversal_label,
    sourceClock, traversalClock_parameter]

/-- Both actual branches project to their explicit physical crossing location. -/
@[simp] theorem planarCurve_sourcePoint (m : ℕ) (q : CrossingIndex m) (i : Fin 2) :
    planarCurve m (sourcePoint m q i) = crossingLocation m q := by
  rw [planarCurve, circleCurve_sourcePoint]
  ext a
  fin_cases a
  · change physicalTranslation m q.1 0 + rootParameter m q.2 =
      physicalTranslation m q.1 0 + rootParameter m q.2
    rfl
  · change physicalTranslation m q.1 1 + strandSign i *
      Real.cos (fullPhase m (rootParameter m q.2)) = physicalTranslation m q.1 1
    rw [rootParameter_cos]
    ring

/-- The listed source points have genuinely equal xy coordinates in the embedding. -/
theorem sourcePoint_xy_equal (m : ℕ) (q : CrossingIndex m) :
    planarCurve m (sourcePoint m q 0) = planarCurve m (sourcePoint m q 1) := by simp

/-- The actual spatial heights, including their alternating sign. -/
@[simp] theorem actualHeight_sourcePoint (m : ℕ) (q : CrossingIndex m) (i : Fin 2) :
    actualHeight m (sourcePoint m q i) = strandSign i *
      (2 * ((q.2.val % 2 : ℕ) : ℝ) - 1) := by
  rw [actualHeight, circleCurve_sourcePoint]
  change physicalTranslation m q.1 2 + strandSign i *
    Real.sin (fullPhase m (rootParameter m q.2)) = _
  have ht : physicalTranslation m q.1 2 = 0 := by
    rcases q with ⟨p, k⟩
    fin_cases p <;> rfl
  rw [ht, rootParameter_sin]
  ring

private theorem parityFactor_ne_zero (m : ℕ) (k : Fin (2 * m)) :
    2 * ((k.val % 2 : ℕ) : ℝ) - 1 ≠ 0 := by
  have hk : k.val % 2 = 0 ∨ k.val % 2 = 1 := by omega
  rcases hk with hk | hk <;> rw [hk] <;> norm_num

/-- The actual upper-labelled branch is over precisely in odd half-cells. -/
theorem actualHeight_order_iff (m : ℕ) (q : CrossingIndex m) :
    actualHeight m (sourcePoint m q 1) < actualHeight m (sourcePoint m q 0) ↔
      q.2.val % 2 = 1 := by
  rw [actualHeight_sourcePoint, actualHeight_sourcePoint, strandSign_zero, strandSign_one]
  have hk : q.2.val % 2 = 0 ∨ q.2.val % 2 = 1 := by omega
  rcases hk with hk | hk <;> rw [hk] <;> norm_num

/-- These are two distinct actual Circle source points, proved from their heights. -/
theorem sourcePoint_distinct (m : ℕ) (q : CrossingIndex m) :
    sourcePoint m q 0 ≠ sourcePoint m q 1 := by
  intro he
  have hh := congrArg (actualHeight m) he
  rw [actualHeight_sourcePoint, actualHeight_sourcePoint, strandSign_zero, strandSign_one] at hh
  exact parityFactor_ne_zero m q.2 (by linarith)

/-- Different physical boxes or half-cell names have different xy locations. -/
theorem crossingLocation_injective (m : ℕ) : Injective (crossingLocation m) := by
  rintro ⟨p, k⟩ ⟨r, l⟩ he
  have hy := congrFun he 1
  have hp : p = r := by
    fin_cases p <;> fin_cases r <;> first | rfl | norm_num [crossingLocation, physicalTranslation] at hy
  subst r
  have hx := congrFun he 0
  change physicalTranslation m p 0 + rootParameter m k =
    physicalTranslation m p 0 + rootParameter m l at hx
  have hkl : (k.val : ℝ) = (l.val : ℝ) := by dsimp [rootParameter] at hx; linarith
  exact Prod.ext rfl (Fin.ext (by exact_mod_cast hkl))

/-- All 8m literal branch preimages are distinct, including between boxes. -/
theorem sourcePoint_injective (m : ℕ) :
    Injective (fun q : CrossingIndex m × Fin 2 => sourcePoint m q.1 q.2) := by
  rintro ⟨q, i⟩ ⟨r, j⟩ he
  have hloc := congrArg (planarCurve m) he
  simp only [planarCurve_sourcePoint] at hloc
  have hqr := crossingLocation_injective m hloc
  subst r
  have hh := congrArg (actualHeight m) he
  simp only [actualHeight_sourcePoint] at hh
  have hij := strandSign_injective (mul_right_cancel₀ (parityFactor_ne_zero m q.2) hh)
  exact Prod.ext rfl hij

/-- A canonical ordering by actual strand labels, independent of over/under. -/
def crossingPair (m : ℕ) (q : CrossingIndex m) : Circle × Circle :=
  (sourcePoint m q 0, sourcePoint m q 1)

/-- Each explicit pair is an actual ordered double of the closed xy curve. -/
def crossingDouble (m : ℕ) (q : CrossingIndex m) : OrderedDouble (planarCurve m) :=
  ⟨crossingPair m q, sourcePoint_distinct m q, sourcePoint_xy_equal m q⟩

theorem crossingPair_injective (m : ℕ) : Injective (crossingPair m) := by
  intro q r he
  have hf := congrArg Prod.fst he
  have hh := @sourcePoint_injective m (q, 0) (r, 0) hf
  exact congrArg Prod.fst hh

/-- No listed pair can duplicate the reverse ordering of another listed pair. -/
theorem crossingPair_ne_swap (m : ℕ) (q r : CrossingIndex m) :
    crossingPair m q ≠ (crossingPair m r).swap := by
  intro he
  have hf := congrArg Prod.fst he
  change sourcePoint m q 0 = sourcePoint m r 1 at hf
  have hh := @sourcePoint_injective m (q, 0) (r, 1) hf
  have hi := congrArg Prod.snd hh
  norm_num at hi

/-- Ignoring pair ordering cannot identify different entries in the actual list. -/
theorem crossingPair_same_unordered_iff (m : ℕ) (q r : CrossingIndex m) :
    (crossingPair m q = crossingPair m r ∨ crossingPair m q = (crossingPair m r).swap) ↔
      q = r := by
  constructor
  · rintro (he | he)
    · exact crossingPair_injective m he
    · exact False.elim (crossingPair_ne_swap m q r he)
  · intro he
    exact Or.inl (congrArg (crossingPair m) he)

theorem crossingDouble_injective (m : ℕ) : Injective (crossingDouble m) := by
  intro q r he
  exact crossingPair_injective m (congrArg Subtype.val he)

/-- The literal finite crossing-pair list of the actual embedded curve. -/
def crossingPairs (m : ℕ) : Finset (Circle × Circle) := by
  classical
  exact Finset.univ.image (crossingPair m)

@[simp] theorem mem_crossingPairs (m : ℕ) (p : Circle × Circle) :
    p ∈ crossingPairs m ↔ ∃ q : CrossingIndex m, crossingPair m q = p := by
  classical
  simp [crossingPairs]

/-- Every entry in the finite list is a genuine non-diagonal projected collision. -/
theorem crossingPairs_subset_orderedDouble (m : ℕ) :
    (↑(crossingPairs m) : Set (Circle × Circle)) ⊆ orderedDouble (planarCurve m) := by
  intro p hp
  obtain ⟨q, rfl⟩ := (mem_crossingPairs m p).mp hp
  exact ⟨sourcePoint_distinct m q, sourcePoint_xy_equal m q⟩

theorem crossingIndex_card (m : ℕ) : Fintype.card (CrossingIndex m) = 4 * m := by
  simp only [CrossingIndex, Fintype.card_prod, Fintype.card_fin]
  omega

/-- The list has exactly 4m distinct crossings, including the empty m=0 case. -/
theorem crossingPairs_card (m : ℕ) : (crossingPairs m).card = 4 * m := by
  classical
  rw [crossingPairs, Finset.card_image_of_injective _ (crossingPair_injective m)]
  simpa only [Finset.card_univ] using crossingIndex_card m

theorem crossingLocation_range_finite (m : ℕ) : (range (crossingLocation m)).Finite :=
  finite_range _

theorem crossingLocation_range_ncard (m : ℕ) : (range (crossingLocation m)).ncard = 4 * m := by
  rw [← image_univ, ncard_image_of_injective _ (crossingLocation_injective m)]
  simpa only [ncard_univ, Nat.card_eq_fintype_card] using crossingIndex_card m

theorem sourcePoint_range_finite (m : ℕ) :
    (range (fun q : CrossingIndex m × Fin 2 => sourcePoint m q.1 q.2)).Finite := finite_range _

theorem sourcePoint_range_ncard (m : ℕ) :
    (range (fun q : CrossingIndex m × Fin 2 => sourcePoint m q.1 q.2)).ncard = 8 * m := by
  rw [← image_univ, ncard_image_of_injective _ (sourcePoint_injective m)]
  simp only [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  omega

end KnotHolonomy.Family.DoubleTwistCrossingIndex


