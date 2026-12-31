import KnotHolonomy.Family.DoubleTwistUntwistedFactorGeometry
import KnotHolonomy.Family.TwistCrossings
import Mathlib.Topology.Order.OrderClosed

/-!
Actual bounded corner-clock straightening of the literal rounded cap geometry.
The fibre inverse is an explicit real function. No cap-group classification,
boundary word, or disconnected-intersection universal property is assumed.
-/
noncomputable section
open Set Function Topology
open scoped BigOperators
set_option maxHeartbeats 1800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Family.DoubleTwistCapCornerStraightening
open SmoothTwistBox SmoothRoundedCorner DoubleTwistLayout

/-- The actual discrepancy between the sharp and rounded corner radii. -/
def roundingGap (t : ℝ) : ℝ := |t| - roundingScalar radius t

theorem roundingScalar_nonneg (t : ℝ) : 0 ≤ roundingScalar radius t := by
  have hm := (TwistCrossings.smoothTransition_midpoint_iff (1 / 2)).mpr rfl
  unfold roundingScalar radius
  by_cases ht : 0 ≤ t
  · have ha : (1 / 2 : ℝ) ≤ (t + 1 / 4) / (2 * (1 / 4)) := by norm_num; linarith
    have h := Real.smoothTransition.monotone ha
    rw [hm] at h
    exact mul_nonneg ht (by linarith)
  · have ha : (t + 1 / 4) / (2 * (1 / 4)) ≤ (1 / 2 : ℝ) := by norm_num; linarith
    have h := Real.smoothTransition.monotone ha
    rw [hm] at h
    exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge ht) (by linarith)

theorem roundingGap_eq_zero (t : ℝ) (ht : radius ≤ |t|) : roundingGap t = 0 := by
  unfold roundingGap
  rcases le_total 0 t with hp | hn
  · rw [abs_of_nonneg hp] at ht ⊢
    rw [roundingScalar_right (by norm_num [radius]) ht]
    ring
  · rw [abs_of_nonpos hn] at ht ⊢
    rw [roundingScalar_left (by norm_num [radius]) (by linarith)]
    ring

theorem roundingGap_bounds (t : ℝ) : roundingGap t ∈ Icc 0 (1 / 4) := by
  have hB := roundingScalar_nonneg t
  have hle := le_trans (le_abs_self (roundingScalar radius t))
    (roundingScalar_abs_le radius t)
  by_cases ht : radius ≤ |t|
  · rw [roundingGap_eq_zero t ht]
    norm_num
  · constructor <;> unfold roundingGap
    · linarith
    · have h : |t| ≤ (1 / 4 : ℝ) := by simpa [radius] using le_of_not_ge ht
      linarith

theorem roundingGap_continuous : Continuous roundingGap := by
  exact continuous_abs.sub (roundingScalar_smooth radius).continuous

/-- The bounded shear on a fibre; it is the identity outside [-3/4,3/4]. -/
def fibreForward (δ r : ℝ) : ℝ :=
  if r ≤ -3 / 4 then r else
  if r ≤ -1 / 4 then (1 + 2 * δ) * r + (3 / 2) * δ else
  if r ≤ 1 / 4 then r + δ else
  if r ≤ 3 / 4 then (1 - 2 * δ) * r + (3 / 2) * δ else r

/-- Literal inverse, including both varying inner thresholds. -/
def fibreInverse (δ y : ℝ) : ℝ :=
  if y ≤ -3 / 4 then y else
  if y ≤ -1 / 4 + δ then (y - (3 / 2) * δ) / (1 + 2 * δ) else
  if y ≤ 1 / 4 + δ then y - δ else
  if y ≤ 3 / 4 then (y - (3 / 2) * δ) / (1 - 2 * δ) else y

private theorem fibre_denoms {δ : ℝ} (hδ : δ ∈ Icc 0 (1 / 4)) :
    0 < 1 + 2 * δ ∧ 0 < 1 - 2 * δ := by constructor <;> nlinarith [hδ.1, hδ.2]

theorem fibreInverse_forward {δ : ℝ} (hδ : δ ∈ Icc 0 (1 / 4)) (r : ℝ) :
    fibreInverse δ (fibreForward δ r) = r := by
  obtain ⟨hp, hn⟩ := fibre_denoms hδ
  unfold fibreForward fibreInverse
  split_ifs <;> try (exfalso; nlinarith [hδ.1, hδ.2])
  all_goals try field_simp [hp.ne', hn.ne']
  all_goals ring

theorem fibreForward_inverse {δ : ℝ} (hδ : δ ∈ Icc 0 (1 / 4)) (y : ℝ) :
    fibreForward δ (fibreInverse δ y) = y := by
  obtain ⟨hp, hn⟩ := fibre_denoms hδ
  unfold fibreForward fibreInverse
  split_ifs <;>
    simp only [div_le_iff₀ hp, div_le_iff₀ hn, not_le] at *
  all_goals try (exfalso; nlinarith [hδ.1, hδ.2])
  all_goals try field_simp [hp.ne', hn.ne']
  all_goals ring

abbrev FibreDomain := Icc (0 : ℝ) (1 / 4) × ℝ

private theorem fibreForward_joint_continuous :
    Continuous (fun p : FibreDomain => fibreForward p.1.val p.2) := by
  unfold fibreForward
  repeat' apply Continuous.if_le
  all_goals try fun_prop
  all_goals intro p hp
  all_goals simp only [hp]
  all_goals try split_ifs
  all_goals first | (exfalso; nlinarith [p.1.property.1, p.1.property.2]) | ring

private theorem fibreInverse_joint_continuous :
    Continuous (fun p : FibreDomain => fibreInverse p.1.val p.2) := by
  have hplus : ∀ p : FibreDomain, 1 + 2 * p.1.val ≠ 0 :=
    fun p => (fibre_denoms p.1.property).1.ne'
  have hminus : ∀ p : FibreDomain, 1 - 2 * p.1.val ≠ 0 :=
    fun p => (fibre_denoms p.1.property).2.ne'
  unfold fibreInverse
  repeat' apply Continuous.if_le
  all_goals try fun_prop (disch := first | exact hplus _ | exact hminus _)
  all_goals intro p hp
  all_goals simp only [hp]
  all_goals try split_ifs
  all_goals try (exfalso; nlinarith [p.1.property.1, p.1.property.2])
  all_goals have hpn : 1 + p.1.val * 2 ≠ 0 := by nlinarith [p.1.property.1, p.1.property.2]
  all_goals have hmn : 1 - p.1.val * 2 ≠ 0 := by nlinarith [p.1.property.1, p.1.property.2]
  all_goals field_simp [hplus p, hminus p, hpn, hmn]
  all_goals ring

/-- Actual fibre homeomorphism over a bounded discrepancy parameter. -/
def fibreHomeomorph (δ : Icc (0 : ℝ) (1 / 4)) : ℝ ≃ₜ ℝ where
  toFun := fibreForward δ.val
  invFun := fibreInverse δ.val
  left_inv := fibreInverse_forward δ.property
  right_inv := fibreForward_inverse δ.property
  continuous_toFun := fibreForward_joint_continuous.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := fibreInverse_joint_continuous.comp (continuous_const.prodMk continuous_id)

theorem fibreForward_zero (r : ℝ) : fibreForward 0 r = r := by
  unfold fibreForward
  split_ifs <;> ring

theorem fibreForward_central (δ r : ℝ) (hr : |r| ≤ (1 / 4 : ℝ)) :
    fibreForward δ r = r + δ := by
  obtain ⟨hl, hu⟩ := abs_le.mp hr
  unfold fibreForward
  split_ifs <;> try nlinarith
  have he : r = -1 / 4 := by linarith
  rw [he]
  ring

theorem fibreForward_outside (δ r : ℝ) (hr : (3 / 4 : ℝ) ≤ |r|) :
    fibreForward δ r = r := by
  rcases le_total 0 r with hp | hn
  · rw [abs_of_nonneg hp] at hr
    unfold fibreForward
    split_ifs <;> try nlinarith
    have he : r = 3 / 4 := by linarith
    rw [he]
    ring
  · rw [abs_of_nonpos hn] at hr
    unfold fibreForward
    split_ifs <;> nlinarith

/-- The literal rounded fibre radius is sent to |t| on every source clock. -/
theorem fibreForward_rounding (t : ℝ) :
    fibreForward (roundingGap t) (roundingScalar radius t) = |t| := by
  by_cases ht : radius ≤ |t|
  · rw [roundingGap_eq_zero t ht, fibreForward_zero]
    have hz := roundingGap_eq_zero t ht
    unfold roundingGap at hz
    linarith
  · have hB : |roundingScalar radius t| ≤ (1 / 4 : ℝ) :=
      (roundingScalar_abs_le radius t).trans (by simpa [radius] using le_of_not_ge ht)
    rw [fibreForward_central _ _ hB, roundingGap]
    ring




/-- Actual signed-axis incoming coefficient of a point relative to a corner. -/
def incomingCoordinate (m : ℕ) (i : Fin 8) (p : Space) : ℝ :=
  runVelocity i.castSucc 0 * (p 0 - cornerPoint m i 0) +
  runVelocity i.castSucc 1 * (p 1 - cornerPoint m i 1)

/-- Actual signed-axis outgoing coefficient. -/
def outgoingCoordinate (m : ℕ) (i : Fin 8) (p : Space) : ℝ :=
  runVelocity i.succ 0 * (p 0 - cornerPoint m i 0) +
  runVelocity i.succ 1 * (p 1 - cornerPoint m i 1)

def encodeCorner (m : ℕ) (i : Fin 8) (p : Space) : Space :=
  ![incomingCoordinate m i p + outgoingCoordinate m i p,
    outgoingCoordinate m i p - incomingCoordinate m i p, p 2]

def decodeCorner (m : ℕ) (i : Fin 8) (q : Space) : Space :=
  cornerPoint m i + ((q 0 - q 1) / 2) • runVelocity i.castSucc +
    ((q 0 + q 1) / 2) • runVelocity i.succ + ![0, 0, q 2]

theorem decode_encodeCorner (m : ℕ) (i : Fin 8) (p : Space) :
    decodeCorner m i (encodeCorner m i p) = p := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [decodeCorner, encodeCorner, incomingCoordinate, outgoingCoordinate,
      cornerPoint, runVelocity] <;> ring

theorem encode_decodeCorner (m : ℕ) (i : Fin 8) (q : Space) :
    encodeCorner m i (decodeCorner m i q) = q := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [decodeCorner, encodeCorner, incomingCoordinate, outgoingCoordinate,
      cornerPoint, runVelocity] <;> ring

/-- A literal affine homeomorphism, not a chosen extension of cornerClock. -/
def signedCornerCoordinates (m : ℕ) (i : Fin 8) : Space ≃ₜ Space where
  toFun := encodeCorner m i
  invFun := decodeCorner m i
  left_inv := decode_encodeCorner m i
  right_inv := encode_decodeCorner m i
  continuous_toFun := by
    apply continuous_pi
    intro j
    fin_cases j <;> simp [encodeCorner, incomingCoordinate, outgoingCoordinate] <;> fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro j
    fin_cases j <;> simp [decodeCorner] <;> fun_prop

/-- The actual joint bounded shear leaves the corner clock and height invariant. -/
def clockForward (q : Space) : Space := ![q 0, fibreForward (roundingGap (q 0)) (q 1), q 2]
def clockInverse (q : Space) : Space := ![q 0, fibreInverse (roundingGap (q 0)) (q 1), q 2]

private def gapParameter (q : Space) : Icc (0 : ℝ) (1 / 4) :=
  ⟨roundingGap (q 0), roundingGap_bounds _⟩

private theorem gapParameter_continuous : Continuous gapParameter := by
  apply Continuous.subtype_mk
  exact roundingGap_continuous.comp (continuous_apply 0)

def boundedClockHomeomorph : Space ≃ₜ Space where
  toFun := clockForward
  invFun := clockInverse
  left_inv := by
    intro q
    ext j
    fin_cases j <;> simp [clockForward, clockInverse, fibreInverse_forward (roundingGap_bounds _)]
  right_inv := by
    intro q
    ext j
    fin_cases j <;> simp [clockForward, clockInverse, fibreForward_inverse (roundingGap_bounds _)]
  continuous_toFun := by
    apply continuous_pi
    intro j
    fin_cases j
    · simpa [clockForward] using continuous_apply (0 : Fin 3)
    · exact fibreForward_joint_continuous.comp (gapParameter_continuous.prodMk (continuous_apply 1))
    · simpa [clockForward] using continuous_apply (2 : Fin 3)
  continuous_invFun := by
    apply continuous_pi
    intro j
    fin_cases j
    · simpa [clockInverse] using continuous_apply (0 : Fin 3)
    · exact fibreInverse_joint_continuous.comp (gapParameter_continuous.prodMk (continuous_apply 1))
    · simpa [clockInverse] using continuous_apply (2 : Fin 3)

/-- Actual ambient local homeomorphism straightening one signed corner. -/
def localCornerStraightening (m : ℕ) (i : Fin 8) : Space ≃ₜ Space :=
  ((signedCornerCoordinates m i).trans boundedClockHomeomorph).trans
    (signedCornerCoordinates m i).symm

/-- The literal sharp corner at the same real source clock. -/
def sharpCorner (m : ℕ) (i : Fin 8) (s : ℝ) : Space :=
  decodeCorner m i ![s, |s|, 0]

theorem encode_roundedCorner (m : ℕ) (i : Fin 8) (s : ℝ) :
    encodeCorner m i (corner radius (cornerPoint m i)
      (runVelocity i.castSucc) (runVelocity i.succ) s) = ![s, roundingScalar radius s, 0] := by
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [corner, encodeCorner, incomingCoordinate, outgoingCoordinate, cornerPoint, runVelocity] <;> ring

theorem localCornerStraightening_rounded (m : ℕ) (i : Fin 8) (s : ℝ) :
    localCornerStraightening m i (corner radius (cornerPoint m i)
      (runVelocity i.castSucc) (runVelocity i.succ) s) = sharpCorner m i s := by
  change decodeCorner m i (clockForward (encodeCorner m i _)) = _
  rw [encode_roundedCorner]
  simp only [clockForward, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    fibreForward_rounding]
  rfl

theorem localCornerStraightening_height (m : ℕ) (i : Fin 8) (p : Space) :
    localCornerStraightening m i p 2 = p 2 := by
  change decodeCorner m i (clockForward (encodeCorner m i p)) 2 = p 2
  fin_cases i <;> simp [decodeCorner, clockForward, encodeCorner, cornerPoint, runVelocity]

theorem localCornerStraightening_eq_self_of_clock (m : ℕ) (i : Fin 8) (p : Space)
    (hp : radius ≤ |encodeCorner m i p 0|) : localCornerStraightening m i p = p := by
  change decodeCorner m i (clockForward (encodeCorner m i p)) = p
  have he : clockForward (encodeCorner m i p) = encodeCorner m i p := by
    ext j
    fin_cases j <;> simp [clockForward, roundingGap_eq_zero _ hp, fibreForward_zero]
  rw [he, decode_encodeCorner]

theorem localCornerStraightening_eq_self_of_radius (m : ℕ) (i : Fin 8) (p : Space)
    (hp : (3 / 4 : ℝ) ≤ |encodeCorner m i p 1|) : localCornerStraightening m i p = p := by
  change decodeCorner m i (clockForward (encodeCorner m i p)) = p
  have he : clockForward (encodeCorner m i p) = encodeCorner m i p := by
    ext j
    fin_cases j <;> simp [clockForward, fibreForward_outside _ _ hp]
  rw [he, decode_encodeCorner]



/-- Literal planar support cylinder of half side length 1/2. -/
def cornerHalfSquare (m : ℕ) (i : Fin 8) : Set Space :=
  {p | |p 0 - cornerPoint m i 0| < 1 / 2 ∧ |p 1 - cornerPoint m i 1| < 1 / 2}

theorem localCornerStraightening_support (m : ℕ) (i : Fin 8) (p : Space)
    (hp : localCornerStraightening m i p ≠ p) : p ∈ cornerHalfSquare m i := by
  have ht : |encodeCorner m i p 0| < radius := by
    by_contra ht
    exact hp (localCornerStraightening_eq_self_of_clock m i p (le_of_not_gt ht))
  have hr : |encodeCorner m i p 1| < (3 / 4 : ℝ) := by
    by_contra hr
    exact hp (localCornerStraightening_eq_self_of_radius m i p (le_of_not_gt hr))
  obtain ⟨htl, htu⟩ := abs_lt.mp ht
  obtain ⟨hrl, hru⟩ := abs_lt.mp hr
  unfold cornerHalfSquare
  fin_cases i <;>
    simp [encodeCorner, incomingCoordinate, outgoingCoordinate, cornerPoint, runVelocity, radius] at * <;>
    constructor <;> apply abs_lt.mpr <;> constructor <;> linarith

theorem localCornerStraightening_eq_self_outside (m : ℕ) (i : Fin 8) (p : Space)
    (hp : p ∉ cornerHalfSquare m i) : localCornerStraightening m i p = p := by
  by_contra hn
  exact hp (localCornerStraightening_support m i p hn)

/-- The entire cut plane is fixed, including every actual whisker and loop. -/
theorem localCornerStraightening_cut (m : ℕ) (i : Fin 8) (p : Space)
    (hp : p 0 = DoubleTwistComplementCover.cutAxis m) : localCornerStraightening m i p = p := by
  apply localCornerStraightening_eq_self_outside
  intro h
  have h0 := (abs_lt.mp h.1).1
  have h1 := (abs_lt.mp h.1).2
  have hw := width_ge_two m
  rw [hp] at h0 h1
  fin_cases i <;> simp [cornerPoint, DoubleTwistComplementCover.cutAxis] at h0 h1 <;> linarith

/-- Distinct literal corner support squares are disjoint. -/
theorem cornerHalfSquare_disjoint (m : ℕ) (i j : Fin 8) (hij : i ≠ j) :
    Disjoint (cornerHalfSquare m i) (cornerHalfSquare m j) := by
  apply Set.disjoint_left.mpr
  intro p hi hj
  obtain ⟨hil, hiu⟩ := abs_lt.mp hi.1
  obtain ⟨hil', hiu'⟩ := abs_lt.mp hi.2
  obtain ⟨hjl, hju⟩ := abs_lt.mp hj.1
  obtain ⟨hjl', hju'⟩ := abs_lt.mp hj.2
  have hw := width_ge_two m
  fin_cases i <;> fin_cases j <;> simp [cornerPoint] at * <;> linarith

/-- A reserved quarter-unit cube lies inside the corresponding half-square. -/
theorem cornerCube_subset_halfSquare (m : ℕ) (i : Fin 8) :
    DoubleTwistRegions.cornerCube m i ⊆ cornerHalfSquare m i := by
  intro p hp
  change (∀ k, cornerPoint m i k - radius ≤ p k) ∧
    (∀ k, p k ≤ cornerPoint m i k + radius) at hp
  have hl := hp.1 (0 : Fin 3)
  have hu := hp.2 (0 : Fin 3)
  have hl' := hp.1 (1 : Fin 3)
  have hu' := hp.2 (1 : Fin 3)
  norm_num [radius] at hl hu hl' hu'
  constructor <;> apply abs_lt.mpr <;> constructor <;> linarith

theorem localCornerStraightening_other_cube (m : ℕ) (i j : Fin 8) (hij : i ≠ j)
    (p : Space) (hp : p ∈ DoubleTwistRegions.cornerCube m j) :
    localCornerStraightening m i p = p := by
  apply localCornerStraightening_eq_self_outside
  intro hi
  exact Set.disjoint_left.mp (cornerHalfSquare_disjoint m i j hij) hi
    (cornerCube_subset_halfSquare m j hp)



open DoubleTwistIntervals DoubleTwistPieceData DoubleTwistPieceEvaluations

theorem sharpCorner_mem_cornerCube (m : ℕ) (i : Fin 8) (s : ℝ) (hs : |s| ≤ radius) :
    sharpCorner m i s ∈ DoubleTwistRegions.cornerCube m i := by
  rw [DoubleTwistRegions.mem_cornerCube_iff]
  have hsl := neg_abs_le s
  have hsu := le_abs_self s
  have hs0 := abs_nonneg s
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [sharpCorner, decodeCorner, cornerPoint, runVelocity]
  all_goals try constructor
  all_goals linarith [radius_pos]

theorem localCornerStraightening_other_rounded (m : ℕ) (i j : Fin 8) (hij : i ≠ j)
    (t : ℝ) (ht : t ∈ cornerInterval m j) :
    localCornerStraightening m i (cornerCurve m j t) = cornerCurve m j t :=
  localCornerStraightening_other_cube m i j hij _ (cornerCurve_mem_cornerCube m j t ht)

theorem localCornerStraightening_other_sharp (m : ℕ) (i j : Fin 8) (hij : i ≠ j)
    (s : ℝ) (hs : |s| ≤ radius) :
    localCornerStraightening m i (sharpCorner m j s) = sharpCorner m j s :=
  localCornerStraightening_other_cube m i j hij _ (sharpCorner_mem_cornerCube m j s hs)

/-- Every actual affine closed run is fixed by each local straightening. -/
theorem localCornerStraightening_run (m : ℕ) (i : Fin 8) (r : Fin 9) (t : ℝ)
    (ht : t ∈ runInterval m r) :
    localCornerStraightening m i (runAffine m r t) = runAffine m r t := by
  by_cases hc : radius ≤ |encodeCorner m i (runAffine m r t) 0|
  · exact localCornerStraightening_eq_self_of_clock m i _ hc
  apply localCornerStraightening_eq_self_of_radius
  by_contra hr
  have hc' := abs_lt.mp (lt_of_not_ge hc)
  have hr' := abs_lt.mp (lt_of_not_ge hr)
  have hw := width_ge_two m
  have hl := ht.1
  have hu := ht.2
  fin_cases i <;> fin_cases r <;>
    norm_num [encodeCorner, incomingCoordinate, outgoingCoordinate, cornerPoint, runVelocity,
      runAffine, runStart, runEnd, cornerStart, cornerEnd, cornerTime, radius, period] at * <;> linarith

/-- The eight actual local homeomorphisms in source-corner order. -/
def allCornerStraightening (m : ℕ) : Space ≃ₜ Space :=
  (((((((localCornerStraightening m 0).trans (localCornerStraightening m 1)).trans
    (localCornerStraightening m 2)).trans (localCornerStraightening m 3)).trans
    (localCornerStraightening m 4)).trans (localCornerStraightening m 5)).trans
    (localCornerStraightening m 6)).trans (localCornerStraightening m 7)

theorem allCornerStraightening_run (m : ℕ) (r : Fin 9) (t : ℝ)
    (ht : t ∈ runInterval m r) : allCornerStraightening m (runAffine m r t) = runAffine m r t := by
  have h (i : Fin 8) := localCornerStraightening_run m i r t ht
  simp only [allCornerStraightening, Homeomorph.trans_apply, h]

theorem allCornerStraightening_corner (m : ℕ) (j : Fin 8) (t : ℝ)
    (ht : t ∈ cornerInterval m j) :
    allCornerStraightening m (cornerCurve m j t) = sharpCorner m j (t - cornerTime m j) := by
  have hs : |t - cornerTime m j| ≤ radius := abs_le.mpr ⟨by
    have h := ht.1
    change cornerTime m j - radius ≤ t at h
    linarith, by
    have h := ht.2
    change t ≤ cornerTime m j + radius at h
    linarith⟩
  have hR (i : Fin 8) (hij : i ≠ j) := localCornerStraightening_other_rounded m i j hij t ht
  have hS (i : Fin 8) (hij : i ≠ j) := localCornerStraightening_other_sharp m i j hij _ hs
  have hOwn : localCornerStraightening m j (cornerCurve m j t) = sharpCorner m j (t - cornerTime m j) :=
    localCornerStraightening_rounded m j _
  fin_cases j
  · change allCornerStraightening m (cornerCurve m 0 t) = sharpCorner m 0 (t - cornerTime m 0)
    simp only [allCornerStraightening, Homeomorph.trans_apply]
    rw [show localCornerStraightening m 0 (cornerCurve m 0 t) = sharpCorner m 0 (t - cornerTime m 0) from hOwn]
    rw [show localCornerStraightening m 1 (sharpCorner m 0 (t - cornerTime m 0)) = sharpCorner m 0 (t - cornerTime m 0) from hS 1 (by decide)]
    rw [show localCornerStraightening m 2 (sharpCorner m 0 (t - cornerTime m 0)) = sharpCorner m 0 (t - cornerTime m 0) from hS 2 (by decide)]
    rw [show localCornerStraightening m 3 (sharpCorner m 0 (t - cornerTime m 0)) = sharpCorner m 0 (t - cornerTime m 0) from hS 3 (by decide)]
    rw [show localCornerStraightening m 4 (sharpCorner m 0 (t - cornerTime m 0)) = sharpCorner m 0 (t - cornerTime m 0) from hS 4 (by decide)]
    rw [show localCornerStraightening m 5 (sharpCorner m 0 (t - cornerTime m 0)) = sharpCorner m 0 (t - cornerTime m 0) from hS 5 (by decide)]
    rw [show localCornerStraightening m 6 (sharpCorner m 0 (t - cornerTime m 0)) = sharpCorner m 0 (t - cornerTime m 0) from hS 6 (by decide)]
    rw [show localCornerStraightening m 7 (sharpCorner m 0 (t - cornerTime m 0)) = sharpCorner m 0 (t - cornerTime m 0) from hS 7 (by decide)]
  · change allCornerStraightening m (cornerCurve m 1 t) = sharpCorner m 1 (t - cornerTime m 1)
    simp only [allCornerStraightening, Homeomorph.trans_apply]
    rw [show localCornerStraightening m 0 (cornerCurve m 1 t) = cornerCurve m 1 t from hR 0 (by decide)]
    rw [show localCornerStraightening m 1 (cornerCurve m 1 t) = sharpCorner m 1 (t - cornerTime m 1) from hOwn]
    rw [show localCornerStraightening m 2 (sharpCorner m 1 (t - cornerTime m 1)) = sharpCorner m 1 (t - cornerTime m 1) from hS 2 (by decide)]
    rw [show localCornerStraightening m 3 (sharpCorner m 1 (t - cornerTime m 1)) = sharpCorner m 1 (t - cornerTime m 1) from hS 3 (by decide)]
    rw [show localCornerStraightening m 4 (sharpCorner m 1 (t - cornerTime m 1)) = sharpCorner m 1 (t - cornerTime m 1) from hS 4 (by decide)]
    rw [show localCornerStraightening m 5 (sharpCorner m 1 (t - cornerTime m 1)) = sharpCorner m 1 (t - cornerTime m 1) from hS 5 (by decide)]
    rw [show localCornerStraightening m 6 (sharpCorner m 1 (t - cornerTime m 1)) = sharpCorner m 1 (t - cornerTime m 1) from hS 6 (by decide)]
    rw [show localCornerStraightening m 7 (sharpCorner m 1 (t - cornerTime m 1)) = sharpCorner m 1 (t - cornerTime m 1) from hS 7 (by decide)]
  · change allCornerStraightening m (cornerCurve m 2 t) = sharpCorner m 2 (t - cornerTime m 2)
    simp only [allCornerStraightening, Homeomorph.trans_apply]
    rw [show localCornerStraightening m 0 (cornerCurve m 2 t) = cornerCurve m 2 t from hR 0 (by decide)]
    rw [show localCornerStraightening m 1 (cornerCurve m 2 t) = cornerCurve m 2 t from hR 1 (by decide)]
    rw [show localCornerStraightening m 2 (cornerCurve m 2 t) = sharpCorner m 2 (t - cornerTime m 2) from hOwn]
    rw [show localCornerStraightening m 3 (sharpCorner m 2 (t - cornerTime m 2)) = sharpCorner m 2 (t - cornerTime m 2) from hS 3 (by decide)]
    rw [show localCornerStraightening m 4 (sharpCorner m 2 (t - cornerTime m 2)) = sharpCorner m 2 (t - cornerTime m 2) from hS 4 (by decide)]
    rw [show localCornerStraightening m 5 (sharpCorner m 2 (t - cornerTime m 2)) = sharpCorner m 2 (t - cornerTime m 2) from hS 5 (by decide)]
    rw [show localCornerStraightening m 6 (sharpCorner m 2 (t - cornerTime m 2)) = sharpCorner m 2 (t - cornerTime m 2) from hS 6 (by decide)]
    rw [show localCornerStraightening m 7 (sharpCorner m 2 (t - cornerTime m 2)) = sharpCorner m 2 (t - cornerTime m 2) from hS 7 (by decide)]
  · change allCornerStraightening m (cornerCurve m 3 t) = sharpCorner m 3 (t - cornerTime m 3)
    simp only [allCornerStraightening, Homeomorph.trans_apply]
    rw [show localCornerStraightening m 0 (cornerCurve m 3 t) = cornerCurve m 3 t from hR 0 (by decide)]
    rw [show localCornerStraightening m 1 (cornerCurve m 3 t) = cornerCurve m 3 t from hR 1 (by decide)]
    rw [show localCornerStraightening m 2 (cornerCurve m 3 t) = cornerCurve m 3 t from hR 2 (by decide)]
    rw [show localCornerStraightening m 3 (cornerCurve m 3 t) = sharpCorner m 3 (t - cornerTime m 3) from hOwn]
    rw [show localCornerStraightening m 4 (sharpCorner m 3 (t - cornerTime m 3)) = sharpCorner m 3 (t - cornerTime m 3) from hS 4 (by decide)]
    rw [show localCornerStraightening m 5 (sharpCorner m 3 (t - cornerTime m 3)) = sharpCorner m 3 (t - cornerTime m 3) from hS 5 (by decide)]
    rw [show localCornerStraightening m 6 (sharpCorner m 3 (t - cornerTime m 3)) = sharpCorner m 3 (t - cornerTime m 3) from hS 6 (by decide)]
    rw [show localCornerStraightening m 7 (sharpCorner m 3 (t - cornerTime m 3)) = sharpCorner m 3 (t - cornerTime m 3) from hS 7 (by decide)]
  · change allCornerStraightening m (cornerCurve m 4 t) = sharpCorner m 4 (t - cornerTime m 4)
    simp only [allCornerStraightening, Homeomorph.trans_apply]
    rw [show localCornerStraightening m 0 (cornerCurve m 4 t) = cornerCurve m 4 t from hR 0 (by decide)]
    rw [show localCornerStraightening m 1 (cornerCurve m 4 t) = cornerCurve m 4 t from hR 1 (by decide)]
    rw [show localCornerStraightening m 2 (cornerCurve m 4 t) = cornerCurve m 4 t from hR 2 (by decide)]
    rw [show localCornerStraightening m 3 (cornerCurve m 4 t) = cornerCurve m 4 t from hR 3 (by decide)]
    rw [show localCornerStraightening m 4 (cornerCurve m 4 t) = sharpCorner m 4 (t - cornerTime m 4) from hOwn]
    rw [show localCornerStraightening m 5 (sharpCorner m 4 (t - cornerTime m 4)) = sharpCorner m 4 (t - cornerTime m 4) from hS 5 (by decide)]
    rw [show localCornerStraightening m 6 (sharpCorner m 4 (t - cornerTime m 4)) = sharpCorner m 4 (t - cornerTime m 4) from hS 6 (by decide)]
    rw [show localCornerStraightening m 7 (sharpCorner m 4 (t - cornerTime m 4)) = sharpCorner m 4 (t - cornerTime m 4) from hS 7 (by decide)]
  · change allCornerStraightening m (cornerCurve m 5 t) = sharpCorner m 5 (t - cornerTime m 5)
    simp only [allCornerStraightening, Homeomorph.trans_apply]
    rw [show localCornerStraightening m 0 (cornerCurve m 5 t) = cornerCurve m 5 t from hR 0 (by decide)]
    rw [show localCornerStraightening m 1 (cornerCurve m 5 t) = cornerCurve m 5 t from hR 1 (by decide)]
    rw [show localCornerStraightening m 2 (cornerCurve m 5 t) = cornerCurve m 5 t from hR 2 (by decide)]
    rw [show localCornerStraightening m 3 (cornerCurve m 5 t) = cornerCurve m 5 t from hR 3 (by decide)]
    rw [show localCornerStraightening m 4 (cornerCurve m 5 t) = cornerCurve m 5 t from hR 4 (by decide)]
    rw [show localCornerStraightening m 5 (cornerCurve m 5 t) = sharpCorner m 5 (t - cornerTime m 5) from hOwn]
    rw [show localCornerStraightening m 6 (sharpCorner m 5 (t - cornerTime m 5)) = sharpCorner m 5 (t - cornerTime m 5) from hS 6 (by decide)]
    rw [show localCornerStraightening m 7 (sharpCorner m 5 (t - cornerTime m 5)) = sharpCorner m 5 (t - cornerTime m 5) from hS 7 (by decide)]
  · change allCornerStraightening m (cornerCurve m 6 t) = sharpCorner m 6 (t - cornerTime m 6)
    simp only [allCornerStraightening, Homeomorph.trans_apply]
    rw [show localCornerStraightening m 0 (cornerCurve m 6 t) = cornerCurve m 6 t from hR 0 (by decide)]
    rw [show localCornerStraightening m 1 (cornerCurve m 6 t) = cornerCurve m 6 t from hR 1 (by decide)]
    rw [show localCornerStraightening m 2 (cornerCurve m 6 t) = cornerCurve m 6 t from hR 2 (by decide)]
    rw [show localCornerStraightening m 3 (cornerCurve m 6 t) = cornerCurve m 6 t from hR 3 (by decide)]
    rw [show localCornerStraightening m 4 (cornerCurve m 6 t) = cornerCurve m 6 t from hR 4 (by decide)]
    rw [show localCornerStraightening m 5 (cornerCurve m 6 t) = cornerCurve m 6 t from hR 5 (by decide)]
    rw [show localCornerStraightening m 6 (cornerCurve m 6 t) = sharpCorner m 6 (t - cornerTime m 6) from hOwn]
    rw [show localCornerStraightening m 7 (sharpCorner m 6 (t - cornerTime m 6)) = sharpCorner m 6 (t - cornerTime m 6) from hS 7 (by decide)]
  · change allCornerStraightening m (cornerCurve m 7 t) = sharpCorner m 7 (t - cornerTime m 7)
    simp only [allCornerStraightening, Homeomorph.trans_apply]
    rw [show localCornerStraightening m 0 (cornerCurve m 7 t) = cornerCurve m 7 t from hR 0 (by decide)]
    rw [show localCornerStraightening m 1 (cornerCurve m 7 t) = cornerCurve m 7 t from hR 1 (by decide)]
    rw [show localCornerStraightening m 2 (cornerCurve m 7 t) = cornerCurve m 7 t from hR 2 (by decide)]
    rw [show localCornerStraightening m 3 (cornerCurve m 7 t) = cornerCurve m 7 t from hR 3 (by decide)]
    rw [show localCornerStraightening m 4 (cornerCurve m 7 t) = cornerCurve m 7 t from hR 4 (by decide)]
    rw [show localCornerStraightening m 5 (cornerCurve m 7 t) = cornerCurve m 7 t from hR 5 (by decide)]
    rw [show localCornerStraightening m 6 (cornerCurve m 7 t) = cornerCurve m 7 t from hR 6 (by decide)]
    rw [show localCornerStraightening m 7 (cornerCurve m 7 t) = sharpCorner m 7 (t - cornerTime m 7) from hOwn]

theorem allCornerStraightening_cut (m : ℕ) (p : Space)
    (hp : p 0 = DoubleTwistComplementCover.cutAxis m) : allCornerStraightening m p = p := by
  have h (i : Fin 8) := localCornerStraightening_cut m i p hp
  simp only [allCornerStraightening, Homeomorph.trans_apply, h]

theorem allCornerStraightening_height (m : ℕ) (p : Space) : allCornerStraightening m p 2 = p 2 := by
  simp only [allCornerStraightening, Homeomorph.trans_apply, localCornerStraightening_height]

/-- Literal unrounded polygon, using actual clocks, vertices and signed velocities. -/
def sharpBaseline (m : ℕ) (t : ℝ) : Space :=
  startPoint + t • runVelocity 0 + ∑ i : Fin 8, max 0 (t - cornerTime m i) • velocityJump i

theorem sharpBaseline_continuous (m : ℕ) : Continuous (sharpBaseline m) := by
  unfold sharpBaseline
  fun_prop

private theorem sharpWeight_on_run (m : ℕ) (r : Fin 9) (i : Fin 8) (t : ℝ)
    (ht : t ∈ runInterval m r) :
    max 0 (t - cornerTime m i) = if i.val < r.val then t - cornerTime m i else 0 := by
  split_ifs with hir
  · apply max_eq_right
    have hk : (cornerPiece i).succ ≤ (runPiece r).castSucc := by
      change 2 * i.val + 1 + 1 ≤ 2 * r.val
      omega
    have hclock : cornerEnd m i ≤ runStart m r := by
      simpa using (boundaryTime_strictMono m).monotone hk
    have hlo := ht.1
    dsimp [cornerEnd] at hclock
    linarith [radius_pos]
  · apply max_eq_left
    have hk : (runPiece r).succ ≤ (cornerPiece i).castSucc := by
      change 2 * r.val + 1 ≤ 2 * i.val + 1
      omega
    have hclock : runEnd m r ≤ cornerStart m i := by
      simpa using (boundaryTime_strictMono m).monotone hk
    have hhi := ht.2
    dsimp [cornerStart] at hclock
    linarith [radius_pos]

theorem sharpBaseline_eq_runAffine (m : ℕ) (r : Fin 9) (t : ℝ)
    (ht : t ∈ runInterval m r) : sharpBaseline m t = runAffine m r t := by
  rw [← baseline_eq_runAffine m r t ht]
  unfold sharpBaseline baseline
  simp_rw [sharpWeight_on_run m r _ t ht, outgoingWeight_on_run m r _ t ht]

private theorem sharpWeight_on_corner (m : ℕ) (i j : Fin 8) (t : ℝ)
    (ht : t ∈ cornerInterval m i) :
    max 0 (t - cornerTime m j) =
      if j < i then t - cornerTime m j else if j = i then max 0 (t - cornerTime m i) else 0 := by
  split_ifs with hji heq
  · apply max_eq_right
    have hgap := cornerTime_gap m j i hji
    have hlo := ht.1
    dsimp [cornerStart, radius] at hlo ⊢
    linarith
  · subst j
    rfl
  · apply max_eq_left
    have hij : i < j := by omega
    have hgap := cornerTime_gap m i j hij
    have hhi := ht.2
    dsimp [cornerEnd, radius] at hhi ⊢
    linarith

theorem sharpBaseline_eq_corner (m : ℕ) (i : Fin 8) (t : ℝ)
    (ht : t ∈ cornerInterval m i) : sharpBaseline m t = sharpCorner m i (t - cornerTime m i) := by
  unfold sharpBaseline
  have hsum : (∑ j : Fin 8, max 0 (t - cornerTime m j) • velocityJump j) =
      ∑ j : Fin 8, (if j < i then t - cornerTime m j else if j = i then max 0 (t - cornerTime m i) else 0) • velocityJump j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [sharpWeight_on_corner m i j t ht]
  rw [hsum]
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [Fin.sum_univ_succ, startPoint, runVelocity, velocityJump, cornerPoint, cornerTime,
      sharpCorner, decodeCorner]
  all_goals simp only [max_def]
  all_goals split_ifs
  all_goals first | (rw [abs_of_nonneg (by linarith)]; ring) |
    (rw [abs_of_nonpos (by linarith)]; ring)

/-- All seventeen actual closed source pieces are straightened pointwise. -/
theorem allCornerStraightening_baseline (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 (period m)) :
    allCornerStraightening m (baseline m t) = sharpBaseline m t := by
  rcases source_interval_cover_closed m t ht with ⟨r, hr⟩ | ⟨i, hi⟩
  · rw [baseline_eq_runAffine m r t hr, sharpBaseline_eq_runAffine m r t hr]
    exact allCornerStraightening_run m r t hr
  · rw [baseline_eq_corner m i t hi, sharpBaseline_eq_corner m i t hi]
    exact allCornerStraightening_corner m i t hi

/-- Actual compact polygon image on the same closed source interval. -/
def sharpImage (m : ℕ) : Set Space := sharpBaseline m '' Icc 0 (period m)

theorem sharpImage_isCompact (m : ℕ) : IsCompact (sharpImage m) :=
  isCompact_Icc.image (sharpBaseline_continuous m)

theorem sharpImage_isClosed (m : ℕ) : IsClosed (sharpImage m) := (sharpImage_isCompact m).isClosed

/-- Whole literal rounded-to-sharp image equality, with no classification input. -/
theorem allCornerStraightening_image (m : ℕ) :
    allCornerStraightening m '' DoubleTwistUntwistedFactorGeometry.baselineImage m = sharpImage m := by
  ext p
  constructor
  · rintro ⟨q, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, (allCornerStraightening_baseline m t ht).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨baseline m t, ⟨t, ht, rfl⟩, allCornerStraightening_baseline m t ht⟩



theorem localCornerStraightening_mem_halfSquare_iff (m : ℕ) (i : Fin 8) (p : Space) :
    localCornerStraightening m i p ∈ cornerHalfSquare m i ↔ p ∈ cornerHalfSquare m i := by
  constructor
  · intro h
    by_contra hp
    rw [localCornerStraightening_eq_self_outside m i p hp] at h
    exact hp h
  · intro hp
    by_contra h
    have hfix := localCornerStraightening_eq_self_outside m i (localCornerStraightening m i p) h
    have he : localCornerStraightening m i p = p :=
      (localCornerStraightening m i).injective hfix
    rw [he] at h
    exact h hp

/-- Each actual local support stays strictly on one side of both cover boundaries. -/
theorem localCornerStraightening_left_iff (m : ℕ) (i : Fin 8) (p : Space) :
    localCornerStraightening m i p 0 < DoubleTwistComplementCover.cutAxis m + 1 ↔
      p 0 < DoubleTwistComplementCover.cutAxis m + 1 := by
  by_cases hp : p ∈ cornerHalfSquare m i
  · have hq := (localCornerStraightening_mem_halfSquare_iff m i p).mpr hp
    obtain ⟨hpl, hpu⟩ := abs_lt.mp hp.1
    obtain ⟨hql, hqu⟩ := abs_lt.mp hq.1
    have hw := width_ge_two m
    fin_cases i <;> simp [cornerPoint, DoubleTwistComplementCover.cutAxis] at * <;>
      constructor <;> intro hx <;> linarith
  · rw [localCornerStraightening_eq_self_outside m i p hp]

theorem localCornerStraightening_right_iff (m : ℕ) (i : Fin 8) (p : Space) :
    DoubleTwistComplementCover.cutAxis m - 1 < localCornerStraightening m i p 0 ↔
      DoubleTwistComplementCover.cutAxis m - 1 < p 0 := by
  by_cases hp : p ∈ cornerHalfSquare m i
  · have hq := (localCornerStraightening_mem_halfSquare_iff m i p).mpr hp
    obtain ⟨hpl, hpu⟩ := abs_lt.mp hp.1
    obtain ⟨hql, hqu⟩ := abs_lt.mp hq.1
    have hw := width_ge_two m
    fin_cases i <;> simp [cornerPoint, DoubleTwistComplementCover.cutAxis] at * <;>
      constructor <;> intro hx <;> linarith
  · rw [localCornerStraightening_eq_self_outside m i p hp]

theorem allCornerStraightening_left_iff (m : ℕ) (p : Space) :
    allCornerStraightening m p 0 < DoubleTwistComplementCover.cutAxis m + 1 ↔
      p 0 < DoubleTwistComplementCover.cutAxis m + 1 := by
  simp only [allCornerStraightening, Homeomorph.trans_apply, localCornerStraightening_left_iff]

theorem allCornerStraightening_right_iff (m : ℕ) (p : Space) :
    DoubleTwistComplementCover.cutAxis m - 1 < allCornerStraightening m p 0 ↔
      DoubleTwistComplementCover.cutAxis m - 1 < p 0 := by
  simp only [allCornerStraightening, Homeomorph.trans_apply, localCornerStraightening_right_iff]

/-- Actual sharp-image membership transported by the actual eight-map homeomorphism. -/
theorem allCornerStraightening_mem_sharpImage_iff (m : ℕ) (p : Space) :
    allCornerStraightening m p ∈ sharpImage m ↔ p ∈ DoubleTwistUntwistedFactorGeometry.baselineImage m := by
  rw [← allCornerStraightening_image]
  exact (allCornerStraightening m).injective.mem_set_image

abbrev SharpComplement (m : ℕ) := ↥((sharpImage m)ᶜ)

def sharpComplementHomeomorph (m : ℕ) :
    DoubleTwistUntwistedFactorGeometry.PlanarComplement m ≃ₜ SharpComplement m :=
  (allCornerStraightening m).subtype (fun p =>
    not_congr (allCornerStraightening_mem_sharpImage_iff m p).symm)

def leftSharpRegion (m : ℕ) : Set (SharpComplement m) :=
  {p | p.val 0 < DoubleTwistComplementCover.cutAxis m + 1}
def rightSharpRegion (m : ℕ) : Set (SharpComplement m) :=
  {p | DoubleTwistComplementCover.cutAxis m - 1 < p.val 0}
abbrev LeftSharpFactor (m : ℕ) := ↥(leftSharpRegion m)
abbrev RightSharpFactor (m : ℕ) := ↥(rightSharpRegion m)

def leftCornerHomeomorph (m : ℕ) :
    DoubleTwistUntwistedFactorGeometry.LeftPlanarFactor m ≃ₜ LeftSharpFactor m :=
  (sharpComplementHomeomorph m).subtype (fun p => (allCornerStraightening_left_iff m p.val).symm)

def rightCornerHomeomorph (m : ℕ) :
    DoubleTwistUntwistedFactorGeometry.RightPlanarFactor m ≃ₜ RightSharpFactor m :=
  (sharpComplementHomeomorph m).subtype (fun p => (allCornerStraightening_right_iff m p.val).symm)

/-- The original actual spatial factor is homeomorphic to the literal sharp cap complement. -/
def leftSharpHomeomorph (m : ℕ) :
    DoubleTwistUntwistedFactorGeometry.LeftFactor m ≃ₜ LeftSharpFactor m :=
  (DoubleTwistUntwistedFactorGeometry.leftUntwistHomeomorph m).trans (leftCornerHomeomorph m)

def rightSharpHomeomorph (m : ℕ) :
    DoubleTwistUntwistedFactorGeometry.RightFactor m ≃ₜ RightSharpFactor m :=
  (DoubleTwistUntwistedFactorGeometry.rightUntwistHomeomorph m).trans (rightCornerHomeomorph m)

/-- Cut basepoint has exactly the original (c,0,1) spatial coordinates. -/
def sharpBasePoint (m : ℕ) : SharpComplement m :=
  sharpComplementHomeomorph m (DoubleTwistUntwistedFactorGeometry.planarBasePoint m)

theorem sharpBasePoint_coordinates (m : ℕ) :
    (sharpBasePoint m).val = DoubleTwistComplementCover.cutBaseSpace m := by
  change allCornerStraightening m (DoubleTwistComplementCover.cutBaseSpace m) = _
  apply allCornerStraightening_cut
  rfl

def leftSharpBasePoint (m : ℕ) : LeftSharpFactor m :=
  leftCornerHomeomorph m (DoubleTwistUntwistedFactorGeometry.leftPlanarBasePoint m)
def rightSharpBasePoint (m : ℕ) : RightSharpFactor m :=
  rightCornerHomeomorph m (DoubleTwistUntwistedFactorGeometry.rightPlanarBasePoint m)

theorem leftSharpHomeomorph_basePoint (m : ℕ) :
    leftSharpHomeomorph m (DoubleTwistUntwistedFactorGeometry.leftBasePoint m) = leftSharpBasePoint m := by
  simp only [leftSharpHomeomorph, Homeomorph.trans_apply,
    DoubleTwistUntwistedFactorGeometry.leftUntwistHomeomorph_basePoint, leftSharpBasePoint]

theorem rightSharpHomeomorph_basePoint (m : ℕ) :
    rightSharpHomeomorph m (DoubleTwistUntwistedFactorGeometry.rightBasePoint m) = rightSharpBasePoint m := by
  simp only [rightSharpHomeomorph, Homeomorph.trans_apply,
    DoubleTwistUntwistedFactorGeometry.rightUntwistHomeomorph_basePoint, rightSharpBasePoint]

/-- Actual transported cut maps retain the annular original-full-phase action. -/
def leftSharpCutMap (m : ℕ) : C(DoubleTwistOverlapRetraction.PuncturedPlane, LeftSharpFactor m) :=
  (leftSharpHomeomorph m : C(_, _)).comp (DoubleTwistUntwistedFactorGeometry.leftCutInclusion m)
def rightSharpCutMap (m : ℕ) : C(DoubleTwistOverlapRetraction.PuncturedPlane, RightSharpFactor m) :=
  (rightSharpHomeomorph m : C(_, _)).comp (DoubleTwistUntwistedFactorGeometry.rightCutInclusion m)

theorem leftSharpCutMap_coordinates (m : ℕ) (p : DoubleTwistOverlapRetraction.PuncturedPlane) :
    (leftSharpCutMap m p).val.val =
      DoubleTwistOriginalUntwist.cutSpace m (DoubleTwistOriginalUntwist.kBoundary m p.val) := by
  change allCornerStraightening m
    ((DoubleTwistUntwistedFactorGeometry.leftUntwistedCutMap m p).val.val) = _
  rw [DoubleTwistUntwistedFactorGeometry.leftUntwistedCutMap_coordinates]
  apply allCornerStraightening_cut
  rfl

theorem rightSharpCutMap_coordinates (m : ℕ) (p : DoubleTwistOverlapRetraction.PuncturedPlane) :
    (rightSharpCutMap m p).val.val =
      DoubleTwistOriginalUntwist.cutSpace m (DoubleTwistOriginalUntwist.lBoundary m p.val) := by
  change allCornerStraightening m
    ((DoubleTwistUntwistedFactorGeometry.rightUntwistedCutMap m p).val.val) = _
  rw [DoubleTwistUntwistedFactorGeometry.rightUntwistedCutMap_coordinates]
  apply allCornerStraightening_cut
  rfl

theorem leftSharpCutMap_basePoint (m : ℕ) :
    leftSharpCutMap m DoubleTwistOverlapRetraction.planeBasePoint = leftSharpBasePoint m := by
  change leftSharpHomeomorph m
    (DoubleTwistUntwistedFactorGeometry.leftCutInclusion m DoubleTwistOverlapRetraction.planeBasePoint) = _
  rw [DoubleTwistUntwistedFactorGeometry.leftCutInclusion_basePoint, leftSharpHomeomorph_basePoint]

theorem rightSharpCutMap_basePoint (m : ℕ) :
    rightSharpCutMap m DoubleTwistOverlapRetraction.planeBasePoint = rightSharpBasePoint m := by
  change rightSharpHomeomorph m
    (DoubleTwistUntwistedFactorGeometry.rightCutInclusion m DoubleTwistOverlapRetraction.planeBasePoint) = _
  rw [DoubleTwistUntwistedFactorGeometry.rightCutInclusion_basePoint, rightSharpHomeomorph_basePoint]



private def basedHomeomorphGroupEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (b : X) (c : Y) (hb : e b = c) : FundamentalGroup X b ≃* FundamentalGroup Y c := by
  let f : C(X, Y) := e
  let k : C(Y, X) := e.symm
  have hk : k c = b := by
    change e.symm c = b
    rw [← hb, Homeomorph.symm_apply_apply]
  refine KnotHolonomy.Topology.FourPuncturedPlaneBasedMaps.basedGroupEquiv b c f hb k hk ?_ ?_ ?_ ?_
  · exact
      { toFun := fun tp => tp.2
        continuous_toFun := continuous_snd
        map_zero_left := fun p => (e.symm_apply_apply p).symm
        map_one_left := fun _ => rfl }
  · exact
      { toFun := fun tp => tp.2
        continuous_toFun := continuous_snd
        map_zero_left := fun p => (e.apply_symm_apply p).symm
        map_one_left := fun _ => rfl }
  · intro t
    rfl
  · intro t
    rfl

private theorem basedHomeomorphGroupEquiv_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (b : X) (c : Y) (hb : e b = c) (q : FundamentalGroup X b) :
    basedHomeomorphGroupEquiv e b c hb q = FundamentalGroup.mapOfEq (e : C(X, Y)) hb q := rfl
/-- Actual based π1 transport from the original left factor to the sharp cap; no F2 claim. -/
def leftSharpGroupEquiv (m : ℕ) :
    FundamentalGroup (DoubleTwistUntwistedFactorGeometry.LeftFactor m)
      (DoubleTwistUntwistedFactorGeometry.leftBasePoint m) ≃*
    FundamentalGroup (LeftSharpFactor m) (leftSharpBasePoint m) :=
  basedHomeomorphGroupEquiv (leftSharpHomeomorph m)
    (DoubleTwistUntwistedFactorGeometry.leftBasePoint m) (leftSharpBasePoint m)
    (leftSharpHomeomorph_basePoint m)

def rightSharpGroupEquiv (m : ℕ) :
    FundamentalGroup (DoubleTwistUntwistedFactorGeometry.RightFactor m)
      (DoubleTwistUntwistedFactorGeometry.rightBasePoint m) ≃*
    FundamentalGroup (RightSharpFactor m) (rightSharpBasePoint m) :=
  basedHomeomorphGroupEquiv (rightSharpHomeomorph m)
    (DoubleTwistUntwistedFactorGeometry.rightBasePoint m) (rightSharpBasePoint m)
    (rightSharpHomeomorph_basePoint m)

theorem leftSharpGroupEquiv_apply (m : ℕ)
    (q : FundamentalGroup (DoubleTwistUntwistedFactorGeometry.LeftFactor m)
      (DoubleTwistUntwistedFactorGeometry.leftBasePoint m)) :
    leftSharpGroupEquiv m q = FundamentalGroup.mapOfEq
      (leftSharpHomeomorph m : C(_, _)) (leftSharpHomeomorph_basePoint m) q := by
  exact basedHomeomorphGroupEquiv_apply _ _ _ _ q

theorem rightSharpGroupEquiv_apply (m : ℕ)
    (q : FundamentalGroup (DoubleTwistUntwistedFactorGeometry.RightFactor m)
      (DoubleTwistUntwistedFactorGeometry.rightBasePoint m)) :
    rightSharpGroupEquiv m q = FundamentalGroup.mapOfEq
      (rightSharpHomeomorph m : C(_, _)) (rightSharpHomeomorph_basePoint m) q := by
  exact basedHomeomorphGroupEquiv_apply _ _ _ _ q

/-- Exact actual cut-map naturality through original untwist and corner straightening. -/
theorem leftSharpBasedCutMap_naturality (m : ℕ) :
    (leftSharpGroupEquiv m).toMonoidHom.comp
      (FundamentalGroup.mapOfEq (DoubleTwistUntwistedFactorGeometry.leftCutInclusion m)
        (DoubleTwistUntwistedFactorGeometry.leftCutInclusion_basePoint m)) =
      FundamentalGroup.mapOfEq (leftSharpCutMap m) (leftSharpCutMap_basePoint m) := by
  have he := KnotHolonomy.Topology.FourPuncturedPlaneBasedMaps.mapOfEq_comp
    DoubleTwistOverlapRetraction.planeBasePoint (DoubleTwistUntwistedFactorGeometry.leftBasePoint m)
    (DoubleTwistUntwistedFactorGeometry.leftCutInclusion m)
    (DoubleTwistUntwistedFactorGeometry.leftCutInclusion_basePoint m) (leftSharpBasePoint m)
    (leftSharpHomeomorph m : C(_, _)) (leftSharpHomeomorph_basePoint m)
  apply MonoidHom.ext
  intro q
  change leftSharpGroupEquiv m
    (FundamentalGroup.mapOfEq (DoubleTwistUntwistedFactorGeometry.leftCutInclusion m)
      (DoubleTwistUntwistedFactorGeometry.leftCutInclusion_basePoint m) q) = _
  rw [leftSharpGroupEquiv_apply]
  simpa only [leftSharpCutMap, MonoidHom.comp_apply] using congrArg (fun h => h q) he.symm

theorem rightSharpBasedCutMap_naturality (m : ℕ) :
    (rightSharpGroupEquiv m).toMonoidHom.comp
      (FundamentalGroup.mapOfEq (DoubleTwistUntwistedFactorGeometry.rightCutInclusion m)
        (DoubleTwistUntwistedFactorGeometry.rightCutInclusion_basePoint m)) =
      FundamentalGroup.mapOfEq (rightSharpCutMap m) (rightSharpCutMap_basePoint m) := by
  have he := KnotHolonomy.Topology.FourPuncturedPlaneBasedMaps.mapOfEq_comp
    DoubleTwistOverlapRetraction.planeBasePoint (DoubleTwistUntwistedFactorGeometry.rightBasePoint m)
    (DoubleTwistUntwistedFactorGeometry.rightCutInclusion m)
    (DoubleTwistUntwistedFactorGeometry.rightCutInclusion_basePoint m) (rightSharpBasePoint m)
    (rightSharpHomeomorph m : C(_, _)) (rightSharpHomeomorph_basePoint m)
  apply MonoidHom.ext
  intro q
  change rightSharpGroupEquiv m
    (FundamentalGroup.mapOfEq (DoubleTwistUntwistedFactorGeometry.rightCutInclusion m)
      (DoubleTwistUntwistedFactorGeometry.rightCutInclusion_basePoint m) q) = _
  rw [rightSharpGroupEquiv_apply]
  simpa only [rightSharpCutMap, MonoidHom.comp_apply] using congrArg (fun h => h q) he.symm



theorem sharpBaseline_planar (m : ℕ) (t : ℝ) : sharpBaseline m t 2 = 0 := by
  simp [sharpBaseline, startPoint, runVelocity, velocityJump, Fin.sum_univ_succ]

theorem sharpImage_planar (m : ℕ) (p : Space) (hp : p ∈ sharpImage m) : p 2 = 0 := by
  obtain ⟨t, ht, rfl⟩ := hp
  exact sharpBaseline_planar m t

/-- Straightening fixes the literal cut, so its actual four punctures are unchanged. -/
theorem sharpImage_cut_mem_iff (m : ℕ) (p : Space)
    (hp : p 0 = DoubleTwistComplementCover.cutAxis m) :
    p ∈ sharpImage m ↔ p ∈ DoubleTwistUntwistedFactorGeometry.baselineImage m := by
  have h := allCornerStraightening_mem_sharpImage_iff m p
  rw [allCornerStraightening_cut m p hp] at h
  exact h

theorem sharpImage_cut (m : ℕ) :
    sharpImage m ∩ DoubleTwistComplementCover.cutPlane m =
      range (DoubleTwistComplementCover.cutPoint m) := by
  rw [← DoubleTwistUntwistedFactorGeometry.baseline_image_cut m]
  ext p
  constructor
  · rintro ⟨hp, hc⟩
    exact ⟨(sharpImage_cut_mem_iff m p hc).mp hp, hc⟩
  · rintro ⟨hp, hc⟩
    exact ⟨(sharpImage_cut_mem_iff m p hc).mpr hp, hc⟩

end KnotHolonomy.Family.DoubleTwistCapCornerStraightening


