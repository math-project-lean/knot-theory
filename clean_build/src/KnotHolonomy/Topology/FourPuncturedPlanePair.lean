import KnotHolonomy.Topology.FourPuncturedPlaneBasedMaps
import KnotHolonomy.Topology.BasedVanKampen
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! Actual recursive two-puncture decomposition by an upper annex. All spaces
are point complements, all retractions are explicit maps, and every basepoint
has coordinates (0,1). Planar counterclockwise loops are not here identified
with positive oriented knot meridians. -/

noncomputable section
open Set Function
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace KnotHolonomy.Topology.FourPuncturedPlanePair

open KnotHolonomy.Family.DoubleTwistOverlapRetraction
open FourPuncturedPlane FourPuncturedPlaneSinglePoint FourPuncturedPlaneBasedMaps

/-- Two actual collinear punctures. -/
def pairPuncture (a b : ℝ) (j : Fin 2) : Plane := ![singlePuncture a, singlePuncture b] j
abbrev PairPlane (a b : ℝ) := ↥((range (pairPuncture a b))ᶜ)

def cut (a b : ℝ) : ℝ := (a + b) / 2
def collar (a b : ℝ) : ℝ := (b - a) / 4

theorem cut_bounds (a b : ℝ) (hgap : a + 1 / 2 < b) :
    a < cut a b - collar a b ∧ cut a b - collar a b < cut a b ∧
      cut a b < cut a b + collar a b ∧ cut a b + collar a b < b ∧
      a + meridianRadius < cut a b ∧ cut a b < b - meridianRadius := by
  dsimp [cut, collar, meridianRadius]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private theorem pairAbove_avoids (a b x : ℝ) : ![x, 1] ∉ range (pairPuncture a b) := by
  rintro ⟨j, hj⟩
  have hy := congrFun hj 1
  fin_cases j <;> norm_num [pairPuncture, singlePuncture] at hy

def pairBasePoint (a b : ℝ) : PairPlane a b := ⟨![0, 1], pairAbove_avoids a b 0⟩

instance pairPathConnected (a b : ℝ) : PathConnectedSpace (PairPlane a b) :=
  isPathConnected_iff_pathConnectedSpace.mp
    ((Set.finite_range (pairPuncture a b)).countable.isPathConnected_compl_of_one_lt_rank
      (by norm_num [Plane, rank_fin_fun]))

instance singlePathConnected (a : ℝ) : PathConnectedSpace (SinglePlane a) :=
  isPathConnected_iff_pathConnectedSpace.mp
    ((Set.countable_singleton (singlePuncture a)).isPathConnected_compl_of_one_lt_rank
      (by norm_num [Plane, rank_fin_fun]))

/-- The upper annex keeps the actual coordinate basepoint in both factors. -/
def leftRegion (a b : ℝ) : Set (PairPlane a b) :=
  {p | p.val 0 < cut a b + collar a b ∨ 1 / 2 < p.val 1}
def rightRegion (a b : ℝ) : Set (PairPlane a b) :=
  {p | cut a b - collar a b < p.val 0 ∨ 1 / 2 < p.val 1}
abbrev LeftRegion (a b : ℝ) := ↥(leftRegion a b)
abbrev RightRegion (a b : ℝ) := ↥(rightRegion a b)
abbrev MiddleRegion (a b : ℝ) := ↥(leftRegion a b ∩ rightRegion a b : Set (PairPlane a b))

theorem leftRegion_isOpen (a b : ℝ) : IsOpen (leftRegion a b) :=
  (isOpen_lt ((continuous_apply 0).comp continuous_subtype_val) continuous_const).union
    (isOpen_lt continuous_const ((continuous_apply 1).comp continuous_subtype_val))
theorem rightRegion_isOpen (a b : ℝ) : IsOpen (rightRegion a b) :=
  (isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtype_val)).union
    (isOpen_lt continuous_const ((continuous_apply 1).comp continuous_subtype_val))

theorem regions_cover (a b : ℝ) (hgap : a + 1 / 2 < b) :
    leftRegion a b ∪ rightRegion a b = univ := by
  ext p
  simp only [mem_union, mem_univ, iff_true]
  change (p.val 0 < cut a b + collar a b ∨ 1 / 2 < p.val 1) ∨
    (cut a b - collar a b < p.val 0 ∨ 1 / 2 < p.val 1)
  by_cases hp : p.val 0 < cut a b + collar a b
  · exact Or.inl (Or.inl hp)
  · exact Or.inr (Or.inl (by linarith [(cut_bounds a b hgap).2.1, (cut_bounds a b hgap).2.2.1]))

theorem basePoint_mem_middle (a b : ℝ) : pairBasePoint a b ∈ leftRegion a b ∩ rightRegion a b := by
  constructor <;> right <;> norm_num [pairBasePoint]

/-- Blend weight: full clamp below the annex, identity on height one. -/
def alpha (y : ℝ) : ℝ := max 0 (min 1 (2 * (1 - y)))

theorem alpha_nonneg (y : ℝ) : 0 ≤ alpha y := le_max_left _ _
theorem alpha_le_one (y : ℝ) : alpha y ≤ 1 := max_le (by norm_num) (min_le_left _ _)
@[simp] theorem alpha_one : alpha 1 = 0 := by norm_num [alpha]
@[simp] theorem alpha_zero : alpha 0 = 1 := by norm_num [alpha]

theorem alpha_eq_one (y : ℝ) (hy : y ≤ 1 / 2) : alpha y = 1 := by
  simp [alpha, min_eq_left (by linarith : (1 : ℝ) ≤ 2 * (1 - y))]

theorem alpha_continuous : Continuous alpha := by
  unfold alpha
  fun_prop

def leftBlend (a b : ℝ) (t : unitInterval) (p : Plane) : Plane :=
  ![(1 - (t : ℝ) * alpha (p 1)) * p 0 + (t : ℝ) * alpha (p 1) * min (p 0) (cut a b), p 1]
def rightBlend (a b : ℝ) (t : unitInterval) (p : Plane) : Plane :=
  ![(1 - (t : ℝ) * alpha (p 1)) * p 0 + (t : ℝ) * alpha (p 1) * max (p 0) (cut a b), p 1]

theorem blend_weight_bounds (t : unitInterval) (p : Plane) :
    0 ≤ (t : ℝ) * alpha (p 1) ∧ (t : ℝ) * alpha (p 1) ≤ 1 := by
  constructor
  · exact mul_nonneg t.property.1 (alpha_nonneg _)
  · nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (alpha_nonneg (p 1)),
      alpha_le_one (p 1)]

theorem leftBlend_le (a b : ℝ) (t : unitInterval) (p : Plane) : leftBlend a b t p 0 ≤ p 0 := by
  have hs := (blend_weight_bounds t p).1
  have hm := min_le_left (p 0) (cut a b)
  simp only [leftBlend, Matrix.cons_val_zero]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr hm)]
theorem rightBlend_ge (a b : ℝ) (t : unitInterval) (p : Plane) : p 0 ≤ rightBlend a b t p 0 := by
  have hs := (blend_weight_bounds t p).1
  have hm := le_max_left (p 0) (cut a b)
  simp only [rightBlend, Matrix.cons_val_zero]
  nlinarith [mul_nonneg hs (sub_nonneg.mpr hm)]

theorem leftBlend_fixed_of_le (a b : ℝ) (t : unitInterval) (p : Plane) (hp : p 0 ≤ cut a b) :
    leftBlend a b t p = p := by
  ext k
  fin_cases k
  · simp [leftBlend, min_eq_left hp]
    ring
  · simp [leftBlend]
theorem rightBlend_fixed_of_ge (a b : ℝ) (t : unitInterval) (p : Plane) (hp : cut a b ≤ p 0) :
    rightBlend a b t p = p := by
  ext k
  fin_cases k
  · simp [rightBlend, max_eq_left hp]
    ring
  · simp [rightBlend]

theorem leftBlend_avoids_left (a b : ℝ) (hgap : a + 1 / 2 < b)
    (t : unitInterval) (p : SinglePlane a) :
    leftBlend a b t p.val ∉ ({singlePuncture a} : Set Plane) := by
  by_cases hp : p.val 0 ≤ cut a b
  · rw [leftBlend_fixed_of_le a b t p.val hp]
    exact p.property
  · intro h
    have hx := congrFun (mem_singleton_iff.mp h) 0
    have hs := (blend_weight_bounds t p.val).2
    have hc : a < cut a b := lt_trans (cut_bounds a b hgap).1 (cut_bounds a b hgap).2.1
    simp [leftBlend, singlePuncture, min_eq_right (le_of_not_ge hp)] at hx
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr (le_of_not_ge hp))]

theorem rightBlend_avoids_right (a b : ℝ) (hgap : a + 1 / 2 < b)
    (t : unitInterval) (p : SinglePlane b) :
    rightBlend a b t p.val ∉ ({singlePuncture b} : Set Plane) := by
  by_cases hp : cut a b ≤ p.val 0
  · rw [rightBlend_fixed_of_ge a b t p.val hp]
    exact p.property
  · intro h
    have hx := congrFun (mem_singleton_iff.mp h) 0
    have hs := (blend_weight_bounds t p.val).2
    have hc : cut a b < b := lt_trans (cut_bounds a b hgap).2.2.1 (cut_bounds a b hgap).2.2.2.1
    simp [rightBlend, singlePuncture, max_eq_right (le_of_not_ge hp)] at hx
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr (le_of_not_ge hp))]

private theorem blend_continuous (a b : ℝ) (isLeft : Bool) :
    Continuous (fun tp : unitInterval × Plane =>
      if isLeft then leftBlend a b tp.1 tp.2 else rightBlend a b tp.1 tp.2) := by
  cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    apply continuous_pi
    intro k
    fin_cases k
    · have ht : Continuous (fun tp : unitInterval × Plane => (tp.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hx : Continuous (fun tp : unitInterval × Plane => tp.2 0) :=
        (continuous_apply 0).comp continuous_snd
      have hy : Continuous (fun tp : unitInterval × Plane => tp.2 1) :=
        (continuous_apply 1).comp continuous_snd
      have hw := ht.mul (alpha_continuous.comp hy)
      first
      | exact ((continuous_const.sub hw).mul hx).add (hw.mul (hx.min continuous_const))
      | exact ((continuous_const.sub hw).mul hx).add (hw.mul (hx.max continuous_const))
    · change Continuous (fun tp : unitInterval × Plane => tp.2 1)
      exact (continuous_apply 1).comp continuous_snd

theorem leftBlend_continuous (a b : ℝ) :
    Continuous (fun tp : unitInterval × Plane => leftBlend a b tp.1 tp.2) :=
  blend_continuous a b true
theorem rightBlend_continuous (a b : ℝ) :
    Continuous (fun tp : unitInterval × Plane => rightBlend a b tp.1 tp.2) :=
  blend_continuous a b false


/-- Actual inclusions from the annex factors into the single-puncture planes. -/
def leftForget (a b : ℝ) (p : LeftRegion a b) : SinglePlane a := ⟨p.val.val, by
  intro h
  exact p.val.property ⟨0, by simpa [pairPuncture] using (mem_singleton_iff.mp h).symm⟩⟩
def rightForget (a b : ℝ) (p : RightRegion a b) : SinglePlane b := ⟨p.val.val, by
  intro h
  exact p.val.property ⟨1, by simpa [pairPuncture] using (mem_singleton_iff.mp h).symm⟩⟩
def leftForgetMap (a b : ℝ) : C(LeftRegion a b, SinglePlane a) :=
  ⟨leftForget a b, Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _⟩
def rightForgetMap (a b : ℝ) : C(RightRegion a b, SinglePlane b) :=
  ⟨rightForget a b, Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _⟩

/-- Actual leaf retractions; their upper-annex part is fixed pointwise at height one. -/
def leftFoldPair (a b : ℝ) (hgap : a + 1 / 2 < b) (p : SinglePlane a) : PairPlane a b :=
  ⟨leftBlend a b 1 p.val, by
    rintro ⟨j, hj⟩
    fin_cases j
    · exact leftBlend_avoids_left a b hgap 1 p (by simpa [pairPuncture] using hj.symm)
    · have hx : b = leftBlend a b 1 p.val 0 := by
        simpa [pairPuncture, singlePuncture] using congrFun hj 0
      have hy : p.val 1 = 0 := by
        simpa [pairPuncture, singlePuncture, leftBlend] using (congrFun hj 1).symm
      simp [leftBlend, hy] at hx
      have hmin := min_le_right (p.val 0) (cut a b)
      have hcb : cut a b < b := lt_trans (cut_bounds a b hgap).2.2.1 (cut_bounds a b hgap).2.2.2.1
      linarith⟩
def rightFoldPair (a b : ℝ) (hgap : a + 1 / 2 < b) (p : SinglePlane b) : PairPlane a b :=
  ⟨rightBlend a b 1 p.val, by
    rintro ⟨j, hj⟩
    fin_cases j
    · have hx : a = rightBlend a b 1 p.val 0 := by
        simpa [pairPuncture, singlePuncture] using congrFun hj 0
      have hy : p.val 1 = 0 := by
        simpa [pairPuncture, singlePuncture, rightBlend] using (congrFun hj 1).symm
      simp [rightBlend, hy] at hx
      have hmax := le_max_right (p.val 0) (cut a b)
      have hac : a < cut a b := lt_trans (cut_bounds a b hgap).1 (cut_bounds a b hgap).2.1
      linarith
    · exact rightBlend_avoids_right a b hgap 1 p (by simpa [pairPuncture] using hj.symm)⟩

def leftLeafClamp (a b : ℝ) (hgap : a + 1 / 2 < b) (p : SinglePlane a) : LeftRegion a b :=
  ⟨leftFoldPair a b hgap p, by
    change leftBlend a b 1 p.val 0 < cut a b + collar a b ∨ 1 / 2 < p.val 1
    by_cases hy : 1 / 2 < p.val 1
    · exact Or.inr hy
    · left
      have he : leftBlend a b 1 p.val 0 = min (p.val 0) (cut a b) := by
        simp [leftBlend, alpha_eq_one _ (le_of_not_gt hy)]
      rw [he]
      exact lt_of_le_of_lt (min_le_right (p.val 0) (cut a b)) (cut_bounds a b hgap).2.2.1⟩
def rightLeafClamp (a b : ℝ) (hgap : a + 1 / 2 < b) (p : SinglePlane b) : RightRegion a b :=
  ⟨rightFoldPair a b hgap p, by
    change cut a b - collar a b < rightBlend a b 1 p.val 0 ∨ 1 / 2 < p.val 1
    by_cases hy : 1 / 2 < p.val 1
    · exact Or.inr hy
    · left
      have he : rightBlend a b 1 p.val 0 = max (p.val 0) (cut a b) := by
        simp [rightBlend, alpha_eq_one _ (le_of_not_gt hy)]
      rw [he]
      exact lt_of_lt_of_le (cut_bounds a b hgap).2.1 (le_max_right (p.val 0) (cut a b))⟩

def leftLeafClampMap (a b : ℝ) (hgap : a + 1 / 2 < b) : C(SinglePlane a, LeftRegion a b) :=
  ⟨leftLeafClamp a b hgap, by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (leftBlend_continuous a b).comp (continuous_const.prodMk continuous_subtype_val)⟩
def rightLeafClampMap (a b : ℝ) (hgap : a + 1 / 2 < b) : C(SinglePlane b, RightRegion a b) :=
  ⟨rightLeafClamp a b hgap, by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (rightBlend_continuous a b).comp (continuous_const.prodMk continuous_subtype_val)⟩

def leftLeafDeformation (a b : ℝ) (hgap : a + 1 / 2 < b)
    (tp : unitInterval × SinglePlane a) : SinglePlane a :=
  ⟨leftBlend a b tp.1 tp.2.val, leftBlend_avoids_left a b hgap tp.1 tp.2⟩
def rightLeafDeformation (a b : ℝ) (hgap : a + 1 / 2 < b)
    (tp : unitInterval × SinglePlane b) : SinglePlane b :=
  ⟨rightBlend a b tp.1 tp.2.val, rightBlend_avoids_right a b hgap tp.1 tp.2⟩

def leftLeafHomotopy (a b : ℝ) (hgap : a + 1 / 2 < b) :
    (ContinuousMap.id (SinglePlane a)).Homotopy
      ((leftForgetMap a b).comp (leftLeafClampMap a b hgap)) where
  toFun := leftLeafDeformation a b hgap
  continuous_toFun := Continuous.subtype_mk
    ((leftBlend_continuous a b).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
  map_zero_left p := by
    apply Subtype.ext
    ext k
    fin_cases k <;> simp [leftLeafDeformation, leftBlend]
  map_one_left p := by
    apply Subtype.ext
    ext k
    fin_cases k <;> simp [leftLeafDeformation, leftBlend, leftForgetMap, leftForget,
      leftLeafClampMap, leftLeafClamp, leftFoldPair]

def rightLeafHomotopy (a b : ℝ) (hgap : a + 1 / 2 < b) :
    (ContinuousMap.id (SinglePlane b)).Homotopy
      ((rightForgetMap a b).comp (rightLeafClampMap a b hgap)) where
  toFun := rightLeafDeformation a b hgap
  continuous_toFun := Continuous.subtype_mk
    ((rightBlend_continuous a b).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
  map_zero_left p := by
    apply Subtype.ext
    ext k
    fin_cases k <;> simp [rightLeafDeformation, rightBlend]
  map_one_left p := by
    apply Subtype.ext
    ext k
    fin_cases k <;> simp [rightLeafDeformation, rightBlend, rightForgetMap, rightForget,
      rightLeafClampMap, rightLeafClamp, rightFoldPair]

private theorem leftRegionBlend_avoids (a b : ℝ) (hgap : a + 1 / 2 < b)
    (t : unitInterval) (p : LeftRegion a b) : leftBlend a b t p.val.val ∉ range (pairPuncture a b) := by
  rintro ⟨j, hj⟩
  fin_cases j
  · exact leftBlend_avoids_left a b hgap t (leftForget a b p)
      (by simpa [pairPuncture, leftForget] using hj.symm)
  · have hx : b = leftBlend a b t p.val.val 0 := by
      simpa [pairPuncture, singlePuncture] using congrFun hj 0
    have hy : p.val.val 1 = 0 := by
      simpa [pairPuncture, singlePuncture, leftBlend] using (congrFun hj 1).symm
    rcases p.property with hp | hp
    · have hcb := (cut_bounds a b hgap).2.2.2.1
      have hle := leftBlend_le a b t p.val.val
      linarith
    · linarith
private theorem rightRegionBlend_avoids (a b : ℝ) (hgap : a + 1 / 2 < b)
    (t : unitInterval) (p : RightRegion a b) : rightBlend a b t p.val.val ∉ range (pairPuncture a b) := by
  rintro ⟨j, hj⟩
  fin_cases j
  · have hx : a = rightBlend a b t p.val.val 0 := by
      simpa [pairPuncture, singlePuncture] using congrFun hj 0
    have hy : p.val.val 1 = 0 := by
      simpa [pairPuncture, singlePuncture, rightBlend] using (congrFun hj 1).symm
    rcases p.property with hp | hp
    · have hac := (cut_bounds a b hgap).1
      have hge := rightBlend_ge a b t p.val.val
      linarith
    · linarith
  · exact rightBlend_avoids_right a b hgap t (rightForget a b p)
      (by simpa [pairPuncture, rightForget] using hj.symm)

def leftRegionDeformation (a b : ℝ) (hgap : a + 1 / 2 < b)
    (tp : unitInterval × LeftRegion a b) : LeftRegion a b :=
  ⟨⟨leftBlend a b tp.1 tp.2.val.val, leftRegionBlend_avoids a b hgap tp.1 tp.2⟩, by
    rcases tp.2.property with hp | hp
    · left
      exact lt_of_le_of_lt (leftBlend_le a b tp.1 tp.2.val.val) hp
    · right
      exact hp⟩
def rightRegionDeformation (a b : ℝ) (hgap : a + 1 / 2 < b)
    (tp : unitInterval × RightRegion a b) : RightRegion a b :=
  ⟨⟨rightBlend a b tp.1 tp.2.val.val, rightRegionBlend_avoids a b hgap tp.1 tp.2⟩, by
    rcases tp.2.property with hp | hp
    · left
      exact lt_of_lt_of_le hp (rightBlend_ge a b tp.1 tp.2.val.val)
    · right
      exact hp⟩

def leftRegionHomotopy (a b : ℝ) (hgap : a + 1 / 2 < b) :
    (ContinuousMap.id (LeftRegion a b)).Homotopy
      ((leftLeafClampMap a b hgap).comp (leftForgetMap a b)) where
  toFun := leftRegionDeformation a b hgap
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (leftBlend_continuous a b).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
  map_zero_left p := by
    apply Subtype.ext
    apply Subtype.ext
    ext k
    fin_cases k <;> simp [leftRegionDeformation, leftBlend]
  map_one_left p := by
    apply Subtype.ext
    apply Subtype.ext
    ext k
    fin_cases k <;> simp [leftRegionDeformation, leftBlend, leftForgetMap, leftForget,
      leftLeafClampMap, leftLeafClamp, leftFoldPair]

def rightRegionHomotopy (a b : ℝ) (hgap : a + 1 / 2 < b) :
    (ContinuousMap.id (RightRegion a b)).Homotopy
      ((rightLeafClampMap a b hgap).comp (rightForgetMap a b)) where
  toFun := rightRegionDeformation a b hgap
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (rightBlend_continuous a b).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
  map_zero_left p := by
    apply Subtype.ext
    apply Subtype.ext
    ext k
    fin_cases k <;> simp [rightRegionDeformation, rightBlend]
  map_one_left p := by
    apply Subtype.ext
    apply Subtype.ext
    ext k
    fin_cases k <;> simp [rightRegionDeformation, rightBlend, rightForgetMap, rightForget,
      rightLeafClampMap, rightLeafClamp, rightFoldPair]



/-- The genuine intersection contracts upwards and then horizontally. -/
def middleBasePoint (a b : ℝ) : MiddleRegion a b :=
  ⟨pairBasePoint a b, basePoint_mem_middle a b⟩

def liftHeight (t : unitInterval) (y : ℝ) : ℝ := (1 - (t : ℝ)) * y + (t : ℝ)

theorem liftHeight_above (t : unitInterval) (y : ℝ) (hy : 1 / 2 < y) :
    1 / 2 < liftHeight t y := by
  simpa only [liftHeight, smul_eq_mul, mul_one, Set.mem_Ioi] using
    (convex_Ioi (𝕜 := ℝ) (1 / 2 : ℝ)) hy (show (1 / 2 : ℝ) < 1 by norm_num)
      (sub_nonneg.mpr t.property.2) t.property.1 (by ring)

private theorem middleVertical_avoids (a b : ℝ) (hgap : a + 1 / 2 < b)
    (t : unitInterval) (p : MiddleRegion a b) :
    ![p.val.val 0, liftHeight t (p.val.val 1)] ∉ range (pairPuncture a b) := by
  rintro ⟨j, hj⟩
  have hy : 0 = liftHeight t (p.val.val 1) := by
    fin_cases j <;> simpa [pairPuncture, singlePuncture] using congrFun hj 1
  fin_cases j
  · have hx : a = p.val.val 0 := by simpa [pairPuncture, singlePuncture] using congrFun hj 0
    rcases p.property.2 with hp | hp
    · have hb := (cut_bounds a b hgap).1
      linarith
    · have hu := liftHeight_above t (p.val.val 1) hp
      linarith
  · have hx : b = p.val.val 0 := by simpa [pairPuncture, singlePuncture] using congrFun hj 0
    rcases p.property.1 with hp | hp
    · have hb := (cut_bounds a b hgap).2.2.2.1
      linarith
    · have hu := liftHeight_above t (p.val.val 1) hp
      linarith

def middleVertical (a b : ℝ) (hgap : a + 1 / 2 < b)
    (tp : unitInterval × MiddleRegion a b) : MiddleRegion a b :=
  ⟨⟨![tp.2.val.val 0, liftHeight tp.1 (tp.2.val.val 1)],
    middleVertical_avoids a b hgap tp.1 tp.2⟩, by
    constructor
    · rcases tp.2.property.1 with hp | hp
      · exact Or.inl hp
      · exact Or.inr (liftHeight_above tp.1 _ hp)
    · rcases tp.2.property.2 with hp | hp
      · exact Or.inl hp
      · exact Or.inr (liftHeight_above tp.1 _ hp)⟩

theorem middleVertical_continuous (a b : ℝ) (hgap : a + 1 / 2 < b) :
    Continuous (middleVertical a b hgap) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  fin_cases k
  · change Continuous (fun tp : unitInterval × MiddleRegion a b => tp.2.val.val 0)
    exact (continuous_apply 0).comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  · change Continuous (fun tp : unitInterval × MiddleRegion a b => liftHeight tp.1 (tp.2.val.val 1))
    have ht : Continuous (fun tp : unitInterval × MiddleRegion a b => (tp.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hy : Continuous (fun tp : unitInterval × MiddleRegion a b => tp.2.val.val 1) :=
      (continuous_apply 1).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    exact ((continuous_const.sub ht).mul hy).add ht

def middleLiftMap (a b : ℝ) (hgap : a + 1 / 2 < b) : C(MiddleRegion a b, MiddleRegion a b) :=
  ⟨fun p => middleVertical a b hgap (1, p),
    (middleVertical_continuous a b hgap).comp (continuous_const.prodMk continuous_id)⟩

def middleVerticalHomotopy (a b : ℝ) (hgap : a + 1 / 2 < b) :
    (ContinuousMap.id (MiddleRegion a b)).Homotopy (middleLiftMap a b hgap) where
  toFun := middleVertical a b hgap
  continuous_toFun := middleVertical_continuous a b hgap
  map_zero_left p := by
    apply Subtype.ext
    apply Subtype.ext
    ext k
    fin_cases k <;> simp [middleVertical, liftHeight]
  map_one_left p := rfl

def middleHorizontal (a b : ℝ) (tp : unitInterval × MiddleRegion a b) : MiddleRegion a b :=
  ⟨⟨![(1 - (tp.1 : ℝ)) * tp.2.val.val 0, 1], pairAbove_avoids a b _⟩, by
    constructor <;> right <;> norm_num⟩

def middleHorizontalHomotopy (a b : ℝ) (hgap : a + 1 / 2 < b) :
    (middleLiftMap a b hgap).Homotopy (ContinuousMap.const _ (middleBasePoint a b)) where
  toFun := middleHorizontal a b
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    fin_cases k
    · change Continuous (fun tp : unitInterval × MiddleRegion a b => (1 - (tp.1 : ℝ)) * tp.2.val.val 0)
      exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_apply 0).comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
    · exact continuous_const
  map_zero_left p := by
    apply Subtype.ext
    apply Subtype.ext
    ext k
    fin_cases k <;> simp [middleHorizontal, middleLiftMap, middleVertical, liftHeight]
  map_one_left p := by
    apply Subtype.ext
    apply Subtype.ext
    ext k
    fin_cases k <;> simp [middleHorizontal, middleBasePoint, pairBasePoint]

theorem middleContractible (a b : ℝ) (hgap : a + 1 / 2 < b) :
    ContractibleSpace (MiddleRegion a b) :=
  (contractible_iff_id_nullhomotopic _).mpr
    ⟨middleBasePoint a b, ⟨(middleVerticalHomotopy a b hgap).trans (middleHorizontalHomotopy a b hgap)⟩⟩

/-- The actual common basepoints of the annex factors. -/
def leftBasePoint (a b : ℝ) : LeftRegion a b := ⟨pairBasePoint a b, (basePoint_mem_middle a b).1⟩
def rightBasePoint (a b : ℝ) : RightRegion a b := ⟨pairBasePoint a b, (basePoint_mem_middle a b).2⟩

@[simp] theorem leftForget_basePoint (a b : ℝ) :
    leftForgetMap a b (leftBasePoint a b) = singleAboveBasePoint a := rfl
@[simp] theorem rightForget_basePoint (a b : ℝ) :
    rightForgetMap a b (rightBasePoint a b) = singleAboveBasePoint b := rfl

@[simp] theorem leftClamp_basePoint (a b : ℝ) (hgap : a + 1 / 2 < b) :
    leftLeafClampMap a b hgap (singleAboveBasePoint a) = leftBasePoint a b := by
  apply Subtype.ext
  apply Subtype.ext
  ext k
  fin_cases k <;> simp [leftLeafClampMap, leftLeafClamp, leftFoldPair, leftBlend,
    singleAboveBasePoint, leftBasePoint, pairBasePoint]
@[simp] theorem rightClamp_basePoint (a b : ℝ) (hgap : a + 1 / 2 < b) :
    rightLeafClampMap a b hgap (singleAboveBasePoint b) = rightBasePoint a b := by
  apply Subtype.ext
  apply Subtype.ext
  ext k
  fin_cases k <;> simp [rightLeafClampMap, rightLeafClamp, rightFoldPair, rightBlend,
    singleAboveBasePoint, rightBasePoint, pairBasePoint]

theorem leftLeafHomotopy_base_fixed (a b : ℝ) (hgap : a + 1 / 2 < b) (t : unitInterval) :
    leftLeafHomotopy a b hgap (t, singleAboveBasePoint a) = singleAboveBasePoint a := by
  apply Subtype.ext
  change leftBlend a b t (![0, 1] : Plane) = ![0, 1]
  ext k
  fin_cases k <;> simp [leftBlend]
theorem rightLeafHomotopy_base_fixed (a b : ℝ) (hgap : a + 1 / 2 < b) (t : unitInterval) :
    rightLeafHomotopy a b hgap (t, singleAboveBasePoint b) = singleAboveBasePoint b := by
  apply Subtype.ext
  change rightBlend a b t (![0, 1] : Plane) = ![0, 1]
  ext k
  fin_cases k <;> simp [rightBlend]
theorem leftRegionHomotopy_base_fixed (a b : ℝ) (hgap : a + 1 / 2 < b) (t : unitInterval) :
    leftRegionHomotopy a b hgap (t, leftBasePoint a b) = leftBasePoint a b := by
  apply Subtype.ext
  apply Subtype.ext
  change leftBlend a b t (![0, 1] : Plane) = ![0, 1]
  ext k
  fin_cases k <;> simp [leftBlend]
theorem rightRegionHomotopy_base_fixed (a b : ℝ) (hgap : a + 1 / 2 < b) (t : unitInterval) :
    rightRegionHomotopy a b hgap (t, rightBasePoint a b) = rightBasePoint a b := by
  apply Subtype.ext
  apply Subtype.ext
  change rightBlend a b t (![0, 1] : Plane) = ![0, 1]
  ext k
  fin_cases k <;> simp [rightBlend]

theorem leftPathConnected (a b : ℝ) (hgap : a + 1 / 2 < b) : PathConnectedSpace (LeftRegion a b) := by
  refine { nonempty := ⟨leftBasePoint a b⟩, joined := ?_ }
  intro p q
  exact ⟨((leftRegionHomotopy a b hgap).evalAt p).trans
    (((PathConnectedSpace.somePath (leftForget a b p) (leftForget a b q)).map
      (leftLeafClampMap a b hgap).continuous).trans ((leftRegionHomotopy a b hgap).evalAt q).symm)⟩
theorem rightPathConnected (a b : ℝ) (hgap : a + 1 / 2 < b) : PathConnectedSpace (RightRegion a b) := by
  refine { nonempty := ⟨rightBasePoint a b⟩, joined := ?_ }
  intro p q
  exact ⟨((rightRegionHomotopy a b hgap).evalAt p).trans
    (((PathConnectedSpace.somePath (rightForget a b p) (rightForget a b q)).map
      (rightLeafClampMap a b hgap).continuous).trans ((rightRegionHomotopy a b hgap).evalAt q).symm)⟩

def leftLeafGroupEquiv (a b : ℝ) (hgap : a + 1 / 2 < b) :
    FundamentalGroup (LeftRegion a b) (leftBasePoint a b) ≃*
      FundamentalGroup (SinglePlane a) (singleAboveBasePoint a) :=
  basedGroupEquiv (leftBasePoint a b) (singleAboveBasePoint a) (leftForgetMap a b) rfl
    (leftLeafClampMap a b hgap) (leftClamp_basePoint a b hgap)
    (leftRegionHomotopy a b hgap).symm (leftLeafHomotopy a b hgap).symm
    (fun t => leftRegionHomotopy_base_fixed a b hgap (unitInterval.symm t))
    (fun t => leftLeafHomotopy_base_fixed a b hgap (unitInterval.symm t))
def rightLeafGroupEquiv (a b : ℝ) (hgap : a + 1 / 2 < b) :
    FundamentalGroup (RightRegion a b) (rightBasePoint a b) ≃*
      FundamentalGroup (SinglePlane b) (singleAboveBasePoint b) :=
  basedGroupEquiv (rightBasePoint a b) (singleAboveBasePoint b) (rightForgetMap a b) rfl
    (rightLeafClampMap a b hgap) (rightClamp_basePoint a b hgap)
    (rightRegionHomotopy a b hgap).symm (rightLeafHomotopy a b hgap).symm
    (fun t => rightRegionHomotopy_base_fixed a b hgap (unitInterval.symm t))
    (fun t => rightLeafHomotopy_base_fixed a b hgap (unitInterval.symm t))




/-- Actual leaf-to-plane continuous maps. -/
def leftLeafAmbientMap (a b : ℝ) (hgap : a + 1 / 2 < b) : C(SinglePlane a, PairPlane a b) :=
  (BasedVanKampen.ambientMap (leftRegion a b)).comp (leftLeafClampMap a b hgap)
def rightLeafAmbientMap (a b : ℝ) (hgap : a + 1 / 2 < b) : C(SinglePlane b, PairPlane a b) :=
  (BasedVanKampen.ambientMap (rightRegion a b)).comp (rightLeafClampMap a b hgap)

@[simp] theorem leftLeafAmbient_basePoint (a b : ℝ) (hgap : a + 1 / 2 < b) :
    leftLeafAmbientMap a b hgap (singleAboveBasePoint a) = pairBasePoint a b := by
  change (BasedVanKampen.ambientMap (leftRegion a b))
    (leftLeafClampMap a b hgap (singleAboveBasePoint a)) = _
  rw [leftClamp_basePoint]
  rfl
@[simp] theorem rightLeafAmbient_basePoint (a b : ℝ) (hgap : a + 1 / 2 < b) :
    rightLeafAmbientMap a b hgap (singleAboveBasePoint b) = pairBasePoint a b := by
  change (BasedVanKampen.ambientMap (rightRegion a b))
    (rightLeafClampMap a b hgap (singleAboveBasePoint b)) = _
  rw [rightClamp_basePoint]
  rfl

def leftLeafInjection (a b : ℝ) (hgap : a + 1 / 2 < b) :
    FundamentalGroup (SinglePlane a) (singleAboveBasePoint a) →*
      FundamentalGroup (PairPlane a b) (pairBasePoint a b) :=
  (FundamentalGroup.map (BasedVanKampen.ambientMap (leftRegion a b)) (leftBasePoint a b)).comp
    (leftLeafGroupEquiv a b hgap).symm.toMonoidHom
def rightLeafInjection (a b : ℝ) (hgap : a + 1 / 2 < b) :
    FundamentalGroup (SinglePlane b) (singleAboveBasePoint b) →*
      FundamentalGroup (PairPlane a b) (pairBasePoint a b) :=
  (FundamentalGroup.map (BasedVanKampen.ambientMap (rightRegion a b)) (rightBasePoint a b)).comp
    (rightLeafGroupEquiv a b hgap).symm.toMonoidHom

/-- The factor injection is exactly induced by the explicit geometric map. -/
theorem leftLeafInjection_map (a b : ℝ) (hgap : a + 1 / 2 < b) :
    leftLeafInjection a b hgap =
      FundamentalGroup.mapOfEq (leftLeafAmbientMap a b hgap) (leftLeafAmbient_basePoint a b hgap) := by
  have he := mapOfEq_comp (singleAboveBasePoint a) (leftBasePoint a b)
    (leftLeafClampMap a b hgap) (leftClamp_basePoint a b hgap) (pairBasePoint a b)
    (BasedVanKampen.ambientMap (leftRegion a b)) rfl
  rw [mapOfEq_rfl] at he
  exact he.symm
theorem rightLeafInjection_map (a b : ℝ) (hgap : a + 1 / 2 < b) :
    rightLeafInjection a b hgap =
      FundamentalGroup.mapOfEq (rightLeafAmbientMap a b hgap) (rightLeafAmbient_basePoint a b hgap) := by
  have he := mapOfEq_comp (singleAboveBasePoint b) (rightBasePoint a b)
    (rightLeafClampMap a b hgap) (rightClamp_basePoint a b hgap) (pairBasePoint a b)
    (BasedVanKampen.ambientMap (rightRegion a b)) rfl
  rw [mapOfEq_rfl] at he
  exact he.symm

/-- Actual leaf meridian paths, transported by the explicit continuous maps. -/
def pairLeftMeridianLoop (a b : ℝ) (hgap : a + 1 / 2 < b) :
    Path (pairBasePoint a b) (pairBasePoint a b) :=
  ((singleAboveMeridianLoop a).map (leftLeafAmbientMap a b hgap).continuous).cast
    (leftLeafAmbient_basePoint a b hgap).symm (leftLeafAmbient_basePoint a b hgap).symm
def pairRightMeridianLoop (a b : ℝ) (hgap : a + 1 / 2 < b) :
    Path (pairBasePoint a b) (pairBasePoint a b) :=
  ((singleAboveMeridianLoop b).map (rightLeafAmbientMap a b hgap).continuous).cast
    (rightLeafAmbient_basePoint a b hgap).symm (rightLeafAmbient_basePoint a b hgap).symm

def pairMeridianLoop (a b : ℝ) (hgap : a + 1 / 2 < b) (j : Fin 2) :
    Path (pairBasePoint a b) (pairBasePoint a b) :=
  ![pairLeftMeridianLoop a b hgap, pairRightMeridianLoop a b hgap] j

def pairMeridianClass (a b : ℝ) (hgap : a + 1 / 2 < b) (j : Fin 2) :
    FundamentalGroup (PairPlane a b) (pairBasePoint a b) :=
  FundamentalGroup.fromPath ⟦pairMeridianLoop a b hgap j⟧

theorem leftLeafInjection_meridian (a b : ℝ) (hgap : a + 1 / 2 < b) :
    leftLeafInjection a b hgap (singleAboveMeridianClass a) = pairMeridianClass a b hgap 0 := by
  rw [leftLeafInjection_map, FundamentalGroup.mapOfEq_apply]
  rfl
theorem rightLeafInjection_meridian (a b : ℝ) (hgap : a + 1 / 2 < b) :
    rightLeafInjection a b hgap (singleAboveMeridianClass b) = pairMeridianClass a b hgap 1 := by
  rw [rightLeafInjection_map, FundamentalGroup.mapOfEq_apply]
  rfl

/-- A genuine actual-space coproduct universal property, from based van Kampen. -/
theorem pairFactorsUniversal (a b : ℝ) (hgap : a + 1 / 2 < b) (G : Type) [Group G]
    (fA : FundamentalGroup (SinglePlane a) (singleAboveBasePoint a) →* G)
    (fB : FundamentalGroup (SinglePlane b) (singleAboveBasePoint b) →* G) :
    ∃! h : FundamentalGroup (PairPlane a b) (pairBasePoint a b) →* G,
      h.comp (leftLeafInjection a b hgap) = fA ∧ h.comp (rightLeafInjection a b hgap) = fB := by
  let : ContractibleSpace (MiddleRegion a b) := middleContractible a b hgap
  let : PathConnectedSpace (LeftRegion a b) := leftPathConnected a b hgap
  let : PathConnectedSpace (RightRegion a b) := rightPathConnected a b hgap
  let eL := leftLeafGroupEquiv a b hgap
  let eR := rightLeafGroupEquiv a b hgap
  let iL := FundamentalGroup.map (BasedVanKampen.ambientMap (leftRegion a b)) (leftBasePoint a b)
  let iR := FundamentalGroup.map (BasedVanKampen.ambientMap (rightRegion a b)) (rightBasePoint a b)
  have hf : (fA.comp eL.toMonoidHom).comp
      (FundamentalGroup.map (BasedVanKampen.leftMap (leftRegion a b) (rightRegion a b))
        (middleBasePoint a b)) =
      (fB.comp eR.toMonoidHom).comp
      (FundamentalGroup.map (BasedVanKampen.rightMap (leftRegion a b) (rightRegion a b))
        (middleBasePoint a b)) := by
    apply MonoidHom.ext
    intro p
    have hp : p = 1 := Subsingleton.elim _ _
    rw [hp, map_one, map_one]
  obtain ⟨h, ⟨hL, hR⟩, hu⟩ := BasedVanKampen.basedOpenCoverUniversal
    (leftRegion a b) (rightRegion a b) (pairBasePoint a b) (basePoint_mem_middle a b)
    (leftRegion_isOpen a b) (rightRegion_isOpen a b) (regions_cover a b hgap) G
    (fA.comp eL.toMonoidHom) (fB.comp eR.toMonoidHom) hf
  refine ⟨h, ⟨?_, ?_⟩, ?_⟩
  · apply MonoidHom.ext
    intro p
    have he := congrArg (fun f => f (eL.symm p)) hL
    change h (iL (eL.symm p)) = fA p
    change h (iL (eL.symm p)) = fA (eL (eL.symm p)) at he
    simpa only [MulEquiv.apply_symm_apply] using he
  · apply MonoidHom.ext
    intro p
    have he := congrArg (fun f => f (eR.symm p)) hR
    change h (iR (eR.symm p)) = fB p
    change h (iR (eR.symm p)) = fB (eR (eR.symm p)) at he
    simpa only [MulEquiv.apply_symm_apply] using he
  · intro k hk
    apply hu k
    constructor
    · apply MonoidHom.ext
      intro p
      have he := congrArg (fun f => f (eL p)) hk.1
      change k (iL p) = fA (eL p)
      change k (iL (eL.symm (eL p))) = fA (eL p) at he
      simpa only [MulEquiv.symm_apply_apply] using he
    · apply MonoidHom.ext
      intro p
      have he := congrArg (fun f => f (eR p)) hk.2
      change k (iR p) = fB (eR p)
      change k (iR (eR.symm (eR p))) = fB (eR p) at he
      simpa only [MulEquiv.symm_apply_apply] using he

/-- Two fully specified planar CCW meridians have the genuine generator
universal property for the actual two-point complement. -/
theorem pairMeridianUniversal (a b : ℝ) (hgap : a + 1 / 2 < b) (G : Type) [Group G] (g : Fin 2 → G) :
    ∃! h : FundamentalGroup (PairPlane a b) (pairBasePoint a b) →* G,
      ∀ j, h (pairMeridianClass a b hgap j) = g j := by
  obtain ⟨fA, hA, uA⟩ := singleMeridianUniversal a G (g 0)
  obtain ⟨fB, hB, uB⟩ := singleMeridianUniversal b G (g 1)
  obtain ⟨h, ⟨hL, hR⟩, hu⟩ := pairFactorsUniversal a b hgap G fA fB
  have hh : ∀ j, h (pairMeridianClass a b hgap j) = g j := by
    intro j
    fin_cases j
    · have he := congrArg (fun f => f (singleAboveMeridianClass a)) hL
      change h (leftLeafInjection a b hgap (singleAboveMeridianClass a)) = fA _ at he
      rw [leftLeafInjection_meridian, hA] at he
      exact he
    · have he := congrArg (fun f => f (singleAboveMeridianClass b)) hR
      change h (rightLeafInjection a b hgap (singleAboveMeridianClass b)) = fB _ at he
      rw [rightLeafInjection_meridian, hB] at he
      exact he
  refine ⟨h, hh, ?_⟩
  intro k hk
  apply hu k
  constructor
  · apply uA
    change k (leftLeafInjection a b hgap (singleAboveMeridianClass a)) = g 0
    rw [leftLeafInjection_meridian]
    exact hk 0
  · apply uB
    change k (rightLeafInjection a b hgap (singleAboveMeridianClass b)) = g 1
    rw [rightLeafInjection_meridian]
    exact hk 1


/-- The genuine small-circle path has the exact radius-quarter horizontal bounds. -/
theorem singlePositiveLoop_x_bounds (a : ℝ) (t : unitInterval) :
    a - meridianRadius ≤ (singlePositiveLoop a t).val 0 ∧
      (singlePositiveLoop a t).val 0 ≤ a + meridianRadius := by
  let z : Circle := CircleFundamentalGroup.positiveLoop t
  have hz : |(z : ℂ).re| ≤ 1 := by
    simpa only [Circle.norm_coe] using Complex.abs_re_le_norm (z : ℂ)
  rcases abs_le.mp hz with ⟨hlo, hhi⟩
  change a - meridianRadius ≤ (singleCircleMap a z).val 0 ∧
    (singleCircleMap a z).val 0 ≤ a + meridianRadius
  rw [singleCircleMap_val]
  simp only [Matrix.cons_val_zero]
  dsimp [meridianRadius]
  constructor <;> linarith

/-- Every point of the explicit access-circle-access loop is either left of
its radius-quarter edge or at the fixed height-one annex. -/
theorem singleMeridian_leftProperty (a c : ℝ) (hc : a + meridianRadius ≤ c) :
    ∀ t, (singleAboveMeridianLoop a t).val 0 ≤ c ∨
      (singleAboveMeridianLoop a t).val 1 = 1 := by
  let P : SinglePlane a → Prop := fun p => p.val 0 ≤ c ∨ p.val 1 = 1
  have hu : ∀ t, P (singleUpperWhisker a t) := by
    intro t
    exact Or.inr rfl
  have hd : ∀ t, P (singleDownWhisker a t) := by
    intro t
    exact Or.inl hc
  have ha : ∀ t, P (singleAccessWhisker a t) :=
    pathProperty_trans P (singleUpperWhisker a) (singleDownWhisker a) hu hd
  have hl : ∀ t, P (singlePositiveLoop a t) := by
    intro t
    exact Or.inl (le_trans (singlePositiveLoop_x_bounds a t).2 hc)
  exact pathProperty_trans P (singleAccessWhisker a)
    ((singlePositiveLoop a).trans (singleAccessWhisker a).symm) ha
    (pathProperty_trans P (singlePositiveLoop a) (singleAccessWhisker a).symm hl
      (pathProperty_symm P (singleAccessWhisker a) ha))

/-- The analogous exact right-side property. -/
theorem singleMeridian_rightProperty (a c : ℝ) (hc : c ≤ a - meridianRadius) :
    ∀ t, c ≤ (singleAboveMeridianLoop a t).val 0 ∨
      (singleAboveMeridianLoop a t).val 1 = 1 := by
  let P : SinglePlane a → Prop := fun p => c ≤ p.val 0 ∨ p.val 1 = 1
  have hu : ∀ t, P (singleUpperWhisker a t) := by
    intro t
    exact Or.inr rfl
  have hd : ∀ t, P (singleDownWhisker a t) := by
    intro t
    left
    change c ≤ a + meridianRadius
    dsimp [meridianRadius] at hc ⊢
    linarith
  have ha : ∀ t, P (singleAccessWhisker a t) :=
    pathProperty_trans P (singleUpperWhisker a) (singleDownWhisker a) hu hd
  have hl : ∀ t, P (singlePositiveLoop a t) := by
    intro t
    exact Or.inl (le_trans hc (singlePositiveLoop_x_bounds a t).1)
  exact pathProperty_trans P (singleAccessWhisker a)
    ((singlePositiveLoop a).trans (singleAccessWhisker a).symm) ha
    (pathProperty_trans P (singlePositiveLoop a) (singleAccessWhisker a).symm hl
      (pathProperty_symm P (singleAccessWhisker a) ha))

/-- The annex retraction fixes the original specified left meridian pointwise. -/
theorem pairLeftMeridianLoop_val (a b : ℝ) (hgap : a + 1 / 2 < b) (t : unitInterval) :
    (pairLeftMeridianLoop a b hgap t : Plane) = (singleAboveMeridianLoop a t : Plane) := by
  change leftBlend a b 1 (singleAboveMeridianLoop a t).val = (singleAboveMeridianLoop a t).val
  rcases singleMeridian_leftProperty a (cut a b) (le_of_lt (cut_bounds a b hgap).2.2.2.2.1) t with hx | hy
  · exact leftBlend_fixed_of_le a b 1 _ hx
  · ext k
    fin_cases k <;> simp [leftBlend, hy]

/-- The annex retraction fixes the original specified right meridian pointwise. -/
theorem pairRightMeridianLoop_val (a b : ℝ) (hgap : a + 1 / 2 < b) (t : unitInterval) :
    (pairRightMeridianLoop a b hgap t : Plane) = (singleAboveMeridianLoop b t : Plane) := by
  change rightBlend a b 1 (singleAboveMeridianLoop b t).val = (singleAboveMeridianLoop b t).val
  rcases singleMeridian_rightProperty b (cut a b) (le_of_lt (cut_bounds a b hgap).2.2.2.2.2) t with hx | hy
  · exact rightBlend_fixed_of_ge a b 1 _ hx
  · ext k
    fin_cases k <;> simp [rightBlend, hy]
end KnotHolonomy.Topology.FourPuncturedPlanePair



