import KnotHolonomy.Family.DoubleTwistSharpCapComponents
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Convex.Contractible

/-!
Actual height-buffer open covers of the frozen literal sharp cap factors.
The buffer is the distance to the actual compact sharp knot image. No based
universal property, free-group factor, or cut-generator word is an input.
-/
noncomputable section
open Set Function Topology
open scoped unitInterval
set_option maxHeartbeats 1800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Family.DoubleTwistSharpCapOpenCover
open SmoothTwistBox DoubleTwistLayout DoubleTwistComplementCover
open DoubleTwistCapCornerStraightening DoubleTwistSharpCapComponents

/-- Side0 and side1 are definitionally the frozen actual left/right sharp regions. -/
def capRegion (m : ℕ) (s : Fin 2) : Set (SharpComplement m) :=
  if s = 0 then leftSharpRegion m else rightSharpRegion m
abbrev CapFactor (m : ℕ) (s : Fin 2) := ↥(capRegion m s)

def xy (q : Space) : CapPlane := ![q 0, q 1]
def stack (w : CapPlane) (z : ℝ) : Space := ![w 0, w 1, z]

theorem xy_continuous : Continuous xy := by
  apply continuous_pi
  intro k
  fin_cases k <;> simp [xy] <;> fun_prop

theorem stack_continuous : Continuous (fun wz : CapPlane × ℝ => stack wz.1 wz.2) := by
  apply continuous_pi
  intro k
  fin_cases k <;> simp [stack] <;> fun_prop

theorem stack_xy (q : Space) : stack (xy q) (q 2) = q := by
  ext k
  fin_cases k <;> simp [stack, xy]

theorem xy_stack (w : CapPlane) (z : ℝ) : xy (stack w z) = w := by
  ext k
  fin_cases k <;> simp [stack, xy]

theorem sharpImage_nonempty (m : ℕ) : (sharpImage m).Nonempty :=
  ⟨sharpBaseline m 0, 0, ⟨le_rfl, (period_pos m).le⟩, rfl⟩

/-- Actual bounded buffer; its zero set is the literal planar knot image. -/
def heightBuffer (m : ℕ) (w : CapPlane) : ℝ :=
  min 1 (Metric.infDist (toSpatial w) (sharpImage m))

theorem heightBuffer_nonneg (m : ℕ) (w : CapPlane) : 0 ≤ heightBuffer m w :=
  le_min zero_le_one Metric.infDist_nonneg

theorem heightBuffer_le_one (m : ℕ) (w : CapPlane) : heightBuffer m w ≤ 1 := min_le_left _ _

theorem heightBuffer_continuous (m : ℕ) : Continuous (heightBuffer m) := by
  have hs : Continuous toSpatial := by
    apply continuous_pi
    intro k
    fin_cases k <;> simp [toSpatial] <;> fun_prop
  exact continuous_const.min ((Metric.continuous_infDist_pt (sharpImage m)).comp hs)

theorem heightBuffer_pos_iff (m : ℕ) (w : CapPlane) :
    0 < heightBuffer m w ↔ toSpatial w ∉ sharpImage m := by
  constructor
  · intro h
    exact (sharpImage_isClosed m).notMem_iff_infDist_pos (sharpImage_nonempty m) |>.mpr
      (lt_of_lt_of_le h (min_le_right _ _))
  · intro h
    exact lt_min zero_lt_one ((sharpImage_isClosed m).notMem_iff_infDist_pos (sharpImage_nonempty m) |>.mp h)

theorem heightBuffer_zero_iff (m : ℕ) (w : CapPlane) :
    heightBuffer m w = 0 ↔ toSpatial w ∈ sharpImage m := by
  constructor
  · intro hz
    by_contra hn
    have h := (heightBuffer_pos_iff m w).mpr hn
    linarith
  · intro h
    have hn : ¬ 0 < heightBuffer m w := fun hp => (heightBuffer_pos_iff m w).mp hp h
    linarith [heightBuffer_nonneg m w]

/-- Exact actual planarity criterion for any point over the cap plane. -/
theorem stack_mem_sharpImage_iff (m : ℕ) (w : CapPlane) (z : ℝ) :
    stack w z ∈ sharpImage m ↔ z = 0 ∧ toSpatial w ∈ sharpImage m := by
  constructor
  · intro h
    have hz : z = 0 := sharpImage_planar m _ h
    exact ⟨hz, by simpa [stack, toSpatial, hz] using h⟩
  · rintro ⟨rfl, h⟩
    exact h

theorem stack_not_mem_of_upper (m : ℕ) (w : CapPlane) (z : ℝ)
    (hz : -heightBuffer m w < z) : stack w z ∉ sharpImage m := by
  intro h
  obtain ⟨hz0, hw⟩ := (stack_mem_sharpImage_iff m w z).mp h
  have hh := (heightBuffer_zero_iff m w).mpr hw
  linarith

theorem stack_not_mem_of_lower (m : ℕ) (w : CapPlane) (z : ℝ)
    (hz : z < heightBuffer m w) : stack w z ∉ sharpImage m := by
  intro h
  obtain ⟨hz0, hw⟩ := (stack_mem_sharpImage_iff m w z).mp h
  have hh := (heightBuffer_zero_iff m w).mpr hw
  linarith

/-- The actual halfspace predicate in planar (x,y) coordinates. -/
def halfspace (m : ℕ) (s : Fin 2) (w : CapPlane) : Prop :=
  if s = 0 then w 0 < cutAxis m + 1 else cutAxis m - 1 < w 0

theorem capFactor_halfspace (m : ℕ) (s : Fin 2) (p : CapFactor m s) :
    halfspace m s (xy p.val.val) := by
  have hp := p.property
  by_cases hs : s = 0 <;>
    simpa [halfspace, capRegion, leftSharpRegion, rightSharpRegion, xy, hs] using hp

/-- Actual sharp-factor point with proved halfspace and actual knot avoidance. -/
def capPoint (m : ℕ) (s : Fin 2) (w : CapPlane) (z : ℝ)
    (hw : halfspace m s w) (hz : stack w z ∉ sharpImage m) : CapFactor m s :=
  ⟨⟨stack w z, hz⟩, by
    by_cases hs : s = 0 <;>
      simpa [halfspace, capRegion, leftSharpRegion, rightSharpRegion, stack, hs] using hw⟩

private theorem capCoordinates_continuous (m : ℕ) (s : Fin 2) :
    Continuous (fun p : CapFactor m s => p.val.val) :=
  continuous_subtype_val.comp continuous_subtype_val

/-- Literal height-buffer opens on the existing actual sharp factors. -/
def upperSet (m : ℕ) (s : Fin 2) : Set (CapFactor m s) :=
  {p | -heightBuffer m (xy p.val.val) < p.val.val 2}
def lowerSet (m : ℕ) (s : Fin 2) : Set (CapFactor m s) :=
  {p | p.val.val 2 < heightBuffer m (xy p.val.val)}

def leftUpperSet (m : ℕ) : Set (LeftSharpFactor m) := upperSet m 0
def leftLowerSet (m : ℕ) : Set (LeftSharpFactor m) := lowerSet m 0
def rightUpperSet (m : ℕ) : Set (RightSharpFactor m) := upperSet m 1
def rightLowerSet (m : ℕ) : Set (RightSharpFactor m) := lowerSet m 1

theorem upperSet_isOpen (m : ℕ) (s : Fin 2) : IsOpen (upperSet m s) :=
  isOpen_lt (((heightBuffer_continuous m).comp (xy_continuous.comp (capCoordinates_continuous m s))).neg)
    ((continuous_apply 2).comp (capCoordinates_continuous m s))

theorem lowerSet_isOpen (m : ℕ) (s : Fin 2) : IsOpen (lowerSet m s) :=
  isOpen_lt ((continuous_apply 2).comp (capCoordinates_continuous m s))
    ((heightBuffer_continuous m).comp (xy_continuous.comp (capCoordinates_continuous m s)))

/-- Actual upper/lower opens cover every actual factor point. -/
theorem upper_lower_cover (m : ℕ) (s : Fin 2) : upperSet m s ∪ lowerSet m s = univ := by
  apply eq_univ_of_forall
  intro p
  by_cases hu : -heightBuffer m (xy p.val.val) < p.val.val 2
  · exact Or.inl hu
  · right
    by_contra hl
    change ¬ p.val.val 2 < heightBuffer m (xy p.val.val) at hl
    have hh := heightBuffer_nonneg m (xy p.val.val)
    have hz0 : p.val.val 2 = 0 := by linarith
    have hh0 : heightBuffer m (xy p.val.val) = 0 := by linarith
    have hk := (heightBuffer_zero_iff m (xy p.val.val)).mp hh0
    have hstack := (stack_mem_sharpImage_iff m (xy p.val.val) (p.val.val 2)).mpr ⟨hz0, hk⟩
    rw [stack_xy] at hstack
    exact p.val.property hstack

def baseXY (m : ℕ) : CapPlane := ![cutAxis m, 0]

theorem baseXY_halfspace (m : ℕ) (s : Fin 2) : halfspace m s (baseXY m) := by
  by_cases hs : s = 0 <;> simp [halfspace, baseXY, hs]

/-- The actual common sharp-factor basepoint (c,0,1). -/
def basePoint (m : ℕ) (s : Fin 2) : CapFactor m s :=
  capPoint m s (baseXY m) 1 (baseXY_halfspace m s)
    (stack_not_mem_of_upper m _ 1 (by linarith [heightBuffer_nonneg m (baseXY m)]))

theorem basePoint_left (m : ℕ) : basePoint m 0 = leftSharpBasePoint m := by
  apply Subtype.ext
  apply Subtype.ext
  have h : (leftSharpBasePoint m).val.val = cutBaseSpace m := by
    change (sharpBasePoint m).val = cutBaseSpace m
    exact sharpBasePoint_coordinates m
  exact h.symm

theorem basePoint_right (m : ℕ) : basePoint m 1 = rightSharpBasePoint m := by
  apply Subtype.ext
  apply Subtype.ext
  have h : (rightSharpBasePoint m).val.val = cutBaseSpace m := by
    change (sharpBasePoint m).val = cutBaseSpace m
    exact sharpBasePoint_coordinates m
  exact h.symm

theorem basePoint_mem_upper (m : ℕ) (s : Fin 2) : basePoint m s ∈ upperSet m s := by
  change -heightBuffer m (baseXY m) < 1
  linarith [heightBuffer_nonneg m (baseXY m)]

/-- In particular the based point is not in the lower open or the intersection. -/
theorem basePoint_not_mem_lower (m : ℕ) (s : Fin 2) : basePoint m s ∉ lowerSet m s := by
  change ¬ (1 : ℝ) < heightBuffer m (baseXY m)
  linarith [heightBuffer_le_one m (baseXY m)]



/-- Height index0 is the actual upper open; index1 is the actual lower open. -/
def sectorSet (m : ℕ) (s e : Fin 2) : Set (CapFactor m s) :=
  if e = 0 then upperSet m s else lowerSet m s
abbrev Sector (m : ℕ) (s e : Fin 2) := ↥(sectorSet m s e)
def targetHeight (e : Fin 2) : ℝ := if e = 0 then 1 else -1
def sectorPredicate (m : ℕ) (e : Fin 2) (w : CapPlane) (z : ℝ) : Prop :=
  if e = 0 then -heightBuffer m w < z else z < heightBuffer m w

theorem sectorSet_isOpen (m : ℕ) (s e : Fin 2) : IsOpen (sectorSet m s e) := by
  by_cases he : e = 0 <;> simp only [sectorSet, he, ite_true, ite_false]
  · exact upperSet_isOpen m s
  · exact lowerSet_isOpen m s

theorem targetHeight_safe (m : ℕ) (e : Fin 2) (w : CapPlane) :
    sectorPredicate m e w (targetHeight e) := by
  have hh := heightBuffer_nonneg m w
  by_cases he : e = 0 <;> simp only [sectorPredicate, targetHeight, he, ite_true, ite_false] <;> linarith

private theorem blend_lt (t : unitInterval) {x a b : ℝ} (hx : x < b) (ha : a < b) :
    blend t x a < b := by
  simpa [blend, smul_eq_mul] using
    (convex_Iio (𝕜 := ℝ) b) hx ha (by linarith [t.property.2]) t.property.1 (by ring)
private theorem blend_gt (t : unitInterval) {x a b : ℝ} (hx : b < x) (ha : b < a) :
    b < blend t x a := by
  simpa [blend, smul_eq_mul] using
    (convex_Ioi (𝕜 := ℝ) b) hx ha (by linarith [t.property.2]) t.property.1 (by ring)

theorem sectorPredicate_blend (m : ℕ) (e : Fin 2) (t : unitInterval)
    (w : CapPlane) (z : ℝ) (hz : sectorPredicate m e w z) :
    sectorPredicate m e w (blend t z (targetHeight e)) := by
  have ha := targetHeight_safe m e w
  by_cases he : e = 0 <;> simp only [sectorPredicate, he, ite_true, ite_false] at *
  · exact blend_gt t hz ha
  · exact blend_lt t hz ha

theorem stack_not_mem_of_sector (m : ℕ) (e : Fin 2) (w : CapPlane) (z : ℝ)
    (hz : sectorPredicate m e w z) : stack w z ∉ sharpImage m := by
  by_cases he : e = 0
  · exact stack_not_mem_of_upper m w z (by simpa [sectorPredicate, he] using hz)
  · exact stack_not_mem_of_lower m w z (by simpa [sectorPredicate, he] using hz)

def sectorPoint (m : ℕ) (s e : Fin 2) (w : CapPlane) (z : ℝ)
    (hw : halfspace m s w) (hz : sectorPredicate m e w z) : Sector m s e :=
  ⟨capPoint m s w z hw (stack_not_mem_of_sector m e w z hz), by
    by_cases he : e = 0
    · simp only [sectorSet, he, ite_true]
      change -heightBuffer m (xy (stack w z)) < z
      rw [xy_stack]
      simpa [sectorPredicate, he] using hz
    · simp only [sectorSet, he, ite_false]
      change z < heightBuffer m (xy (stack w z))
      rw [xy_stack]
      simpa [sectorPredicate, he] using hz⟩

private theorem sectorCoordinates_continuous (m : ℕ) (s e : Fin 2) :
    Continuous (fun p : Sector m s e => p.val.val.val) :=
  (capCoordinates_continuous m s).comp continuous_subtype_val

theorem sectorPoint_predicate (m : ℕ) (s e : Fin 2) (p : Sector m s e) :
    sectorPredicate m e (xy p.val.val.val) (p.val.val.val 2) := by
  by_cases he : e = 0 <;>
    simpa [sectorSet, upperSet, lowerSet, sectorPredicate, he] using p.property

/-- Actual vertical interpolation, remaining inside its chosen open at every time. -/
def verticalStep (m : ℕ) (s e : Fin 2) (t : unitInterval) (p : Sector m s e) : Sector m s e :=
  sectorPoint m s e (xy p.val.val.val) (blend t (p.val.val.val 2) (targetHeight e))
    (capFactor_halfspace m s p.val) (sectorPredicate_blend m e t _ _ (sectorPoint_predicate m s e p))

theorem verticalStep_continuous (m : ℕ) (s e : Fin 2) :
    Continuous (fun tp : unitInterval × Sector m s e => verticalStep m s e tp.1 tp.2) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  have hq : Continuous (fun tp : unitInterval × Sector m s e => tp.2.val.val.val) := (sectorCoordinates_continuous m s e).comp continuous_snd
  have ht : Continuous (fun tp : unitInterval × Sector m s e => (tp.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  apply continuous_pi
  intro k
  fin_cases k
  · change Continuous (fun tp : unitInterval × Sector m s e => tp.2.val.val.val 0)
    exact (continuous_apply 0).comp hq
  · change Continuous (fun tp : unitInterval × Sector m s e => tp.2.val.val.val 1)
    exact (continuous_apply 1).comp hq
  · exact (continuous_const.sub ht).mul ((continuous_apply 2).comp hq) |>.add (ht.mul continuous_const)

def sheetBlend (m : ℕ) (t : unitInterval) (w : CapPlane) : CapPlane :=
  fun k => blend t (w k) (baseXY m k)

theorem sheetBlend_halfspace (m : ℕ) (s : Fin 2) (t : unitInterval) (w : CapPlane)
    (hw : halfspace m s w) : halfspace m s (sheetBlend m t w) := by
  have ha := baseXY_halfspace m s
  by_cases hs : s = 0 <;> simp only [halfspace, hs, ite_true, ite_false, sheetBlend] at *
  · exact blend_lt t hw ha
  · exact blend_gt t hw ha

/-- Horizontal interpolation in the safe literal height±1 sheet. -/
def sheetStep (m : ℕ) (s e : Fin 2) (t : unitInterval) (p : Sector m s e) : Sector m s e :=
  sectorPoint m s e (sheetBlend m t (xy p.val.val.val)) (targetHeight e)
    (sheetBlend_halfspace m s t _ (capFactor_halfspace m s p.val)) (targetHeight_safe m e _)

theorem sheetStep_continuous (m : ℕ) (s e : Fin 2) :
    Continuous (fun tp : unitInterval × Sector m s e => sheetStep m s e tp.1 tp.2) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  have hq : Continuous (fun tp : unitInterval × Sector m s e => tp.2.val.val.val) := (sectorCoordinates_continuous m s e).comp continuous_snd
  have ht : Continuous (fun tp : unitInterval × Sector m s e => (tp.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  apply continuous_pi
  intro k
  fin_cases k
  · exact (continuous_const.sub ht).mul ((continuous_apply 0).comp hq) |>.add (ht.mul continuous_const)
  · exact (continuous_const.sub ht).mul ((continuous_apply 1).comp hq) |>.add (ht.mul continuous_const)
  · exact continuous_const

def sectorAnchor (m : ℕ) (s e : Fin 2) : Sector m s e :=
  sectorPoint m s e (baseXY m) (targetHeight e) (baseXY_halfspace m s) (targetHeight_safe m e _)

def verticalProjection (m : ℕ) (s e : Fin 2) : C(Sector m s e, Sector m s e) :=
  ⟨verticalStep m s e 1, (verticalStep_continuous m s e).comp (continuous_const.prodMk continuous_id)⟩

def verticalHomotopy (m : ℕ) (s e : Fin 2) :
    (ContinuousMap.id (Sector m s e)).Homotopy (verticalProjection m s e) where
  toFun tp := verticalStep m s e tp.1 tp.2
  continuous_toFun := verticalStep_continuous m s e
  map_zero_left p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    simpa [verticalStep, sectorPoint, capPoint, blend] using stack_xy p.val.val.val
  map_one_left p := rfl

def sheetHomotopy (m : ℕ) (s e : Fin 2) :
    (verticalProjection m s e).Homotopy (ContinuousMap.const _ (sectorAnchor m s e)) where
  toFun tp := sheetStep m s e tp.1 tp.2
  continuous_toFun := sheetStep_continuous m s e
  map_zero_left p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    ext k
    fin_cases k <;> simp [sheetStep, sheetBlend, verticalProjection, verticalStep, sectorPoint, capPoint, stack, xy, blend]
  map_one_left p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    ext k
    fin_cases k <;> simp [sheetStep, sheetBlend, sectorAnchor, sectorPoint, capPoint, stack, blend]

/-- Two actual stages contract each actual sharp-factor open, with no space classification input. -/
def sectorContraction (m : ℕ) (s e : Fin 2) :
    (ContinuousMap.id (Sector m s e)).Homotopy (ContinuousMap.const _ (sectorAnchor m s e)) :=
  (verticalHomotopy m s e).trans (sheetHomotopy m s e)

instance sector_contractible (m : ℕ) (s e : Fin 2) : ContractibleSpace (Sector m s e) :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨sectorAnchor m s e, ⟨sectorContraction m s e⟩⟩

theorem sectorAnchor_upper (m : ℕ) (s : Fin 2) : (sectorAnchor m s 0).val = basePoint m s := rfl



/-- The existing frozen actual cap-plane complement, with its literal side. -/
def planeComplementSet (m : ℕ) (s : Fin 2) : Set CapPlane :=
  if s = 0 then leftCapComplementSet m else rightCapComplementSet m
abbrev PlaneComplement (m : ℕ) (s : Fin 2) := ↥(planeComplementSet m s)

theorem planeComplement_mem_iff (m : ℕ) (s : Fin 2) (w : CapPlane) :
    w ∈ planeComplementSet m s ↔ halfspace m s w ∧ toSpatial w ∉ sharpImage m := by
  by_cases hs : s = 0
  · simp only [planeComplementSet, halfspace, hs, ite_true, leftCapComplementSet, mem_ofPred_eq, cutAxis]
    rw [show width m + 2 + 1 = width m + 3 by ring]
  · simp only [planeComplementSet, halfspace, hs, ite_false, rightCapComplementSet, mem_ofPred_eq, cutAxis]
    rw [show width m + 2 - 1 = width m + 1 by ring]

abbrev VerticalInterval := ↥(Ioo (-1 : ℝ) 1)
def verticalZero : VerticalInterval := ⟨0, by norm_num⟩
abbrev Intersection (m : ℕ) (s : Fin 2) := ↥(upperSet m s ∩ lowerSet m s)

theorem intersection_height_pos (m : ℕ) (s : Fin 2) (p : Intersection m s) :
    0 < heightBuffer m (xy p.val.val.val) := by
  have hu : -heightBuffer m (xy p.val.val.val) < p.val.val.val 2 := p.property.1
  have hl : p.val.val.val 2 < heightBuffer m (xy p.val.val.val) := p.property.2
  linarith

def intersectionPlane (m : ℕ) (s : Fin 2) (p : Intersection m s) : PlaneComplement m s :=
  ⟨xy p.val.val.val, (planeComplement_mem_iff m s _).mpr
    ⟨capFactor_halfspace m s p.val, (heightBuffer_pos_iff m _).mp (intersection_height_pos m s p)⟩⟩

def intersectionRatio (m : ℕ) (s : Fin 2) (p : Intersection m s) : VerticalInterval :=
  ⟨p.val.val.val 2 / heightBuffer m (xy p.val.val.val), by
    have hp := intersection_height_pos m s p
    constructor
    · apply (lt_div_iff₀ hp).mpr
      simpa only [upperSet, mem_ofPred_eq, neg_one_mul] using p.property.1
    · apply (div_lt_iff₀ hp).mpr
      simpa only [lowerSet, mem_ofPred_eq, one_mul] using p.property.2⟩

def productPoint (m : ℕ) (s : Fin 2) (v : PlaneComplement m s × VerticalInterval) : Intersection m s :=
  ⟨capPoint m s v.1.val (heightBuffer m v.1.val * v.2.val)
    ((planeComplement_mem_iff m s _).mp v.1.property).1 (by
      intro hk
      exact ((planeComplement_mem_iff m s _).mp v.1.property).2
        ((stack_mem_sharpImage_iff m _ _).mp hk).2), by
    have hp := (heightBuffer_pos_iff m v.1.val).mpr ((planeComplement_mem_iff m s _).mp v.1.property).2
    constructor
    · change -heightBuffer m (xy (stack v.1.val _)) < heightBuffer m v.1.val * v.2.val
      rw [xy_stack]
      simpa using mul_lt_mul_of_pos_left v.2.property.1 hp
    · change heightBuffer m v.1.val * v.2.val < heightBuffer m (xy (stack v.1.val _))
      rw [xy_stack]
      simpa using mul_lt_mul_of_pos_left v.2.property.2 hp⟩

/-- Actual product homeomorphism; the forward height is divided by actual positive distance buffer. -/
def intersectionProduct (m : ℕ) (s : Fin 2) :
    Intersection m s ≃ₜ PlaneComplement m s × VerticalInterval where
  toFun p := (intersectionPlane m s p, intersectionRatio m s p)
  invFun := productPoint m s
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    change stack (xy p.val.val.val)
      (heightBuffer m (xy p.val.val.val) * (p.val.val.val 2 / heightBuffer m (xy p.val.val.val))) = p.val.val.val
    have hp := intersection_height_pos m s p
    rw [mul_div_cancel₀ _ hp.ne']
    exact stack_xy _
  right_inv v := by
    apply Prod.ext
    · apply Subtype.ext
      exact xy_stack v.1.val (heightBuffer m v.1.val * v.2.val)
    · apply Subtype.ext
      change (heightBuffer m v.1.val * v.2.val) / heightBuffer m (xy (stack v.1.val _)) = v.2.val
      rw [xy_stack]
      have hp := (heightBuffer_pos_iff m v.1.val).mpr ((planeComplement_mem_iff m s _).mp v.1.property).2
      exact mul_div_cancel_left₀ _ hp.ne'
  continuous_toFun := by
    have hq : Continuous (fun p : Intersection m s => p.val.val.val) :=
      (capCoordinates_continuous m s).comp continuous_subtype_val
    have hw := xy_continuous.comp hq
    exact (hw.subtype_mk _).prodMk
      ((((continuous_apply 2).comp hq).div ((heightBuffer_continuous m).comp hw)
        (fun p => (intersection_height_pos m s p).ne')).subtype_mk _)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have hw : Continuous (fun v : PlaneComplement m s × VerticalInterval => v.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have ht : Continuous (fun v : PlaneComplement m s × VerticalInterval => v.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact stack_continuous.comp (hw.prodMk (((heightBuffer_continuous m).comp hw).mul ht))

theorem intersectionProduct_first (m : ℕ) (s : Fin 2) (p : Intersection m s) :
    (intersectionProduct m s p).1.val = xy p.val.val.val := rfl

theorem intersectionProduct_second (m : ℕ) (s : Fin 2) (p : Intersection m s) :
    (intersectionProduct m s p).2.val = p.val.val.val 2 / heightBuffer m (xy p.val.val.val) := rfl


/-- Literal component labels of the actual cap-plane complement. -/
def planeComponent (m : ℕ) (s : Fin 2) (j : Fin 3) : Set (PlaneComplement m s) :=
  {p | p.val ∈ if s = 0 then leftComponentRegion m j else rightComponentRegion m j}

instance planeComponent_contractible (m : ℕ) (s : Fin 2) (j : Fin 3) :
    ContractibleSpace ↥(planeComponent m s j) := by
  fin_cases s
  · exact leftComponentIn_contractible m j
  · exact rightComponentIn_contractible m j

theorem planeComponent_isClopen (m : ℕ) (s : Fin 2) (j : Fin 3) :
    IsClopen (planeComponent m s j) := by
  fin_cases s
  · exact leftComponentIn_isClopen m j
  · exact rightComponentIn_isClopen m j

theorem planeComponent_unique (m : ℕ) (s : Fin 2) (p : PlaneComplement m s) :
    ∃! j : Fin 3, p ∈ planeComponent m s j := by
  fin_cases s
  · exact leftCap_unique_component m p
  · exact rightCap_unique_component m p

/-- Literal anchors from the proved actual planar components, without any choice. -/
def planeAnchor (m : ℕ) (s : Fin 2) (j : Fin 3) : PlaneComplement m s :=
  if hs : s = 0 then
    ⟨leftAnchorPoint j, by
      simp only [planeComplementSet, hs, ite_true]
      exact (leftCapAnchor m j).property⟩
  else
    ⟨rightAnchorPoint m j, by
      simp only [planeComplementSet, hs, ite_false]
      exact (rightCapAnchor m j).property⟩

theorem planeAnchor_mem (m : ℕ) (s : Fin 2) (j : Fin 3) :
    planeAnchor m s j ∈ planeComponent m s j := by
  by_cases hs : s = 0
  · simpa [planeAnchor, planeComponent, hs] using leftAnchorPoint_mem m j
  · simpa [planeAnchor, planeComponent, hs] using rightAnchorPoint_mem m j

/-- The actual three-component partition of the actual 3D intersection. -/
def intersectionComponent (m : ℕ) (s : Fin 2) (j : Fin 3) : Set (Intersection m s) :=
  {p | (intersectionProduct m s p).1 ∈ planeComponent m s j}

private def productComponentHomeomorph (m : ℕ) (s : Fin 2) (j : Fin 3) :
    ↥({v : PlaneComplement m s × VerticalInterval | v.1 ∈ planeComponent m s j}) ≃ₜ
      ↥(planeComponent m s j) × VerticalInterval where
  toFun p := (⟨p.val.1, p.property⟩, p.val.2)
  invFun v := ⟨(v.1.val, v.2), v.1.property⟩
  left_inv _p := rfl
  right_inv _v := rfl
  continuous_toFun := (continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd
  continuous_invFun := ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _

/-- Each actual intersection component is the corresponding actual plane component×interval. -/
def intersectionComponentProduct (m : ℕ) (s : Fin 2) (j : Fin 3) :
    ↥(intersectionComponent m s j) ≃ₜ ↥(planeComponent m s j) × VerticalInterval :=
  ((intersectionProduct m s).subtype (fun _ => Iff.rfl)).trans (productComponentHomeomorph m s j)

instance verticalInterval_contractible : ContractibleSpace VerticalInterval :=
  (convex_Ioo (𝕜 := ℝ) (-1 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩

instance intersectionComponent_contractible (m : ℕ) (s : Fin 2) (j : Fin 3) :
    ContractibleSpace ↥(intersectionComponent m s j) :=
  (intersectionComponentProduct m s j).contractibleSpace

theorem intersectionComponent_isClopen (m : ℕ) (s : Fin 2) (j : Fin 3) :
    IsClopen (intersectionComponent m s j) :=
  (planeComponent_isClopen m s j).preimage (continuous_fst.comp (intersectionProduct m s).continuous)

theorem intersectionComponent_unique (m : ℕ) (s : Fin 2) (p : Intersection m s) :
    ∃! j : Fin 3, p ∈ intersectionComponent m s j :=
  planeComponent_unique m s (intersectionProduct m s p).1

/-- Literal 3D anchors with height0, one in each actual intersection component. -/
def intersectionAnchor (m : ℕ) (s : Fin 2) (j : Fin 3) : Intersection m s :=
  productPoint m s (planeAnchor m s j, verticalZero)

theorem intersectionAnchor_mem (m : ℕ) (s : Fin 2) (j : Fin 3) :
    intersectionAnchor m s j ∈ intersectionComponent m s j := by
  change ((intersectionProduct m s) ((intersectionProduct m s).symm
    (planeAnchor m s j, verticalZero))).1 ∈ planeComponent m s j
  rw [Homeomorph.apply_symm_apply]
  exact planeAnchor_mem m s j

theorem intersectionAnchor_coordinates (m : ℕ) (s : Fin 2) (j : Fin 3) :
    (intersectionAnchor m s j).val.val.val = toSpatial (planeAnchor m s j).val := by
  change stack _ (heightBuffer m _ * 0) = toSpatial _
  simp [stack, toSpatial]

/-- Exactly the maximal connected components, not merely a partition into subsets. -/
theorem intersection_connectedComponent_anchor (m : ℕ) (s : Fin 2) (j : Fin 3) :
    connectedComponent (intersectionAnchor m s j) = intersectionComponent m s j := by
  apply Subset.antisymm
  · exact (intersectionComponent_isClopen m s j).connectedComponent_subset (intersectionAnchor_mem m s j)
  · have hc : IsPreconnected (intersectionComponent m s j) :=
      isPreconnected_iff_preconnectedSpace.mpr inferInstance
    exact hc.subset_connectedComponent (intersectionAnchor_mem m s j)

def intervalShrink (t : unitInterval) (u : VerticalInterval) : VerticalInterval :=
  ⟨blend t u.val 0, ⟨blend_gt t u.property.1 (by norm_num), blend_lt t u.property.2 (by norm_num)⟩⟩

theorem intervalShrink_continuous :
    Continuous (fun tu : unitInterval × VerticalInterval => intervalShrink tu.1 tu.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun tu : unitInterval × VerticalInterval => (1 - (tu.1 : ℝ)) * tu.2.val + (tu.1 : ℝ) * 0)
  fun_prop

@[simp] theorem intervalShrink_zero (u : VerticalInterval) : intervalShrink 0 u = u := by
  apply Subtype.ext
  simp [intervalShrink, blend]
@[simp] theorem intervalShrink_one (u : VerticalInterval) : intervalShrink 1 u = verticalZero := by
  apply Subtype.ext
  simp [intervalShrink, blend, verticalZero]
@[simp] theorem intervalShrink_fixed (t : unitInterval) : intervalShrink t verticalZero = verticalZero := by
  apply Subtype.ext
  simp [intervalShrink, blend, verticalZero]

/-- Actual cut-to-height0 section of the full intersection. -/
def zeroSection (m : ℕ) (s : Fin 2) (w : PlaneComplement m s) : Intersection m s :=
  (intersectionProduct m s).symm (w, verticalZero)

def zeroProjection (m : ℕ) (s : Fin 2) : C(Intersection m s, Intersection m s) :=
  ⟨fun p => zeroSection m s (intersectionProduct m s p).1,
    (intersectionProduct m s).symm.continuous.comp
      ((continuous_fst.comp (intersectionProduct m s).continuous).prodMk continuous_const)⟩

/-- Actual all-time z→0 deformation within the intersection. -/
def intersectionFlatten (m : ℕ) (s : Fin 2) :
    (ContinuousMap.id (Intersection m s)).Homotopy (zeroProjection m s) where
  toFun tp := (intersectionProduct m s).symm
    ((intersectionProduct m s tp.2).1, intervalShrink tp.1 (intersectionProduct m s tp.2).2)
  continuous_toFun := by
    have he : Continuous (fun tp : unitInterval × Intersection m s => intersectionProduct m s tp.2) :=
      (intersectionProduct m s).continuous.comp continuous_snd
    exact (intersectionProduct m s).symm.continuous.comp
      (he.fst.prodMk (intervalShrink_continuous.comp (continuous_fst.prodMk he.snd)))
  map_zero_left p := by
    simp only [intervalShrink_zero]
    exact (intersectionProduct m s).symm_apply_apply p
  map_one_left p := by
    simp only [intervalShrink_one]
    rfl

theorem intersectionFlatten_fixed (m : ℕ) (s : Fin 2) (t : unitInterval) (w : PlaneComplement m s) :
    intersectionFlatten m s (t, zeroSection m s w) = zeroSection m s w := by
  change (intersectionProduct m s).symm
    (((intersectionProduct m s) ((intersectionProduct m s).symm (w, verticalZero))).1,
      intervalShrink t (((intersectionProduct m s) ((intersectionProduct m s).symm (w, verticalZero))).2)) = _
  rw [Homeomorph.apply_symm_apply, intervalShrink_fixed]
  rfl

/-- Left exterior index2 and right inner index0, with no implicit component order. -/
def masterIndex (s : Fin 2) : Fin 3 := if s = 0 then 2 else 0

def anchorInSector (m : ℕ) (s e : Fin 2) (j : Fin 3) : Sector m s e :=
  ⟨(intersectionAnchor m s j).val, by
    by_cases he : e = 0
    · simpa [sectorSet, he] using (intersectionAnchor m s j).property.1
    · simpa [sectorSet, he] using (intersectionAnchor m s j).property.2⟩

/-- A literal path obtained by evaluating the proved actual contraction. -/
def contractionPath (m : ℕ) (s e : Fin 2) (p : Sector m s e) : Path p (sectorAnchor m s e) :=
  (sectorContraction m s e).evalAt p

/-- The explicit upper whisker starts at actual b=(c,0,1). -/
def upperWhisker (m : ℕ) (s : Fin 2) (j : Fin 3) :
    Path (basePoint m s) (intersectionAnchor m s j).val :=
  ((contractionPath m s 0 (anchorInSector m s 0 j)).symm).map continuous_subtype_val

/-- Explicit lower path connects anchor j to the chosen literal master anchor. -/
def lowerConnector (m : ℕ) (s : Fin 2) (j : Fin 3) :
    Path (intersectionAnchor m s j).val (intersectionAnchor m s (masterIndex s)).val :=
  ((contractionPath m s 1 (anchorInSector m s 1 j)).trans
    (contractionPath m s 1 (anchorInSector m s 1 (masterIndex s))).symm).map continuous_subtype_val

/-- Chronological upper-whisker, lower-connector, reversed master-whisker loop. -/
def componentLoop (m : ℕ) (s : Fin 2) (j : Fin 3) : Path (basePoint m s) (basePoint m s) :=
  (upperWhisker m s j).trans ((lowerConnector m s j).trans (upperWhisker m s (masterIndex s)).symm)




/-- Both contraction stages fix their literal height±1 anchor for all times. -/
theorem verticalStep_anchor (m : ℕ) (s e : Fin 2) (t : unitInterval) :
    verticalStep m s e t (sectorAnchor m s e) = sectorAnchor m s e := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  ext k
  fin_cases k <;> simp [verticalStep, sectorAnchor, sectorPoint, capPoint, stack, xy, baseXY, blend]
  all_goals ring

theorem sheetStep_anchor (m : ℕ) (s e : Fin 2) (t : unitInterval) :
    sheetStep m s e t (sectorAnchor m s e) = sectorAnchor m s e := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  ext k
  fin_cases k <;> simp [sheetStep, sheetBlend, sectorAnchor, sectorPoint, capPoint, stack, xy, baseXY, blend]
  all_goals ring

theorem sectorContraction_anchor (m : ℕ) (s e : Fin 2) (t : unitInterval) :
    sectorContraction m s e (t, sectorAnchor m s e) = sectorAnchor m s e := by
  rw [sectorContraction, ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · change verticalStep m s e _ (sectorAnchor m s e) = sectorAnchor m s e
    exact verticalStep_anchor m s e _
  · change sheetStep m s e _ (sectorAnchor m s e) = sectorAnchor m s e
    exact sheetStep_anchor m s e _
instance upper_contractible (m : ℕ) (s : Fin 2) : ContractibleSpace ↥(upperSet m s) :=
  sector_contractible m s 0
instance lower_contractible (m : ℕ) (s : Fin 2) : ContractibleSpace ↥(lowerSet m s) :=
  sector_contractible m s 1

theorem upperWhisker_mem (m : ℕ) (s : Fin 2) (j : Fin 3) (t : unitInterval) :
    upperWhisker m s j t ∈ upperSet m s :=
  ((contractionPath m s 0 (anchorInSector m s 0 j)).symm t).property

theorem lowerConnector_mem (m : ℕ) (s : Fin 2) (j : Fin 3) (t : unitInterval) :
    lowerConnector m s j t ∈ lowerSet m s :=
  (((contractionPath m s 1 (anchorInSector m s 1 j)).trans
    (contractionPath m s 1 (anchorInSector m s 1 (masterIndex s))).symm) t).property

/-- The actual master connector cancels as a path homotopy, without a group presentation. -/
theorem lowerConnector_master_null (m : ℕ) (s : Fin 2) :
    (lowerConnector m s (masterIndex s)).Homotopic
      (Path.refl (intersectionAnchor m s (masterIndex s)).val) := by
  exact (Path.Homotopic.trans_symm (contractionPath m s 1 (anchorInSector m s 1 (masterIndex s)))).map
    ⟨Subtype.val, continuous_subtype_val⟩

/-- The actual master loop is nullhomotopic with its original factor basepoint fixed. -/
theorem componentLoop_master_null (m : ℕ) (s : Fin 2) :
    (componentLoop m s (masterIndex s)).Homotopic (Path.refl (basePoint m s)) := by
  let u := upperWhisker m s (masterIndex s)
  have hc := lowerConnector_master_null m s
  exact ((Path.Homotopic.refl u).hcomp (hc.hcomp (Path.Homotopic.refl u.symm))).trans
    (((Path.Homotopic.refl u).hcomp (Path.Homotopic.refl_trans u.symm)).trans
      (Path.Homotopic.trans_symm u))

end KnotHolonomy.Family.DoubleTwistSharpCapOpenCover

