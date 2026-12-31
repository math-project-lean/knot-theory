import KnotHolonomy.Family.TwistCancellationMotion
import KnotHolonomy.Family.DoubleTwistComplementCover
import KnotHolonomy.Topology.FourPuncturedPlaneFree

/-! Actual untwist maps for the original full-phase tangles. K is normalized
at its initial endpoint; L is normalized at its completed endpoint. The cut
retains its actual annular rotation. This file does not classify either cap
complement or assume a factor presentation. -/

noncomputable section
open Set Function
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace KnotHolonomy.Family.DoubleTwistOriginalUntwist

open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistEmbedding
open DoubleTwistComplementCover
open TwistCancellationMotion (rotate radiusSquared rotate_axial rotate_zero
  radiusSquared_rotate rotate_neg_rotate rotate_joint_smooth)
open DoubleTwistOverlapRetraction (Plane PuncturedPlane planeBasePoint)
open KnotHolonomy.Topology.FourPuncturedPlane
open KnotHolonomy.Topology.FourPuncturedPlaneBasedMaps

/-- The original completed phase magnitude, with the natural-turn convention. -/
def fullTurn (m : ℕ) : ℝ := (m : ℝ) * (2 * Real.pi)

theorem fullPhase_initial (m : ℕ) (s : ℝ) (hs : s ≤ 0) : fullPhase m s = 0 :=
  pairPhase_left_collar m (-1) (-1) hs

theorem fullPhase_completed (m : ℕ) (s : ℝ) (hs : 2 * (m : ℝ) ≤ s) :
    fullPhase m s = -fullTurn m := by
  rw [fullPhase, pairPhase_right_collar m (-1) (-1) hs]
  dsimp [fullTurn]
  ring

@[simp] theorem rotate_fullTurn (m : ℕ) (p : Space) : rotate (fullTurn m) p = p := by
  have hs : Real.sin (fullTurn m) = 0 := by
    simpa only [fullTurn, zero_add, Real.sin_zero] using Real.sin_add_nat_mul_two_pi 0 m
  have hc : Real.cos (fullTurn m) = 1 := Real.cos_nat_mul_two_pi m
  ext j
  fin_cases j <;> simp [rotate, hc, hs]

@[simp] theorem rotate_neg_fullTurn (m : ℕ) (p : Space) : rotate (-fullTurn m) p = p := by
  have he := rotate_neg_rotate (fullTurn m) p
  simpa only [rotate_fullTurn] using he

/-- Inner radius two and outer radius five-halves leave the other K connectors
outside while fixing all original inner quarter-circle access paths. -/
def kRadialCutoff (r : ℝ) : ℝ := 1 - Real.smoothTransition ((r - 4) / (9 / 4))
/-- The L basepoint has centered squared radius five and is outside this cutoff. -/
def lRadialCutoff (r : ℝ) : ℝ := 1 - Real.smoothTransition ((r - 9 / 4) / (7 / 4))

theorem kRadialCutoff_continuous : Continuous kRadialCutoff := by
  unfold kRadialCutoff
  fun_prop

theorem lRadialCutoff_continuous : Continuous lRadialCutoff := by
  unfold lRadialCutoff
  fun_prop

theorem kRadialCutoff_one (r : ℝ) (hr : r ≤ 4) : kRadialCutoff r = 1 := by
  rw [kRadialCutoff, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem kRadialCutoff_zero (r : ℝ) (hr : 25 / 4 ≤ r) : kRadialCutoff r = 0 := by
  rw [kRadialCutoff, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem lRadialCutoff_one (r : ℝ) (hr : r ≤ 9 / 4) : lRadialCutoff r = 1 := by
  rw [lRadialCutoff, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem lRadialCutoff_zero (r : ℝ) (hr : 4 ≤ r) : lRadialCutoff r = 0 := by
  rw [lRadialCutoff, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- Generic actual fibre rotation with radius-invariant continuous angle. -/
def fiberForward (α : C(ℝ × ℝ, ℝ)) (p : Space) : Space :=
  rotate (α (p 0, radiusSquared p)) p

def fiberInverse (α : C(ℝ × ℝ, ℝ)) (p : Space) : Space :=
  rotate (-α (p 0, radiusSquared p)) p

theorem fiber_inverse_forward (α : C(ℝ × ℝ, ℝ)) (p : Space) :
    fiberInverse α (fiberForward α p) = p := by
  simp only [fiberInverse, fiberForward, rotate_axial, radiusSquared_rotate]
  exact rotate_neg_rotate _ _

theorem fiber_forward_inverse (α : C(ℝ × ℝ, ℝ)) (p : Space) :
    fiberForward α (fiberInverse α p) = p := by
  simp only [fiberInverse, fiberForward, rotate_axial, radiusSquared_rotate]
  simpa only [neg_neg] using rotate_neg_rotate (-α (p 0, radiusSquared p)) p

theorem radiusSquared_continuous : Continuous radiusSquared := by
  unfold radiusSquared
  fun_prop

theorem fiberForward_continuous (α : C(ℝ × ℝ, ℝ)) : Continuous (fiberForward α) :=
  rotate_joint_smooth.continuous.comp
    ((α.continuous.comp ((continuous_apply 0).prodMk radiusSquared_continuous)).prodMk continuous_id)

theorem fiberInverse_continuous (α : C(ℝ × ℝ, ℝ)) : Continuous (fiberInverse α) :=
  rotate_joint_smooth.continuous.comp
    ((α.continuous.comp ((continuous_apply 0).prodMk radiusSquared_continuous)).neg.prodMk continuous_id)

def fiberHomeomorph (α : C(ℝ × ℝ, ℝ)) : Space ≃ₜ Space where
  toFun := fiberForward α
  invFun := fiberInverse α
  left_inv := fiber_inverse_forward α
  right_inv := fiber_forward_inverse α
  continuous_toFun := fiberForward_continuous α
  continuous_invFun := fiberInverse_continuous α

def kAngleMap (m : ℕ) : C(ℝ × ℝ, ℝ) :=
  ⟨fun q => -fullPhase m (q.1 - 1) * kRadialCutoff q.2, by
    have hp : Continuous (fullPhase m) := (pairPhase_smooth m (-1) (-1)).continuous
    exact ((hp.comp (continuous_fst.sub continuous_const)).neg).mul
      (kRadialCutoff_continuous.comp continuous_snd)⟩

/-- Completion normalization is explicit and uses the original fullPhase. -/
def lAngleMap (m : ℕ) : C(ℝ × ℝ, ℝ) :=
  ⟨fun q => -(fullPhase m (q.1 - width m - 5) + fullTurn m) * lRadialCutoff q.2, by
    have hp : Continuous (fullPhase m) := (pairPhase_smooth m (-1) (-1)).continuous
    exact (((hp.comp ((continuous_fst.sub continuous_const).sub continuous_const)).add
      continuous_const).neg).mul (lRadialCutoff_continuous.comp continuous_snd)⟩

/-- Translate the literal L axis y=-2 to y=0. -/
def lAxisShift : Space ≃ₜ Space where
  toFun p := ![p 0, p 1 + 2, p 2]
  invFun p := ![p 0, p 1 - 2, p 2]
  left_inv p := by ext j; fin_cases j <;> simp
  right_inv p := by ext j; fin_cases j <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def kForward (m : ℕ) : Space → Space := fiberForward (kAngleMap m)
def kInverse (m : ℕ) : Space → Space := fiberInverse (kAngleMap m)
def lForward (m : ℕ) (p : Space) : Space := lAxisShift.symm (fiberForward (lAngleMap m) (lAxisShift p))
def lInverse (m : ℕ) (p : Space) : Space := lAxisShift.symm (fiberInverse (lAngleMap m) (lAxisShift p))

def kUntwist (m : ℕ) : Space ≃ₜ Space := fiberHomeomorph (kAngleMap m)
def lUntwist (m : ℕ) : Space ≃ₜ Space :=
  lAxisShift.trans (fiberHomeomorph (lAngleMap m)) |>.trans lAxisShift.symm

@[simp] theorem kUntwist_apply (m : ℕ) (p : Space) : kUntwist m p = kForward m p := rfl
@[simp] theorem lUntwist_apply (m : ℕ) (p : Space) : lUntwist m p = lForward m p := rfl
@[simp] theorem kUntwist_symm_apply (m : ℕ) (p : Space) : (kUntwist m).symm p = kInverse m p := rfl
@[simp] theorem lUntwist_symm_apply (m : ℕ) (p : Space) : (lUntwist m).symm p = lInverse m p := rfl

@[simp] theorem kInverse_forward (m : ℕ) (p : Space) : kInverse m (kForward m p) = p :=
  (kUntwist m).symm_apply_apply p
@[simp] theorem kForward_inverse (m : ℕ) (p : Space) : kForward m (kInverse m p) = p :=
  (kUntwist m).apply_symm_apply p
@[simp] theorem lInverse_forward (m : ℕ) (p : Space) : lInverse m (lForward m p) = p :=
  (lUntwist m).symm_apply_apply p
@[simp] theorem lForward_inverse (m : ℕ) (p : Space) : lForward m (lInverse m p) = p :=
  (lUntwist m).apply_symm_apply p

@[simp] theorem kForward_axial (m : ℕ) (p : Space) : kForward m p 0 = p 0 := rfl
@[simp] theorem lForward_axial (m : ℕ) (p : Space) : lForward m p 0 = p 0 := rfl
@[simp] theorem kInverse_axial (m : ℕ) (p : Space) : kInverse m p 0 = p 0 := rfl
@[simp] theorem lInverse_axial (m : ℕ) (p : Space) : lInverse m p 0 = p 0 := rfl

theorem kForward_radius (m : ℕ) (p : Space) : radiusSquared (kForward m p) = radiusSquared p :=
  radiusSquared_rotate _ _

theorem lForward_radius (m : ℕ) (p : Space) :
    radiusSquared (lAxisShift (lForward m p)) = radiusSquared (lAxisShift p) := by
  change radiusSquared (lAxisShift (lAxisShift.symm (fiberForward (lAngleMap m) (lAxisShift p)))) = _
  rw [Homeomorph.apply_symm_apply]
  exact radiusSquared_rotate _ _

/-- Exact preservation of the cap-side initial collar at every radius. -/
theorem kForward_initial_fixed (m : ℕ) (p : Space) (hp : p 0 - 1 ≤ 0) : kForward m p = p := by
  simp [kForward, fiberForward, kAngleMap, fullPhase_initial m _ hp]

/-- Unlike the naive original phase, the L completion normalization fixes every
completed-side point, including the radial cutoff annulus. -/
theorem lForward_completed_fixed (m : ℕ) (p : Space)
    (hp : 2 * (m : ℝ) ≤ p 0 - width m - 5) : lForward m p = p := by
  have hphase : fullPhase m (lAxisShift p 0 - width m - 5) = -fullTurn m :=
    fullPhase_completed m _ (by simpa [lAxisShift] using hp)
  change lAxisShift.symm (rotate
    (-(fullPhase m (lAxisShift p 0 - width m - 5) + fullTurn m) *
      lRadialCutoff (radiusSquared (lAxisShift p))) (lAxisShift p)) = p
  rw [hphase, neg_add_cancel, neg_zero, zero_mul, rotate_zero, Homeomorph.symm_apply_apply]


/-- Actual physical original K/L box centers. -/
def kCenter : Space := ![1, 0, 0]
def lCenter (m : ℕ) : Space := ![width m + 5, -2, 0]

theorem rotate_phase_point (θ s : ℝ) (i : Fin 2) :
    rotate (-θ) (![s, strandSign i * Real.cos θ, strandSign i * Real.sin θ] : Space) =
      ![s, strandSign i, 0] := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [rotate, strandSign, Real.cos_neg, Real.sin_neg]
  all_goals nlinarith [Real.cos_sq_add_sin_sq θ]

/-- The integer endpoint offset changes no completed strand point. -/
theorem rotate_neg_add_fullTurn (m : ℕ) (θ : ℝ) (p : Space) :
    rotate (-(θ + fullTurn m)) p = rotate (-θ) p := by
  have hc : Real.cos (-(θ + fullTurn m)) = Real.cos (-θ) := by
    calc
      _ = Real.cos (θ + fullTurn m) := Real.cos_neg _
      _ = Real.cos θ := Real.cos_add_nat_mul_two_pi θ m
      _ = _ := (Real.cos_neg θ).symm
  have hs : Real.sin (-(θ + fullTurn m)) = Real.sin (-θ) := by
    calc
      _ = -Real.sin (θ + fullTurn m) := Real.sin_neg _
      _ = -Real.sin θ := congrArg Neg.neg (Real.sin_add_nat_mul_two_pi θ m)
      _ = _ := (Real.sin_neg θ).symm
  ext j
  fin_cases j
  · rfl
  · change p 1 * Real.cos (-(θ + fullTurn m)) - p 2 * Real.sin (-(θ + fullTurn m)) =
      p 1 * Real.cos (-θ) - p 2 * Real.sin (-θ)
    rw [hc, hs]
  · change p 1 * Real.sin (-(θ + fullTurn m)) + p 2 * Real.cos (-(θ + fullTurn m)) =
      p 1 * Real.sin (-θ) + p 2 * Real.cos (-θ)
    rw [hc, hs]

/-- Pointwise straightening of the actual original full-phase K strand. -/
theorem kForward_original_strand (m : ℕ) (i : Fin 2) (s : ℝ) :
    kForward m (kCenter + strand (fullPhase m) i s) = kCenter + straight i s := by
  have hx : (kCenter + strand (fullPhase m) i s) 0 - 1 = s := by
    simp [kCenter, strand]
  have hr : radiusSquared (kCenter + strand (fullPhase m) i s) = 1 := by
    simpa [radiusSquared, kCenter] using strand_radius (fullPhase m) i s
  change rotate (-fullPhase m ((kCenter + strand (fullPhase m) i s) 0 - 1) *
    kRadialCutoff (radiusSquared (kCenter + strand (fullPhase m) i s)))
    (kCenter + strand (fullPhase m) i s) = _
  rw [hx, hr, kRadialCutoff_one 1 (by norm_num), mul_one]
  have he : kCenter + strand (fullPhase m) i s =
      ![1 + s, strandSign i * Real.cos (fullPhase m s), strandSign i * Real.sin (fullPhase m s)] := by
    ext j
    fin_cases j <;> simp [kCenter, strand]
  rw [he, rotate_phase_point]
  ext j
  fin_cases j <;> simp [kCenter, straight]

/-- Pointwise straightening of the original L strand using its completed-end
normalization, not the residual cancelled phase. -/
theorem lForward_original_strand (m : ℕ) (i : Fin 2) (s : ℝ) :
    lForward m (lCenter m + strand (fullPhase m) i s) = lCenter m + straight i s := by
  have he : lAxisShift (lCenter m + strand (fullPhase m) i s) =
      ![width m + 5 + s, strandSign i * Real.cos (fullPhase m s),
        strandSign i * Real.sin (fullPhase m s)] := by
    ext j
    fin_cases j <;> simp [lAxisShift, lCenter, strand]
  have hx : lAxisShift (lCenter m + strand (fullPhase m) i s) 0 - width m - 5 = s := by
    rw [he]
    simp only [Matrix.cons_val_zero]
    ring
  have hr : radiusSquared (lAxisShift (lCenter m + strand (fullPhase m) i s)) = 1 := by
    rw [he]
    simpa [radiusSquared, strand] using strand_radius (fullPhase m) i s
  change lAxisShift.symm (rotate
    (-(fullPhase m (lAxisShift (lCenter m + strand (fullPhase m) i s) 0 - width m - 5) + fullTurn m) *
      lRadialCutoff (radiusSquared (lAxisShift (lCenter m + strand (fullPhase m) i s))))
    (lAxisShift (lCenter m + strand (fullPhase m) i s))) = _
  rw [hx, hr, lRadialCutoff_one 1 (by norm_num), mul_one, rotate_neg_add_fullTurn, he, rotate_phase_point]
  ext j
  fin_cases j <;> simp [lAxisShift, lCenter, straight]
  all_goals ring

/-- The straightening statement applies at actual original raw-curve clocks. -/
theorem kForward_rawCurve_box (m : ℕ) (b : Fin 4) (t : ℝ)
    (ht : t ∈ Icc (boxStart m b) (boxStart m b + width m)) (hb : b = 0 ∨ b = 2) :
    kForward m (rawCurve m t) = boxTranslation m b + straight (boxLabel b) (boxParameter m b t) := by
  rw [rawCurve_box_source m b t ht]
  rcases hb with rfl | rfl
  · exact kForward_original_strand m 0 _
  · exact kForward_original_strand m 1 _

theorem lForward_rawCurve_box (m : ℕ) (b : Fin 4) (t : ℝ)
    (ht : t ∈ Icc (boxStart m b) (boxStart m b + width m)) (hb : b = 1 ∨ b = 3) :
    lForward m (rawCurve m t) = boxTranslation m b + straight (boxLabel b) (boxParameter m b t) := by
  rw [rawCurve_box_source m b t ht]
  rcases hb with rfl | rfl
  · exact lForward_original_strand m 0 _
  · exact lForward_original_strand m 1 _

/-- The two original phase values at the exact frozen cut. -/
theorem fullPhase_k_cut (m : ℕ) : fullPhase m (cutAxis m - 1) = -fullTurn m :=
  fullPhase_completed m _ (by dsimp [cutAxis, width]; linarith)

theorem fullPhase_l_cut (m : ℕ) : fullPhase m (cutAxis m - width m - 5) = 0 :=
  fullPhase_initial m _ (by dsimp [cutAxis]; linarith)

def cutSpace (m : ℕ) (p : Plane) : Space := ![cutAxis m, p 0, p 1]

/-- Actual K cut map, retaining the complete annular angle. -/
def kBoundary (m : ℕ) (p : Plane) : Plane :=
  let θ := fullTurn m * kRadialCutoff (p 0 ^ 2 + p 1 ^ 2)
  ![p 0 * Real.cos θ - p 1 * Real.sin θ, p 0 * Real.sin θ + p 1 * Real.cos θ]

/-- Actual L cut map, with the opposite completed-end annular angle. -/
def lBoundary (m : ℕ) (p : Plane) : Plane :=
  let θ := -fullTurn m * lRadialCutoff ((p 0 + 2) ^ 2 + p 1 ^ 2)
  ![(p 0 + 2) * Real.cos θ - p 1 * Real.sin θ - 2,
    (p 0 + 2) * Real.sin θ + p 1 * Real.cos θ]

theorem kForward_cut_formula (m : ℕ) (p : Plane) :
    kForward m (cutSpace m p) = cutSpace m (kBoundary m p) := by
  ext j
  fin_cases j <;> simp [kForward, fiberForward, kAngleMap, cutSpace, radiusSquared,
    rotate, kBoundary, fullPhase_k_cut]

theorem lForward_cut_formula (m : ℕ) (p : Plane) :
    lForward m (cutSpace m p) = cutSpace m (lBoundary m p) := by
  ext j
  fin_cases j <;> simp [lForward, fiberForward, lAngleMap, lAxisShift, cutSpace,
    radiusSquared, rotate, lBoundary, fullPhase_l_cut]

/-- Off the genuine radial support, every K point is fixed. -/
theorem kForward_outer_fixed (m : ℕ) (p : Space) (hr : 25 / 4 ≤ radiusSquared p) :
    kForward m p = p := by
  change rotate (-fullPhase m (p 0 - 1) * kRadialCutoff (radiusSquared p)) p = p
  rw [kRadialCutoff_zero _ hr, mul_zero, rotate_zero]

/-- Off the genuine radial support, every L point is fixed. -/
theorem lForward_outer_fixed (m : ℕ) (p : Space)
    (hr : 4 ≤ radiusSquared (lAxisShift p)) : lForward m p = p := by
  change lAxisShift.symm (rotate
    (-(fullPhase m (p 0 - width m - 5) + fullTurn m) *
      lRadialCutoff (radiusSquared (lAxisShift p))) (lAxisShift p)) = p
  rw [lRadialCutoff_zero _ hr, mul_zero, rotate_zero, Homeomorph.symm_apply_apply]

theorem kForward_cut_inner_fixed (m : ℕ) (p : Space) (hx : p 0 = cutAxis m)
    (hr : radiusSquared p ≤ 4) : kForward m p = p := by
  change rotate (-fullPhase m (p 0 - 1) * kRadialCutoff (radiusSquared p)) p = p
  rw [hx, fullPhase_k_cut, neg_neg, kRadialCutoff_one _ hr, mul_one, rotate_fullTurn]

theorem lForward_cut_inner_fixed (m : ℕ) (p : Space) (hx : p 0 = cutAxis m)
    (hr : radiusSquared (lAxisShift p) ≤ 9 / 4) : lForward m p = p := by
  change lAxisShift.symm (rotate
    (-(fullPhase m (p 0 - width m - 5) + fullTurn m) *
      lRadialCutoff (radiusSquared (lAxisShift p))) (lAxisShift p)) = p
  rw [hx, fullPhase_l_cut, zero_add, lRadialCutoff_one _ hr, mul_one,
    rotate_neg_fullTurn, Homeomorph.symm_apply_apply]

/-- All four actual cut image points are fixed, including the outer connectors. -/
theorem kForward_cutPoint (m : ℕ) (j : Fin 4) : kForward m (cutPoint m j) = cutPoint m j := by
  fin_cases j
  · apply kForward_cut_inner_fixed m _ (by simp [cutPoint])
    norm_num [radiusSquared, cutPoint, cutY]
  · apply kForward_cut_inner_fixed m _ (by simp [cutPoint])
    norm_num [radiusSquared, cutPoint, cutY]
  · apply kForward_outer_fixed
    norm_num [radiusSquared, cutPoint, cutY]
  · apply kForward_outer_fixed
    norm_num [radiusSquared, cutPoint, cutY]

theorem lForward_cutPoint (m : ℕ) (j : Fin 4) : lForward m (cutPoint m j) = cutPoint m j := by
  fin_cases j
  · apply lForward_outer_fixed
    norm_num [radiusSquared, lAxisShift, cutPoint, cutY]
  · apply lForward_cut_inner_fixed m _ (by simp [cutPoint])
    norm_num [radiusSquared, lAxisShift, cutPoint, cutY]
  · apply lForward_cut_inner_fixed m _ (by simp [cutPoint])
    norm_num [radiusSquared, lAxisShift, cutPoint, cutY]
  · apply lForward_outer_fixed
    norm_num [radiusSquared, lAxisShift, cutPoint, cutY]

@[simp] theorem kForward_cutBaseSpace (m : ℕ) : kForward m (cutBaseSpace m) = cutBaseSpace m := by
  apply kForward_cut_inner_fixed m _ (by simp [cutBaseSpace])
  norm_num [radiusSquared, cutBaseSpace]

@[simp] theorem lForward_cutBaseSpace (m : ℕ) : lForward m (cutBaseSpace m) = cutBaseSpace m := by
  apply lForward_outer_fixed
  norm_num [radiusSquared, lAxisShift, cutBaseSpace]

/-- Exact Space map of the already proved actual punctured cut plane. -/
def cutSpaceMap (m : ℕ) : C(PuncturedPlane, Space) :=
  ⟨fun p => cutSpace m p.val, by
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_const
    · exact (continuous_apply 0).comp continuous_subtype_val
    · exact (continuous_apply 1).comp continuous_subtype_val⟩

@[simp] theorem cutSpaceMap_basePoint (m : ℕ) : cutSpaceMap m planeBasePoint = cutBaseSpace m := rfl

theorem cutSpaceMap_eq_planeInclusion (m : ℕ) (p : PuncturedPlane) :
    cutSpaceMap m p = (DoubleTwistOverlapRetraction.planeInclusion m p).val.val := rfl

def cutMeridianLoop (m : ℕ) (j : Fin 4) : Path (cutBaseSpace m) (cutBaseSpace m) :=
  (meridianLoop j).map (cutSpaceMap m).continuous

/-- This is precisely the previously proved actual spatial-overlap path. -/
theorem cutMeridianLoop_eq_overlap (m : ℕ) (j : Fin 4) (t : unitInterval) :
    cutMeridianLoop m j t =
      (KnotHolonomy.Topology.FourPuncturedPlaneFree.overlapPlanarMeridianLoop m j t).val.val := rfl

theorem cutMeridianLoop_avoids (m : ℕ) (j : Fin 4) (t : unitInterval) :
    cutMeridianLoop m j t ∉ range (circleCurve m) := by
  rw [cutMeridianLoop_eq_overlap]
  exact (KnotHolonomy.Topology.FourPuncturedPlaneFree.overlapPlanarMeridianLoop m j t).val.property

/-- The literal rounded left cap corners lie in the initial K phase collar. -/
theorem kForward_leftCorner (m : ℕ) (i : Fin 8) (t : ℝ)
    (ht : t ∈ DoubleTwistIntervals.cornerInterval m i) (hi : i = 2 ∨ i = 3 ∨ i = 6 ∨ i = 7) :
    kForward m (DoubleTwistPieceData.cornerCurve m i t) = DoubleTwistPieceData.cornerCurve m i t := by
  apply kForward_initial_fixed
  have hx := (DoubleTwistRegions.mem_cornerCube_iff m i _).mp
    (DoubleTwistPieceData.cornerCurve_mem_cornerCube m i t ht) 0
  rcases hi with rfl | rfl | rfl | rfl <;>
    norm_num [cornerPoint, radius] at hx <;> linarith

/-- The literal rounded right cap corners lie in the completed L phase collar;
the endpoint normalization fixes their entire annular portions. -/
theorem lForward_rightCorner (m : ℕ) (i : Fin 8) (t : ℝ)
    (ht : t ∈ DoubleTwistIntervals.cornerInterval m i) (hi : i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 5) :
    lForward m (DoubleTwistPieceData.cornerCurve m i t) = DoubleTwistPieceData.cornerCurve m i t := by
  apply lForward_completed_fixed
  have hx := (DoubleTwistRegions.mem_cornerCube_iff m i _).mp
    (DoubleTwistPieceData.cornerCurve_mem_cornerCube m i t ht) 0
  rcases hi with rfl | rfl | rfl | rfl <;>
    norm_num [cornerPoint, radius, width] at hx ⊢ <;> linarith

theorem kForward_rawCurve_leftCorner (m : ℕ) (i : Fin 8) (t : ℝ)
    (ht : t ∈ DoubleTwistIntervals.cornerInterval m i) (hi : i = 2 ∨ i = 3 ∨ i = 6 ∨ i = 7) :
    kForward m (rawCurve m t) = rawCurve m t := by
  rw [DoubleTwistPieceEvaluations.rawCurve_eq_cornerCurve m i t ht]
  exact kForward_leftCorner m i t ht hi

theorem lForward_rawCurve_rightCorner (m : ℕ) (i : Fin 8) (t : ℝ)
    (ht : t ∈ DoubleTwistIntervals.cornerInterval m i) (hi : i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 5) :
    lForward m (rawCurve m t) = rawCurve m t := by
  rw [DoubleTwistPieceEvaluations.rawCurve_eq_cornerCurve m i t ht]
  exact lForward_rightCorner m i t ht hi

/-- The original inner K meridian paths, with their literal above-plane
whiskers, stay entirely within squared radius four. -/
theorem kMeridianLoop_radius (j : Fin 4) (hj : j = 0 ∨ j = 1) :
    ∀ t, (meridianLoop j t).val 0 ^ 2 + (meridianLoop j t).val 1 ^ 2 ≤ 4 := by
  let P : PuncturedPlane → Prop := fun p => p.val 0 ^ 2 + p.val 1 ^ 2 ≤ 4
  have hu : ∀ t, P (upperWhisker j t) := by
    intro t
    have ht : (t : ℝ) ^ 2 ≤ 1 := by
      nlinarith [t.property.1, t.property.2,
        mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)]
    rcases hj with rfl | rfl <;>
      norm_num [P, upperWhisker, cutY, meridianRadius] <;> nlinarith
  have hd : ∀ t, P (downWhisker j t) := by
    intro t
    have ht : (t : ℝ) ^ 2 ≤ 1 := by
      nlinarith [t.property.1, t.property.2,
        mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)]
    rcases hj with rfl | rfl <;>
      norm_num [P, downWhisker, cutY, meridianRadius] <;> nlinarith [t.property.1]
  have ha : ∀ t, P (baseWhisker j t) :=
    pathProperty_trans P (upperWhisker j) (downWhisker j) hu hd
  have hl : ∀ t, P (smallCircleLoop j t) := by
    intro t
    let z : Circle := KnotHolonomy.Topology.CircleFundamentalGroup.positiveLoop t
    have hz := Circle.normSq_coe z
    simp only [Complex.normSq_apply] at hz
    have hre : |(z : ℂ).re| ≤ 1 := by
      simpa only [Circle.norm_coe] using Complex.abs_re_le_norm (z : ℂ)
    rcases abs_le.mp hre with ⟨hlo, hhi⟩
    change (cutY j + meridianRadius * (z : ℂ).re) ^ 2 +
      (meridianRadius * (z : ℂ).im) ^ 2 ≤ 4
    rcases hj with rfl | rfl <;> norm_num [cutY, meridianRadius] <;> nlinarith
  exact pathProperty_trans P (baseWhisker j)
    ((smallCircleLoop j).trans (baseWhisker j).symm) ha
    (pathProperty_trans P (smallCircleLoop j) (baseWhisker j).symm hl
      (pathProperty_symm P (baseWhisker j) ha))

/-- The original outer L meridian paths, including their height-one horizontal
access, remain outside the centered squared-radius-four support. -/
theorem lMeridianLoop_radius (j : Fin 4) (hj : j = 0 ∨ j = 3) :
    ∀ t, 4 ≤ ((meridianLoop j t).val 0 + 2) ^ 2 + (meridianLoop j t).val 1 ^ 2 := by
  let P : PuncturedPlane → Prop := fun p => 4 ≤ (p.val 0 + 2) ^ 2 + p.val 1 ^ 2
  have hu : ∀ t, P (upperWhisker j t) := by
    intro t
    rcases hj with rfl | rfl <;> norm_num [P, upperWhisker, cutY, meridianRadius] <;>
      nlinarith [t.property.1, sq_nonneg (t : ℝ)]
  have hd : ∀ t, P (downWhisker j t) := by
    intro t
    rcases hj with rfl | rfl <;> norm_num [P, downWhisker, cutY, meridianRadius] <;>
      nlinarith [sq_nonneg (1 - (t : ℝ))]
  have ha : ∀ t, P (baseWhisker j t) :=
    pathProperty_trans P (upperWhisker j) (downWhisker j) hu hd
  have hl : ∀ t, P (smallCircleLoop j t) := by
    intro t
    let z : Circle := KnotHolonomy.Topology.CircleFundamentalGroup.positiveLoop t
    have hre : |(z : ℂ).re| ≤ 1 := by
      simpa only [Circle.norm_coe] using Complex.abs_re_le_norm (z : ℂ)
    have hy : 2 ≤ cutY j + meridianRadius * (z : ℂ).re + 2 := by
      rcases hj with rfl | rfl <;> norm_num [cutY, meridianRadius] <;> linarith [(abs_le.mp hre).1]
    change 4 ≤ (cutY j + meridianRadius * (z : ℂ).re + 2) ^ 2 +
      (meridianRadius * (z : ℂ).im) ^ 2
    nlinarith [sq_nonneg (cutY j + meridianRadius * (z : ℂ).re + 2 - 2),
      sq_nonneg (meridianRadius * (z : ℂ).im)]
  exact pathProperty_trans P (baseWhisker j)
    ((smallCircleLoop j).trans (baseWhisker j).symm) ha
    (pathProperty_trans P (smallCircleLoop j) (baseWhisker j).symm hl
      (pathProperty_symm P (baseWhisker j) ha))

/-- Exact pointwise preservation of the already normalized actual K cut loops. -/
theorem kForward_cutMeridianLoop (m : ℕ) (j : Fin 4) (hj : j = 0 ∨ j = 1) (t : unitInterval) :
    kForward m (cutMeridianLoop m j t) = cutMeridianLoop m j t := by
  apply kForward_cut_inner_fixed m _ (by rfl)
  change (meridianLoop j t).val 0 ^ 2 + (meridianLoop j t).val 1 ^ 2 ≤ 4
  exact kMeridianLoop_radius j hj t

/-- Exact pointwise preservation of the already normalized actual L outer cut loops. -/
theorem lForward_cutMeridianLoop (m : ℕ) (j : Fin 4) (hj : j = 0 ∨ j = 3) (t : unitInterval) :
    lForward m (cutMeridianLoop m j t) = cutMeridianLoop m j t := by
  apply lForward_outer_fixed
  change 4 ≤ ((meridianLoop j t).val 0 + 2) ^ 2 + (meridianLoop j t).val 1 ^ 2
  exact lMeridianLoop_radius j hj t
end KnotHolonomy.Family.DoubleTwistOriginalUntwist