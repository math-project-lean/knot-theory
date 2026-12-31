import KnotHolonomy.Family.TwoBoxFamilyCoordinates
import KnotHolonomy.Family.OrientedDoubleTwistEmbedding
import KnotHolonomy.Geometry.PositiveDiagramRealization
import KnotHolonomy.Unknotting.DiagramEquivalence.ParametricLocalMotion
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# An actual compactly supported motion of the left double-twist box

The vector field is explicit in the shared R3 coordinates. Its space-time
support is compact. ODE uniqueness proves its prescribed affine trajectory
on a whole fat box, with the other actual box protected and z preserved.
The output is an intermediate curve; its connectors are actual flow images.
No independent-new-family or named-Conway identification is assumed.
-/

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace KnotHolonomy.Family.TwoBoxLeftBoxMotion
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.DiagramEquivalence

abbrev R3 := SphereChart.R3

/-- Actual change of the left axial scale at final time. -/
def leftRate (m : ℕ) : ℝ := 2 / width m - 1

def leftScale (m : ℕ) (t : ℝ) : ℝ :=
  1 + Real.smoothTransition t * leftRate m

def leftShift (t : ℝ) : ℝ := -4 * Real.smoothTransition t

theorem leftRate_nonpos (m : ℕ) : leftRate m ≤ 0 := by
  have h : 2 / width m ≤ 1 :=
    (div_le_iff₀ (TwoBoxFamilyCoordinates.width_positive m)).2 (by simpa using width_ge_two m)
  dsimp [leftRate]
  linarith

theorem leftScale_bounds (m : ℕ) (t : ℝ) :
    2 / width m ≤ leftScale m t ∧ leftScale m t ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg t
  have h1 := Real.smoothTransition.le_one t
  have hr := leftRate_nonpos m
  have hp0 := mul_nonpos_of_nonneg_of_nonpos h0 hr
  have hp1 := mul_le_mul_of_nonpos_right h1 hr
  dsimp [leftScale, leftRate] at *
  constructor <;> nlinarith

theorem leftScale_pos (m : ℕ) (t : ℝ) : 0 < leftScale m t :=
  lt_of_lt_of_le (div_pos (by norm_num) (TwoBoxFamilyCoordinates.width_positive m))
    (leftScale_bounds m t).1

theorem leftShift_bounds (t : ℝ) : -4 ≤ leftShift t ∧ leftShift t ≤ 0 := by
  have h0 := Real.smoothTransition.nonneg t
  have h1 := Real.smoothTransition.le_one t
  dsimp [leftShift]
  constructor <;> linarith

@[simp] theorem leftScale_zero (m : ℕ) : leftScale m 0 = 1 := by
  simp [leftScale, Real.smoothTransition.zero]

@[simp] theorem leftScale_one (m : ℕ) : leftScale m 1 = 2 / width m := by
  simp [leftScale, leftRate, Real.smoothTransition.one]

@[simp] theorem leftShift_zero : leftShift 0 = 0 := by
  simp [leftShift, Real.smoothTransition.zero]

@[simp] theorem leftShift_one : leftShift 1 = -4 := by
  simp [leftShift, Real.smoothTransition.one]

theorem leftScale_smooth (m : ℕ) : ContDiff ℝ ∞ (leftScale m) :=
  contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)

theorem leftShift_smooth : ContDiff ℝ ∞ leftShift :=
  contDiff_const.mul Real.smoothTransition.contDiff

/-- Literal coordinate cutoff with plateau [a,b] and quarter-unit margins. -/
def intervalCutoff (a b x : ℝ) : ℝ :=
  Real.smoothTransition (4 * (x - a + 1/4)) *
    Real.smoothTransition (4 * (b + 1/4 - x))

theorem intervalCutoff_smooth (a b : ℝ) : ContDiff ℝ ∞ (intervalCutoff a b) := by
  unfold intervalCutoff
  exact (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).add contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id)))

theorem intervalCutoff_eq_one {a b x : ℝ} (hx : x ∈ Icc a b) :
    intervalCutoff a b x = 1 := by
  rw [intervalCutoff, Real.smoothTransition.one_of_one_le (by linarith [hx.1]),
    Real.smoothTransition.one_of_one_le (by linarith [hx.2])]
  norm_num

theorem intervalCutoff_zero_left {a b x : ℝ} (hx : x ≤ a - 1/4) :
    intervalCutoff a b x = 0 := by
  rw [intervalCutoff, Real.smoothTransition.zero_of_nonpos (by linarith)]
  simp

theorem intervalCutoff_zero_right {a b x : ℝ} (hx : b + 1/4 ≤ x) :
    intervalCutoff a b x = 0 := by
  have hz : Real.smoothTransition (4 * (b + 1/4 - x)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  simp only [intervalCutoff, hz, mul_zero]

theorem intervalCutoff_bounds (a b x : ℝ) :
    0 ≤ intervalCutoff a b x ∧ intervalCutoff a b x ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg (4 * (x-a+1/4))
  have h1 := Real.smoothTransition.nonneg (4 * (b+1/4-x))
  have h2 := Real.smoothTransition.le_one (4 * (x-a+1/4))
  have h3 := Real.smoothTransition.le_one (4 * (b+1/4-x))
  dsimp [intervalCutoff]
  exact ⟨mul_nonneg h0 h1, by simpa using mul_le_mul h2 h3 h1 (by norm_num : (0:ℝ)≤1)⟩

/-- Actual fat box on which the prescribed trajectory is followed. -/
def leftFatBox (m : ℕ) : Set R3 :=
  {p | p 0 ∈ Icc (-1/4 : ℝ) (width m+1/4) ∧
    p 1 ∈ Icc (-5/4 : ℝ) (5/4) ∧ p 2 ∈ Icc (-5/4 : ℝ) (5/4)}

/-- Fat right box protected by the left motion. -/
def rightFatBox (m : ℕ) : Set R3 :=
  {p | p 0 ∈ Icc (width m+15/4) (2*width m+17/4) ∧
    p 1 ∈ Icc (-13/4 : ℝ) (-3/4) ∧ p 2 ∈ Icc (-5/4 : ℝ) (5/4)}

/-- The entire left-box projected trajectory is inside this cutoff plateau. -/
def leftTrackBox (m : ℕ) : Set R3 :=
  {p | p 0 ∈ Icc (-17/4 : ℝ) (width m+1/4) ∧
    p 1 ∈ Icc (-5/4 : ℝ) (5/4) ∧ p 2 ∈ Icc (-5/4 : ℝ) (5/4)}

/-- Explicit z cutoff; its plateau covers every actual curve height. -/
def heightCutoff : ℝ → ℝ := intervalCutoff (-5/4) (5/4)

/-- Cutoffs in the actual shared coordinates, not a Euclidean norm assertion. -/
def leftSpatialCutoff (m : ℕ) (p : R3) : ℝ :=
  intervalCutoff (-17/4) (width m+1/4) (p 0) *
    intervalCutoff (-5/4) (5/4) (p 1) * heightCutoff (p 2)

theorem heightCutoff_smooth : ContDiff ℝ ∞ heightCutoff := intervalCutoff_smooth _ _

theorem heightCutoff_eq_one {z : ℝ} (hz : z ∈ Icc (-5/4 : ℝ) (5/4)) :
    heightCutoff z = 1 := intervalCutoff_eq_one hz


theorem heightCutoff_bounds (z : ℝ) : 0 ≤ heightCutoff z ∧ heightCutoff z ≤ 1 :=
  intervalCutoff_bounds _ _ _

theorem heightCutoff_zero {z : ℝ} (hz : z ≤ -3/2 ∨ 3/2 ≤ z) : heightCutoff z = 0 := by
  rcases hz with h | h
  · exact intervalCutoff_zero_left (by linarith)
  · exact intervalCutoff_zero_right (by linarith)
theorem leftSpatialCutoff_smooth (m : ℕ) : ContDiff ℝ ∞ (leftSpatialCutoff m) := by
  unfold leftSpatialCutoff
  exact (((intervalCutoff_smooth _ _).comp (contDiff_apply ℝ ℝ (0 : Fin 3))).mul
    ((intervalCutoff_smooth _ _).comp (contDiff_apply ℝ ℝ (1 : Fin 3)))).mul
    (heightCutoff_smooth.comp (contDiff_apply ℝ ℝ (2 : Fin 3)))

theorem leftSpatialCutoff_plateau (m : ℕ) {p : R3} (hp : p ∈ leftTrackBox m) :
    leftSpatialCutoff m p = 1 := by
  rw [leftSpatialCutoff, intervalCutoff_eq_one hp.1,
    intervalCutoff_eq_one hp.2.1, heightCutoff_eq_one hp.2.2]
  norm_num

/-- Actual affine trajectory, with z preserved. It is prescribed only on the fat box. -/
def leftTrajectory (m : ℕ) (p : R3) (t : ℝ) : R3 :=
  ![leftShift t + leftScale m t * p 0, p 1, p 2]

theorem leftTrajectory_zero (m : ℕ) (p : R3) : leftTrajectory m p 0 = p := by
  ext j
  fin_cases j <;> simp [leftTrajectory]

theorem leftTrajectory_track (m : ℕ) {p : R3} (hp : p ∈ leftFatBox m) (t : ℝ) :
    leftTrajectory m p t ∈ leftTrackBox m := by
  have ha0 := (leftScale_pos m t).le
  have ha1 := (leftScale_bounds m t).2
  have hb := leftShift_bounds t
  have hlo := mul_nonneg ha0 (show 0 ≤ p 0+1/4 by linarith [hp.1.1])
  have hhi := mul_nonneg ha0 (show 0 ≤ width m+1/4-p 0 by linarith [hp.1.2])
  have hw := width_ge_two m
  have htop := mul_nonneg (sub_nonneg.mpr ha1)
    (show 0 ≤ width m+1/4 by linarith)
  dsimp [leftTrajectory, leftTrackBox]
  refine ⟨⟨?_, ?_⟩, hp.2.1, hp.2.2⟩ <;> nlinarith

theorem leftSpatialCutoff_trajectory (m : ℕ) {p : R3} (hp : p ∈ leftFatBox m) (t : ℝ) :
    leftSpatialCutoff m (leftTrajectory m p t) = 1 :=
  leftSpatialCutoff_plateau m (leftTrajectory_track m hp t)

/-- Actual compact Eulerian field. All transverse and height velocities are zero. -/
def leftField (m : ℕ) (q : ℝ × R3) : R3 :=
  ![leftSpatialCutoff m q.2 * deriv Real.smoothTransition q.1 *
    (-4 + leftRate m / leftScale m q.1 * (q.2 0-leftShift q.1)), 0, 0]

theorem leftField_smooth (m : ℕ) : ContDiff ℝ ∞ (leftField m) := by
  have hd : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
    contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff |>.2
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact (((leftSpatialCutoff_smooth m).comp contDiff_snd).mul
      (hd.comp contDiff_fst)).mul
      (contDiff_const.add ((contDiff_const.div
        ((leftScale_smooth m).comp contDiff_fst) (fun p => (leftScale_pos m p.1).ne')).mul
        (((contDiff_apply ℝ ℝ (0 : Fin 3)).comp contDiff_snd).sub (leftShift_smooth.comp contDiff_fst))))
  · exact contDiff_const
  · exact contDiff_const

@[simp] theorem leftField_height (m : ℕ) (q : ℝ × R3) : leftField m q 2 = 0 := rfl

@[simp] theorem leftField_transverse (m : ℕ) (q : ℝ × R3) : leftField m q 1 = 0 := rfl

theorem leftField_zero_of_time (m : ℕ) {q : ℝ × R3} (hq : q.1 ≤ 0 ∨ 1 ≤ q.1) :
    leftField m q = 0 := by
  have hd : deriv Real.smoothTransition q.1 = 0 := by
    rcases hq with h | h
    · exact TwoBoxNumeratorCaps.transition_deriv_zero_of_nonpos h
    · exact TwoBoxNumeratorCaps.transition_deriv_zero_of_one_le h
  ext j
  fin_cases j <;> simp [leftField, hd]

theorem leftField_zero_of_cutoff (m : ℕ) {q : ℝ × R3}
    (hq : leftSpatialCutoff m q.2 = 0) : leftField m q = 0 := by
  ext j
  fin_cases j <;> simp [leftField, hq]

/-- Actual closed coordinate support carrier in space-time. -/
def leftFieldCarrier (m : ℕ) : Set (ℝ × R3) :=
  Icc (0 : ℝ) 1 ×ˢ Icc (![-9/2, -3/2, -3/2] : R3)
    ![width m+1/2, 3/2, 3/2]

theorem leftFieldCarrier_compact (m : ℕ) : IsCompact (leftFieldCarrier m) :=
  isCompact_Icc.prod isCompact_Icc

theorem leftField_support_subset (m : ℕ) : support (leftField m) ⊆ leftFieldCarrier m := by
  intro q hq
  have hn : leftField m q ≠ 0 := hq
  have hcut : leftSpatialCutoff m q.2 ≠ 0 :=
    fun h => hn (leftField_zero_of_cutoff m h)
  have ht : q.1 ∈ Icc (0 : ℝ) 1 := by
    constructor
    · by_contra h
      exact hn (leftField_zero_of_time m (Or.inl (le_of_not_ge h)))
    · by_contra h
      exact hn (leftField_zero_of_time m (Or.inr (le_of_not_ge h)))
  have hx : q.2 0 ∈ Icc (-9/2 : ℝ) (width m+1/2) := by
    constructor
    · by_contra h
      have hz := intervalCutoff_zero_left (a:=(-17/4 : ℝ)) (b:=width m+1/4)
        (x:=q.2 0) (by linarith [not_le.mp h])
      exact hcut (by simp only [leftSpatialCutoff, hz, zero_mul])
    · by_contra h
      have hz := intervalCutoff_zero_right (a:=(-17/4 : ℝ)) (b:=width m+1/4)
        (x:=q.2 0) (by linarith [not_le.mp h])
      exact hcut (by simp only [leftSpatialCutoff, hz, zero_mul])
  have hy : q.2 1 ∈ Icc (-3/2 : ℝ) (3/2) := by
    constructor
    · by_contra h
      have hz := intervalCutoff_zero_left (a:=(-5/4 : ℝ)) (b:=(5/4 : ℝ))
        (x:=q.2 1) (by linarith [not_le.mp h])
      exact hcut (by simp only [leftSpatialCutoff, hz, mul_zero, zero_mul])
    · by_contra h
      have hz := intervalCutoff_zero_right (a:=(-5/4 : ℝ)) (b:=(5/4 : ℝ))
        (x:=q.2 1) (by linarith [not_le.mp h])
      exact hcut (by simp only [leftSpatialCutoff, hz, mul_zero, zero_mul])
  have hz : q.2 2 ∈ Icc (-3/2 : ℝ) (3/2) := by
    constructor
    · by_contra h
      have he := intervalCutoff_zero_left (a:=(-5/4 : ℝ)) (b:=(5/4 : ℝ))
        (x:=q.2 2) (by linarith [not_le.mp h])
      exact hcut (by simp only [leftSpatialCutoff, heightCutoff, he, mul_zero])
    · by_contra h
      have he := intervalCutoff_zero_right (a:=(-5/4 : ℝ)) (b:=(5/4 : ℝ))
        (x:=q.2 2) (by linarith [not_le.mp h])
      exact hcut (by simp only [leftSpatialCutoff, heightCutoff, he, mul_zero])
  rcases hx with ⟨hx0, hx1⟩
  rcases hy with ⟨hy0, hy1⟩
  rcases hz with ⟨hz0, hz1⟩
  refine ⟨ht, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact hx0
    · exact hy0
    · exact hz0
  · intro j
    fin_cases j
    · exact hx1
    · exact hy1
    · exact hz1

theorem leftField_compact (m : ℕ) : HasCompactSupport (leftField m) :=
  HasCompactSupport.of_support_subset_isCompact (leftFieldCarrier_compact m)
    (leftField_support_subset m)

/-- The actual all-real flow, with its proved jointly smooth inverse. -/
def leftMotion (m : ℕ) (t : ℝ) : R3 ≃ₘ[ℝ] R3 :=
  ParametricLocalMotion.flowDiffeomorph (leftField m) (leftField_smooth m) (leftField_compact m) t

theorem leftMotion_smooth (m : ℕ) :
    ContDiff ℝ ∞ (fun q : ℝ × R3 => leftMotion m q.1 q.2) :=
  ParametricLocalMotion.flowDiffeomorph_contDiff _ _ _

theorem leftMotion_inverse_smooth (m : ℕ) :
    ContDiff ℝ ∞ (fun q : ℝ × R3 => (leftMotion m q.1).symm q.2) :=
  ParametricLocalMotion.flowDiffeomorph_inverse_contDiff _ _ _

@[simp] theorem leftMotion_zero (m : ℕ) (p : R3) : leftMotion m 0 p = p := by
  simp [leftMotion]


/-- The literal prescribed trajectory solves the actual compact ODE on the fat box. -/
theorem leftTrajectory_hasDerivAt (m : ℕ) {p : R3} (hp : p ∈ leftFatBox m) (t : ℝ) :
    HasDerivAt (leftTrajectory m p) (leftField m (t, leftTrajectory m p t)) t := by
  have hτ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hd := (hτ.differentiable (by simp) t).hasDerivAt
  have he : leftField m (t, leftTrajectory m p t) 0 =
      deriv Real.smoothTransition t * (leftRate m*p 0-4) := by
    change leftSpatialCutoff m (leftTrajectory m p t)*deriv Real.smoothTransition t*
      (-4+leftRate m/leftScale m t*(leftTrajectory m p t 0-leftShift t)) = _
    rw [leftSpatialCutoff_trajectory m hp t, one_mul]
    change deriv Real.smoothTransition t*
      (-4+leftRate m/leftScale m t*(leftShift t+leftScale m t*p 0-leftShift t)) = _
    field_simp [(leftScale_pos m t).ne']
    ring
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · change HasDerivAt (fun s => leftShift s+leftScale m s*p 0)
      (leftField m (t, leftTrajectory m p t) 0) t
    rw [he]
    have hf : (fun s => leftShift s+leftScale m s*p 0) =
        fun s => p 0+Real.smoothTransition s*(leftRate m*p 0-4) := by
      funext s
      dsimp [leftShift, leftScale]
      ring
    rw [hf]
    simpa using (hd.mul_const (leftRate m*p 0-4)).const_add (p 0)
  · exact hasDerivAt_const t (p 1)
  · exact hasDerivAt_const t (p 2)

/-- Exact whole-fat-box equality is proved by ODE uniqueness, not assumed. -/
theorem leftMotion_fatBox (m : ℕ) {p : R3} (hp : p ∈ leftFatBox m) (t : ℝ) :
    leftMotion m t p = leftTrajectory m p t :=
  normedTimeDependentFlow_eq_solution (leftField m) (leftField_smooth m)
    (leftField_compact m) (fun s => leftTrajectory_hasDerivAt m hp s)
    (leftTrajectory_zero m p) t

/-- Coordinate identity at final time for the prescribed trajectory. -/
theorem leftTrajectory_one (m : ℕ) (p : R3) :
    leftTrajectory m p 1 = TwoBoxFamilyCoordinates.leftAffine m p := by
  ext j
  fin_cases j <;> simp [leftTrajectory, TwoBoxFamilyCoordinates.leftAffine_apply]
  ring

theorem leftMotion_fatBox_final (m : ℕ) {p : R3} (hp : p ∈ leftFatBox m) :
    leftMotion m 1 p = TwoBoxFamilyCoordinates.leftAffine m p := by
  rw [leftMotion_fatBox m hp, leftTrajectory_one]

/-- The entire actual right box is outside the left field's x support. -/
theorem leftField_zero_right (m : ℕ) {p : R3} (hp : width m+1/2 ≤ p 0) (t : ℝ) :
    leftField m (t,p) = 0 := by
  apply leftField_zero_of_cutoff
  have hz := intervalCutoff_zero_right (a:=(-17/4 : ℝ)) (b:=width m+1/4)
    (x:=p 0) (by linarith)
  simp only [leftSpatialCutoff, hz, zero_mul]

theorem leftMotion_fixed_right (m : ℕ) {p : R3} (hp : width m+1/2 ≤ p 0) (t : ℝ) :
    leftMotion m t p = p := by
  apply normedTimeDependentFlow_eq_solution (leftField m) (leftField_smooth m)
    (leftField_compact m) (γ:=fun _ => p)
  · intro s
    rw [leftField_zero_right m hp s]
    exact hasDerivAt_const s p
  · rfl

theorem leftMotion_protectedL (m : ℕ) {p : R3} (hp : p ∈ rightFatBox m) (t : ℝ) :
    leftMotion m t p = p := leftMotion_fixed_right m (by linarith [hp.1.1]) t

/-- The height coordinate is constant for every actual flow trajectory. -/
theorem leftMotion_z (m : ℕ) (t : ℝ) (p : R3) : leftMotion m t p 2 = p 2 := by
  have hd : ∀s, HasDerivAt (fun u => leftMotion m u p 2) 0 s := by
    intro s
    simpa only [leftMotion, ParametricLocalMotion.flowDiffeomorph_apply, leftField_height] using
      (hasDerivAt_pi.mp (normedTimeDependentFlow_hasDerivAt
        (leftField m) (leftField_smooth m) (leftField_compact m) p s) 2)
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa using hc

/-- The transverse coordinate is also globally preserved by this actual field. -/
theorem leftMotion_y (m : ℕ) (t : ℝ) (p : R3) : leftMotion m t p 1 = p 1 := by
  have hd : ∀s, HasDerivAt (fun u => leftMotion m u p 1) 0 s := by
    intro s
    simpa only [leftMotion, ParametricLocalMotion.flowDiffeomorph_apply, leftField_transverse] using
      (hasDerivAt_pi.mp (normedTimeDependentFlow_hasDerivAt
        (leftField m) (leftField_smooth m) (leftField_compact m) p s) 1)
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa using hc

/-- Actual compact uniform spatial carrier for the whole left motion. -/
def leftMotionSupport (m : ℕ) : Set R3 := normedTimeFlowSupport (leftField m)

theorem leftMotionSupport_compact (m : ℕ) : IsCompact (leftMotionSupport m) :=
  normedTimeFlowSupport_isCompact (leftField m) (leftField_compact m)

theorem leftMotion_fixed_off_support (m : ℕ) {p : R3}
    (hp : p ∉ leftMotionSupport m) (t : ℝ) : leftMotion m t p = p :=
  normedTimeDependentFlow_eq_self (leftField m) (leftField_smooth m) (leftField_compact m) hp t


/-- Actual identity-starting compact spatial diffeotopy from the explicit field. -/
def leftDiffeotopy (m : ℕ) : TauCeti.Diffeotopy 𝓘(ℝ,R3) ∞ R3 :=
  normedTimeDependentFlowDiffeotopy (leftField m) (leftField_smooth m) (leftField_compact m)

@[simp] theorem leftDiffeotopy_apply (m : ℕ) (t : unitInterval) (p : R3) :
    leftDiffeotopy m (t,p) = leftMotion m (t:ℝ) p := rfl

@[simp] theorem leftDiffeotopy_final (m : ℕ) (p : R3) :
    (leftDiffeotopy m).final p = leftMotion m 1 p := by
  simp [TauCeti.Diffeotopy.final_apply]

theorem leftDiffeotopy_fixed_off_support (m : ℕ) {p : R3}
    (hp : p ∉ leftMotionSupport m) (t : unitInterval) : leftDiffeotopy m (t,p) = p := by
  rw [leftDiffeotopy_apply]
  exact leftMotion_fixed_off_support m hp t
/-- This high point is fixed, so there is no false global affine equality. -/
theorem leftMotion_high_point (m : ℕ) (t : ℝ) :
    leftMotion m t ![0,0,2] = ![0,0,2] := by
  apply normedTimeDependentFlow_eq_solution (leftField m) (leftField_smooth m)
    (leftField_compact m) (γ:=fun _ => ![0,0,2])
  · intro s
    have hz : heightCutoff 2 = 0 :=
      intervalCutoff_zero_right (by norm_num)
    have hcut : leftSpatialCutoff m ![0,0,2] = 0 := by
      change intervalCutoff (-17/4) (width m+1/4) 0*intervalCutoff (-5/4) (5/4) 0*heightCutoff 2 = 0
      rw [hz,mul_zero]
    rw [leftField_zero_of_cutoff m hcut]
    exact hasDerivAt_const s _
  · rfl

theorem leftMotion_final_ne_leftAffine (m : ℕ) :
    (leftMotion m 1 : R3→R3) ≠ TwoBoxFamilyCoordinates.leftAffine m := by
  intro h
  have he := congrArg (fun f : R3→R3 => f ![0,0,2] 0) h
  rw [leftMotion_high_point] at he
  norm_num [TwoBoxFamilyCoordinates.leftAffine_apply] at he


/-- Coordinate solid box containing both actual left strands. -/
def leftCore (m : ℕ) : Set R3 :=
  {p | p 0 ∈ Icc (0 : ℝ) (width m) ∧ p 1 ∈ Icc (-1 : ℝ) 1 ∧
    p 2 ∈ Icc (-1 : ℝ) 1}

theorem leftCore_subset_fatBox (m : ℕ) : leftCore m ⊆ leftFatBox m := by
  rintro p ⟨hx,hy,hz⟩
  exact ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,
    ⟨by linarith [hy.1],by linarith [hy.2]⟩,
    ⟨by linarith [hz.1],by linarith [hz.2]⟩⟩

theorem leftMotion_core_final (m : ℕ) {p : R3} (hp : p ∈ leftCore m) :
    leftMotion m 1 p = TwoBoxFamilyCoordinates.leftAffine m p :=
  leftMotion_fatBox_final m (leftCore_subset_fatBox m hp)

/-- Literal sin height bound, independent of the word phase. -/
theorem strand_height_abs_le (φ : ℝ→ℝ) (i : Fin 2) (s : ℝ) :
    |strand φ i s 2| ≤ 1 := by
  fin_cases i <;> simpa [strand, strandSign] using Real.abs_sin_le_one (φ s)

theorem strand_transverse_abs_le (φ : ℝ→ℝ) (i : Fin 2) (s : ℝ) :
    |strand φ i s 1| ≤ 1 := by
  fin_cases i <;> simpa [strand, strandSign] using Real.abs_cos_le_one (φ s)

/-- Actual global run heights are bounded; the two corrections on run2 have disjoint activity. -/
theorem runPoint_height_abs_le (m : ℕ) (r : Fin 9) (t : ℝ) :
    |DoubleTwistPieceData.runPoint m r t 2| ≤ 1 := by
  have he : DoubleTwistPieceData.runPoint m r t 2 =
      DoubleTwistPieceData.runCorrection m t r 2 := by
    simp [DoubleTwistPieceData.runPoint, DoubleTwistProjection.runAffine_height_zero]
  rw [he]
  fin_cases r
  · simpa [DoubleTwistPieceData.runCorrection, correction, straight, strand] using
      strand_height_abs_le (fullPhase m) 0 (t-1)
  · norm_num [DoubleTwistPieceData.runCorrection]
  · rcases le_or_gt t (3*width m+10) with h | h
    · have hz : correction m 1 (4*width m+13-t) = 0 := by
        apply correction_zero_collar
        right
        dsimp [width] at *
        linarith
      change |(correction m 0 (3*width m+9-t)+correction m 1 (4*width m+13-t)) 2|≤1
      rw [hz,add_zero]
      simpa [correction,straight,strand] using
        strand_height_abs_le (fullPhase m) 0 (3*width m+9-t)
    · have hz : correction m 0 (3*width m+9-t) = 0 := by
        apply correction_zero_collar
        left
        linarith
      change |(correction m 0 (3*width m+9-t)+correction m 1 (4*width m+13-t)) 2|≤1
      rw [hz,zero_add]
      simpa [correction,straight,strand] using
        strand_height_abs_le (fullPhase m) 1 (4*width m+13-t)
  · norm_num [DoubleTwistPieceData.runCorrection]
  · simpa [DoubleTwistPieceData.runCorrection, correction, straight, strand] using
      strand_height_abs_le (fullPhase m) 1 (t-5*width m-25)
  · norm_num [DoubleTwistPieceData.runCorrection]
  · norm_num [DoubleTwistPieceData.runCorrection]
  · norm_num [DoubleTwistPieceData.runCorrection]
  · norm_num [DoubleTwistPieceData.runCorrection]

/-- Every actual rounded corner stays in z=0 by its literal formula. -/
theorem cornerCurve_height_zero (m : ℕ) (i : Fin 8) (t : ℝ) :
    DoubleTwistPieceData.cornerCurve m i t 2 = 0 := by
  fin_cases i <;> simp [DoubleTwistPieceData.cornerCurve, SmoothRoundedCorner.corner,
    cornerPoint, runVelocity]

/-- Whole closed actual period height bound proved from the exhaustive run/corner cover. -/
theorem rawCurve_height_abs_le (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 (period m)) :
    |rawCurve m t 2| ≤ 1 := by
  rcases DoubleTwistIntervals.source_interval_cover_closed m t ht with ⟨r,hr⟩ | ⟨i,hi⟩
  · rw [DoubleTwistPieceEvaluations.rawCurve_eq_runPoint m r t hr]
    exact runPoint_height_abs_le m r t
  · rw [DoubleTwistPieceEvaluations.rawCurve_eq_cornerCurve m i t hi,
      cornerCurve_height_zero]
    norm_num

/-- Actual old Circle height is within the plateau of the height cutoff. -/
theorem oldCurve_height_abs_le (m : ℕ) (z : Circle) : |circleCurve m z 2| ≤ 1 := by
  obtain ⟨t,ht,rfl⟩ := DoubleTwistProjectionRegular.scaled_exp_surjective_Ico m z
  rw [circleCurve_scaled_exp m t ht]
  exact rawCurve_height_abs_le m t ⟨ht.1,ht.2.le⟩

theorem oldCurve_heightCutoff (m : ℕ) (z : Circle) : heightCutoff (circleCurve m z 2) = 1 := by
  have h := abs_le.mp (oldCurve_height_abs_le m z)
  exact heightCutoff_eq_one ⟨by linarith [h.1],by linarith [h.2]⟩

theorem oldLeftStrand_mem_core (m : ℕ) (i : Fin 2) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    TwoBoxFamilyCoordinates.oldBoxStrand m 0 i s ∈ leftCore m := by
  have hx : TwoBoxFamilyCoordinates.oldBoxStrand m 0 i s 0 = width m*s := by
    simp [TwoBoxFamilyCoordinates.oldBoxStrand, DoubleTwistCrossingIndex.physicalTranslation,
      strand, TwoBoxFamilyCoordinates.normalizedClock_eq]
  have hy : |TwoBoxFamilyCoordinates.oldBoxStrand m 0 i s 1| ≤ 1 := by
    simpa [TwoBoxFamilyCoordinates.oldBoxStrand, DoubleTwistCrossingIndex.physicalTranslation] using
      strand_transverse_abs_le (fullPhase m) i (NormalizedIntegerTangle.sourceClock (2*m) s)
  have hz : |TwoBoxFamilyCoordinates.oldBoxStrand m 0 i s 2| ≤ 1 := by
    simpa [TwoBoxFamilyCoordinates.oldBoxStrand, DoubleTwistCrossingIndex.physicalTranslation] using
      strand_height_abs_le (fullPhase m) i (NormalizedIntegerTangle.sourceClock (2*m) s)
  refine ⟨?_,abs_le.mp hy,abs_le.mp hz⟩
  rw [hx]
  have hw := (TwoBoxFamilyCoordinates.width_positive m).le
  exact ⟨mul_nonneg hw hs.1,by nlinarith [hs.2]⟩

/-- Entire compact K0/K1 source intervals are inside the actual motion's core. -/
theorem oldCircle_K_mem_core (m : ℕ) (i : Fin 2) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    circleCurve m (Circle.exp (2*Real.pi/period m*TwoBoxFamilyCoordinates.oldBoxClock m 0 i s))
      ∈ leftCore m := by
  rw [TwoBoxFamilyCoordinates.oldCircle_box m 0 i hs]
  exact oldLeftStrand_mem_core m i hs

/-- Literal intermediate actual space curve, obtained by the proved global flow. -/
def leftFamily (m : ℕ) (q : ℝ × Circle) : R3 := leftMotion m q.1 (circleCurve m q.2)

theorem leftFamily_smooth (m : ℕ) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,R3) ∞ (leftFamily m) := by
  change ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,R3) ∞
    (fun q : ℝ×Circle => normedTimeDependentFlow (leftField m) (leftField_smooth m)
      (leftField_compact m) q.1 (circleCurve m q.2))
  have ho : ContMDiff (𝓡 1) 𝓘(ℝ,R3) ∞ (circleCurve m) :=
    (DoubleTwistEmbedding.circleCurve_isSmoothEmbedding m).contMDiff
  have ht : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,ℝ) ∞
      (fun q : ℝ×Circle => q.1) := contMDiff_fst
  have hs : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) (𝓡 1) ∞
      (fun q : ℝ×Circle => q.2) := contMDiff_snd
  have hp : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 1)) 𝓘(ℝ,ℝ×R3) ∞
      (fun q : ℝ×Circle => (q.1,circleCurve m q.2)) :=
    (contMDiff_prod_module_iff (fun q : ℝ×Circle => (q.1,circleCurve m q.2))).mpr
      ⟨ht,ho.comp hs⟩
  exact (normedTimeDependentFlow_contDiff (leftField m) (leftField_smooth m)
    (leftField_compact m)).comp_contMDiff hp

theorem leftFamily_embedding (m : ℕ) (t : ℝ) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ,R3) ∞ (fun z => leftFamily m (t,z)) :=
  ⟨(DoubleTwistEmbedding.circleCurve_isSmoothEmbedding m).isImmersion.comp_diffeomorph
      (leftMotion m t),
    (leftMotion m t).toHomeomorph.isEmbedding.comp
      (DoubleTwistEmbedding.circleCurve_isSmoothEmbedding m).isEmbedding⟩

@[simp] theorem leftFamily_zero (m : ℕ) (z : Circle) : leftFamily m (0,z) = circleCurve m z := by
  simp [leftFamily]

theorem leftFamily_height (m : ℕ) (t : ℝ) (z : Circle) :
    leftFamily m (t,z) 2 = circleCurve m z 2 := leftMotion_z m t _

theorem leftFamily_height_abs_le (m : ℕ) (t : ℝ) (z : Circle) :
    |leftFamily m (t,z) 2| ≤ 1 := by
  rw [leftFamily_height]
  exact oldCurve_height_abs_le m z

/-- Actual whole compact K0 and K1 equality with the frozen affine map. -/
theorem leftFamily_K_box (m : ℕ) (i : Fin 2) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    leftFamily m (1,Circle.exp (2*Real.pi/period m*TwoBoxFamilyCoordinates.oldBoxClock m 0 i s)) =
      TwoBoxFamilyCoordinates.leftAffine m
        (circleCurve m (Circle.exp (2*Real.pi/period m*TwoBoxFamilyCoordinates.oldBoxClock m 0 i s))) :=
  leftMotion_core_final m (oldCircle_K_mem_core m i hs)

/-- A literal comparison on both compact K boxes, without a whole-new-family claim. -/
theorem leftFamily_K_box_new (m : ℕ) (i : Fin 2) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    leftFamily m (1,Circle.exp (2*Real.pi/period m*TwoBoxFamilyCoordinates.oldBoxClock m 0 i s)) =
      TwoBoxClosedCurve.circleCurve (IntegerTwistTangle.decreasingWord m)
        (IntegerTwistTangle.decreasingWord m)
        (Circle.exp (2*Real.pi/28*TwoBoxFamilyCoordinates.newBoxClock 0 i s)) := by
  rw [leftFamily_K_box m i hs]
  exact TwoBoxFamilyCoordinates.leftAffine_oldCircle_box m i hs

/-- Native old-clock caller over the entire compact K source interval. -/
theorem leftFamily_K_source_interval (m : ℕ) (i : Fin 2) {t : ℝ}
    (ht : t ∈ Icc (boxStart m (DoubleTwistCrossingIndex.physicalBoxTraversal 0 i))
      (boxStart m (DoubleTwistCrossingIndex.physicalBoxTraversal 0 i)+width m)) :
    leftFamily m (1,Circle.exp (2*Real.pi/period m*t)) =
      TwoBoxFamilyCoordinates.leftAffine m (circleCurve m (Circle.exp (2*Real.pi/period m*t))) := by
  have h := leftFamily_K_box m i
    (TwoBoxFamilyCoordinates.normalizedBoxSource_mem m 0 i ht)
  simpa only [TwoBoxFamilyCoordinates.oldBoxClock_normalizedBoxSource] using h

/-- The whole actual L0/L1 boxes stay fixed at every real time. -/
theorem leftFamily_L_box_fixed (m : ℕ) (i : Fin 2) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) :
    leftFamily m (t,Circle.exp (2*Real.pi/period m*TwoBoxFamilyCoordinates.oldBoxClock m 1 i s)) =
      circleCurve m (Circle.exp (2*Real.pi/period m*TwoBoxFamilyCoordinates.oldBoxClock m 1 i s)) := by
  apply leftMotion_fixed_right
  rw [TwoBoxFamilyCoordinates.oldCircle_box m 1 i hs]
  have hx : TwoBoxFamilyCoordinates.oldBoxStrand m 1 i s 0 = width m+4+width m*s := by
    simp [TwoBoxFamilyCoordinates.oldBoxStrand, DoubleTwistCrossingIndex.physicalTranslation,
      strand, TwoBoxFamilyCoordinates.normalizedClock_eq]
    ring
  rw [hx]
  have hw := mul_nonneg (TwoBoxFamilyCoordinates.width_positive m).le hs.1
  linarith

/-- Actual intermediate native space embedding; no embedding witness is an input. -/
def leftSpaceEmbedding (m : ℕ) (t : ℝ) : TauCeti.SmoothCircleEmbedding 𝓘(ℝ,R3) R3 :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (fun z => leftFamily m (t,z)) (leftFamily_embedding m t)

/-- The intermediate knot uses the fixed explicit positive sphere chart. -/
def leftRepresentative (m : ℕ) (t : ℝ) : KnotType.Representative :=
  OrientedDoubleTwistEmbedding.representativeOfSpaceEmbedding (leftSpaceEmbedding m t)

@[simp] theorem leftRepresentative_apply (m : ℕ) (t : ℝ) (z : Circle) :
    leftRepresentative m t z = Geometry.OrientedSphereChart.embedding (leftFamily m (t,z)) := rfl

def leftKnot (m : ℕ) (t : ℝ) : KnotType.Knot := KnotType.mk (leftRepresentative m t)

theorem leftRepresentative_zero (m : ℕ) :
    leftRepresentative m 0 = OrientedDoubleTwistEmbedding.actualRepresentative m := by
  apply TauCeti.SmoothEmbedding.ext
  intro z
  simp [OrientedDoubleTwistEmbedding.actualRepresentative_apply]

@[simp] theorem leftKnot_zero (m : ℕ) : leftKnot m 0 = OrientedDoubleTwistEmbedding.actualKnot m := by
  rw [leftKnot,leftRepresentative_zero]
  rfl

/-- Positive-chart ambient equivalence only to the actual intermediate flow image. -/
theorem leftRepresentative_endpoint_ambientEquiv (m : ℕ) :
    KnotType.AmbientEquiv (OrientedDoubleTwistEmbedding.actualRepresentative m) (leftRepresentative m 1) := by
  apply Geometry.PositiveDiagramRealization.ambientEquiv_of_positiveChartIsotopy
    (leftFamily m) (leftFamily_smooth m) (fun t _ => leftFamily_embedding m t)
  · intro z
    simp [OrientedDoubleTwistEmbedding.actualRepresentative_apply]
  · intro z
    rfl

theorem leftKnot_one_eq_actual (m : ℕ) :
    leftKnot m 1 = OrientedDoubleTwistEmbedding.actualKnot m := by
  exact ((KnotType.mk_eq_mk_iff _ _).2 (leftRepresentative_endpoint_ambientEquiv m)).symm

end KnotHolonomy.Family.TwoBoxLeftBoxMotion







