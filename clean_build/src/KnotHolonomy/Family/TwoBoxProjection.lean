import KnotHolonomy.Family.TwoBoxClosedCurve
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Actual planar projection of the independent word-generated two-box circle.
Physical axes are x right, y up, and larger z over. The second box is the
pure quarter-turn with unchanged z. No old-family isotopy or named Conway
identification is an input. -/

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

namespace KnotHolonomy.Family.TwoBoxProjection

open IntegerTwistTangle NormalizedIntegerTangle SmoothTwistBox TwoBoxTangleClosure
open TwoBoxNumeratorCaps TwoBoxClosedCurve
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Geometry

/-- The actual xy projection in the shared physical coordinate frame. -/
def project (p : SphereChart.R3) : Plane := ![p 0, p 1]

theorem project_smooth : ContDiff ℝ ∞ project := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact contDiff_apply ℝ ℝ 0
  · exact contDiff_apply ℝ ℝ 1

theorem project_eq_iff (p q : SphereChart.R3) :
    project p = project q ↔ p 0 = q 0 ∧ p 1 = q 1 := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1⟩
  · intro h
    ext j
    fin_cases j <;> simp [project, h.1, h.2]

theorem eq_of_project_eq {p q : SphereChart.R3}
    (hp : p 2 = 0) (hq : q 2 = 0) (h : project p = project q) : p = q := by
  rcases project_eq_iff p q |>.mp h with ⟨h0, h1⟩
  ext j
  fin_cases j
  · exact h0
  · exact h1
  · exact hp.trans hq.symm

/-- Literal projected plane curve of the independent actual space embedding. -/
def projectedPlane {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) : Circle → Plane :=
  project ∘ TwoBoxClosedCurve.circleCurve u v

/-- Actual z-coordinate, with its physical over convention. -/
def height {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) (x : Circle) : ℝ :=
  TwoBoxClosedCurve.circleCurve u v x 2

theorem projectedPlane_smooth {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) :
    ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ (projectedPlane u v) :=
  project_smooth.contMDiff.comp (data u v).circleCurve_smooth

/-- The actual completed signed half-turns before a cell. -/
def prefixCount {N : ℕ} (w : Word N) (j : Fin N) : ℤ :=
  ∑ r : Fin N, if r.val < j.val then HalfTurn.count (w r) else 0

/-- The actual sign of the incoming planar radial frame of a cell. -/
def prefixFactor {N : ℕ} (w : Word N) (j : Fin N) : ℝ :=
  Real.cos (Real.pi * (prefixCount w j : ℝ))

theorem prefix_sin_zero {N : ℕ} (w : Word N) (j : Fin N) :
    Real.sin (Real.pi * (prefixCount w j : ℝ)) = 0 := by
  simpa only [mul_comm] using Real.sin_int_mul_pi (prefixCount w j)

theorem prefixFactor_sq {N : ℕ} (w : Word N) (j : Fin N) :
    prefixFactor w j ^ 2 = 1 := by
  have h := Real.sin_sq_add_cos_sq (Real.pi * (prefixCount w j : ℝ))
  rw [prefix_sin_zero, zero_pow (by decide), zero_add] at h
  exact h

theorem prefixFactor_ne_zero {N : ℕ} (w : Word N) (j : Fin N) :
    prefixFactor w j ≠ 0 := by
  intro h
  have hs := prefixFactor_sq w j
  rw [h] at hs
  norm_num at hs

/-- Exact word composition on one actual half-turn cell. -/
theorem phase_on_cell {N : ℕ} (w : Word N) (j : Fin N) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    phase w ((j.val : ℝ) + t) =
      Real.pi * (prefixCount w j : ℝ) +
        Real.pi * HalfTurn.coefficient (w j) * Real.smoothTransition t := by
  have hterm (r : Fin N) :
      HalfTurn.coefficient (w r) *
        Real.smoothTransition ((j.val : ℝ) + t - (r.val : ℝ)) =
      (if r.val < j.val then HalfTurn.coefficient (w r) else 0) +
      (if r = j then HalfTurn.coefficient (w j) * Real.smoothTransition t else 0) := by
    by_cases hr : r.val < j.val
    · have hrj : r ≠ j := by intro he; subst r; omega
      have hjr : (r.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hr
      rw [Real.smoothTransition.one_of_one_le (by linarith [ht.1])]
      simp only [ite_eq_left hr, ite_eq_right hrj, mul_one, add_zero]
    · by_cases hrj : r = j
      · subst r
        rw [show (j.val : ℝ) + t - j.val = t by ring]
        simp
      · have hjr : (j.val : ℝ) + 1 ≤ (r.val : ℝ) := by
          have : j.val < r.val := by
            have hv : r.val ≠ j.val := by intro hv; exact hrj (Fin.ext hv)
            omega
          exact_mod_cast this
        rw [Real.smoothTransition.zero_of_nonpos (by linarith [ht.2])]
        simp only [ite_eq_right hr, ite_eq_right hrj, mul_zero, add_zero]
  have hp :
      (∑ r : Fin N, if r.val < j.val then HalfTurn.coefficient (w r) else 0) =
        (prefixCount w j : ℝ) := by
    simp [prefixCount, Int.cast_sum, HalfTurn.coefficient_eq_cast]
  unfold phase
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, hp]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left]
  ring

theorem cos_phase_on_cell {N : ℕ} (w : Word N) (j : Fin N) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.cos (phase w ((j.val : ℝ) + t)) =
      prefixFactor w j * Real.cos (Real.pi * Real.smoothTransition t) := by
  rw [phase_on_cell w j t ht, Real.cos_add, prefix_sin_zero]
  simp only [zero_mul, sub_zero]
  unfold prefixFactor
  cases h : w j <;>
    simp only [HalfTurn.coefficient, mul_neg_one, neg_mul, Real.cos_neg,
      mul_one]

theorem cos_phase_on_cell_zero_iff {N : ℕ} (w : Word N) (j : Fin N) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.cos (phase w ((j.val : ℝ) + t)) = 0 ↔ t = 1/2 := by
  rw [cos_phase_on_cell w j t ht, mul_eq_zero]
  simp only [prefixFactor_ne_zero, false_or, TwistCrossings.cos_smoothTransition_zero_iff]

theorem cos_totalAngle_ne_zero {N : ℕ} (w : Word N) :
    Real.cos (totalAngle w) ≠ 0 := by
  have hs : Real.sin (totalAngle w) = 0 := by
    simpa only [totalAngle, mul_comm] using Real.sin_int_mul_pi (signedCount w)
  have hp := Real.sin_sq_add_cos_sq (totalAngle w)
  rw [hs, zero_pow (by decide), zero_add] at hp
  intro h
  rw [h] at hp
  norm_num at hp

theorem phase_cos_root_bounds {N : ℕ} (w : Word N) {s : ℝ}
    (hz : Real.cos (phase w s) = 0) : 0 < s ∧ s < (N : ℝ) := by
  constructor
  · by_contra hn
    rw [phase_left_collar w (le_of_not_gt hn), Real.cos_zero] at hz
    norm_num at hz
  · by_contra hn
    rw [phase_right_collar w (le_of_not_gt hn)] at hz
    exact cos_totalAngle_ne_zero w hz

/-- Actual exhaustive word root list, not a supplied crossing-set field. -/
theorem cos_phase_zero_iff {N : ℕ} (w : Word N) (s : ℝ) :
    Real.cos (phase w s) = 0 ↔ ∃ j : Fin N, s = (j.val : ℝ) + 1/2 := by
  constructor
  · intro hz
    have hb := phase_cos_root_bounds w hz
    let a : ℕ := ⌊s⌋₊
    have ha : a < N := (Nat.floor_lt hb.1.le).mpr hb.2
    let j : Fin N := ⟨a, ha⟩
    let t : ℝ := s - (a : ℝ)
    have hlo := Nat.floor_le hb.1.le
    have hhi := Nat.lt_floor_add_one s
    change (a : ℝ) ≤ s at hlo
    change s < (a : ℝ) + 1 at hhi
    have ht : t ∈ Icc (0 : ℝ) 1 := by dsimp [t]; constructor <;> linarith
    have he : s = (j.val : ℝ) + t := by dsimp [j, t]; ring
    rw [he] at hz
    have hm := (cos_phase_on_cell_zero_iff w j t ht).mp hz
    exact ⟨j, by rw [he, hm]⟩
  · rintro ⟨j, rfl⟩
    exact (cos_phase_on_cell_zero_iff w j (1/2) (by norm_num)).mpr rfl

/-- Actual normalized source parameter of one physical cell crossing. -/
def cellSource (N : ℕ) (j : Fin N) : ℝ := ((j.val : ℝ) + 3/2) / ((N : ℝ) + 2)

theorem cellSource_clock (N : ℕ) (j : Fin N) :
    sourceClock N (cellSource N j) = (j.val : ℝ) + 1/2 := by
  have hd : (N : ℝ) + 2 ≠ 0 := by positivity
  dsimp [sourceClock, cellSource]
  field_simp
  ring

theorem cellSource_mem_Ioo (N : ℕ) (j : Fin N) : cellSource N j ∈ Ioo (0 : ℝ) 1 := by
  have hj : (j.val : ℝ) < (N : ℝ) := by exact_mod_cast j.isLt
  have hd : 0 < (N : ℝ) + 2 := by positivity
  unfold cellSource
  constructor
  · exact div_pos (by positivity) hd
  · apply (div_lt_one hd).mpr
    linarith

theorem cellSource_injective (N : ℕ) : Injective (cellSource N) := by
  intro j l he
  have hc := congrArg (sourceClock N) he
  rw [cellSource_clock, cellSource_clock] at hc
  apply Fin.ext
  exact_mod_cast (show (j.val : ℝ) = l.val by linarith)

/-- Exact normalized cosine roots for every actual finite signed word. -/
theorem normalized_cos_zero_iff {N : ℕ} (w : Word N) (s : ℝ) :
    Real.cos (normalizedPhase w s) = 0 ↔ ∃ j : Fin N, s = cellSource N j := by
  rw [normalizedPhase, cos_phase_zero_iff]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have he := cellSource_clock N j
    dsimp [sourceClock] at hj he
    have hd : 0 < (N : ℝ) + 2 := by positivity
    nlinarith
  · rintro ⟨j, rfl⟩
    exact ⟨j, cellSource_clock N j⟩


/-- The actual label-zero height at one physical word crossing. -/
def cellHeight {N : ℕ} (w : Word N) (j : Fin N) : ℝ :=
  prefixFactor w j * HalfTurn.coefficient (w j)

theorem cellHeight_sq {N : ℕ} (w : Word N) (j : Fin N) :
    cellHeight w j ^ 2 = 1 := by
  rw [cellHeight, mul_pow, prefixFactor_sq, HalfTurn.coefficient_sq, one_mul]

theorem cellHeight_ne_zero {N : ℕ} (w : Word N) (j : Fin N) :
    cellHeight w j ≠ 0 := by
  intro h
  have hs := cellHeight_sq w j
  rw [h] at hs
  norm_num at hs

theorem sin_phase_cell_midpoint {N : ℕ} (w : Word N) (j : Fin N) :
    Real.sin (phase w ((j.val : ℝ) + 1/2)) = cellHeight w j := by
  rw [phase_on_cell w j (1/2) (by norm_num), Real.sin_add, prefix_sin_zero]
  rw [(TwistCrossings.smoothTransition_midpoint_iff (1/2)).mpr rfl]
  simp only [zero_mul, zero_add]
  unfold cellHeight prefixFactor
  cases h : w j
  · simp only [HalfTurn.coefficient]
    rw [show Real.pi * (-1 : ℝ) * (1/2) = -(Real.pi/2) by ring,
      Real.sin_neg, Real.sin_pi_div_two]
  · simp only [HalfTurn.coefficient]
    rw [show Real.pi * (1 : ℝ) * (1/2) = Real.pi/2 by ring,
      Real.sin_pi_div_two]

/-- The actual phase derivative of a signed word at its cell midpoint. -/
theorem phase_hasDerivAt_cell_midpoint {N : ℕ} (w : Word N) (j : Fin N) :
    HasDerivAt (phase w) (2 * Real.pi * HalfTurn.coefficient (w j))
      ((j.val : ℝ) + 1/2) := by
  let a : ℝ := (j.val : ℝ) + 1/2
  have hs : HasDerivAt (fun s : ℝ => s - (j.val : ℝ)) 1 a :=
    (hasDerivAt_id a).sub_const _
  have hh : HasDerivAt (fun s : ℝ => Real.smoothTransition (s - (j.val : ℝ))) 2 a := by
    have h := TwistCrossings.hasDerivAt_smoothTransition_midpoint.scomp_of_eq a hs
      (by dsimp [a]; ring)
    simpa only [one_smul, Function.comp_def] using! h
  have hd : HasDerivAt
      (fun s : ℝ => Real.pi * (prefixCount w j : ℝ) +
        Real.pi * HalfTurn.coefficient (w j) * Real.smoothTransition (s - (j.val : ℝ)))
      (2 * Real.pi * HalfTurn.coefficient (w j)) a := by
    convert (hh.const_mul (Real.pi * HalfTurn.coefficient (w j))).const_add
      (Real.pi * (prefixCount w j : ℝ)) using 1
    ring
  apply hd.congr_of_eventuallyEq
  have he : Ioo (j.val : ℝ) ((j.val : ℝ) + 1) ∈ 𝓝 a :=
    Ioo_mem_nhds (by dsimp [a]; linarith) (by dsimp [a]; linarith)
  filter_upwards [he] with s hs
  have ht : s - (j.val : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h := phase_on_cell w j (s - j.val) ht
  rwa [show (j.val : ℝ) + (s - j.val) = s by ring] at h

theorem normalizedPhase_hasDerivAt_cell {N : ℕ} (w : Word N) (j : Fin N) :
    HasDerivAt (normalizedPhase w)
      (2 * Real.pi * HalfTurn.coefficient (w j) * ((N : ℝ) + 2)) (cellSource N j) := by
  have hclock : HasDerivAt (sourceClock N) ((N : ℝ) + 2) (cellSource N j) := by
    change HasDerivAt (fun s : ℝ => ((N : ℝ) + 2) * s - 1) _ _
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id (cellSource N j)).const_mul ((N : ℝ) + 2)).sub_const 1
  have h := (phase_hasDerivAt_cell_midpoint w j).scomp_of_eq (cellSource N j) hclock
    (cellSource_clock N j).symm
  simpa only [normalizedPhase, Function.comp_def, mul_comm] using! h

theorem cos_normalizedPhase_cell {N : ℕ} (w : Word N) (j : Fin N) :
    Real.cos (normalizedPhase w (cellSource N j)) = 0 :=
  (normalized_cos_zero_iff w _).mpr ⟨j, rfl⟩

theorem sin_normalizedPhase_cell {N : ℕ} (w : Word N) (j : Fin N) :
    Real.sin (normalizedPhase w (cellSource N j)) = cellHeight w j := by
  rw [normalizedPhase, cellSource_clock, sin_phase_cell_midpoint]

theorem normalizedMap_cell {N : ℕ} (w : Word N) (j : Fin N) (i : Fin 2) :
    normalizedMap w i (cellSource N j) =
      ![2 * cellSource N j - 1, 0, strandSign i * cellHeight w j] := by
  simp [normalizedMap, cos_normalizedPhase_cell, sin_normalizedPhase_cell]

/-- Generic literal projected first-box collisions. -/
theorem project_leftBox_eq_iff {N : ℕ} (w : Word N) (i j : Fin 2) (s t : ℝ) :
    project (leftBox w i s) = project (leftBox w j t) ↔
      s = t ∧ (i = j ∨ Real.cos (normalizedPhase w s) = 0) := by
  constructor
  · intro h
    have hc := (project_eq_iff _ _).mp h
    have he : s = t := by
      have h0 := hc.1
      simp only [leftBox, leftPlacement, normalizedMap, Matrix.cons_val_zero] at h0
      linarith
    subst t
    refine ⟨rfl, ?_⟩
    by_cases hij : i = j
    · exact Or.inl hij
    · right
      have h1 := hc.2
      simp [leftBox, leftPlacement, normalizedMap] at h1
      rcases h1 with hsg | hz
      · exact False.elim (hij (strandSign_injective hsg))
      · exact hz
  · rintro ⟨rfl, hij | hz⟩
    · rw [hij]
    · ext l
      fin_cases l
      · rfl
      · simp [project, leftBox, leftPlacement, normalizedMap, hz]

theorem project_rightBox_eq_iff {N : ℕ} (w : Word N) (i j : Fin 2) (s t : ℝ) :
    project (rightBox w i s) = project (rightBox w j t) ↔
      s = t ∧ (i = j ∨ Real.cos (normalizedPhase w s) = 0) := by
  constructor
  · intro h
    have hc := (project_eq_iff _ _).mp h
    have he : s = t := by
      have h1 := hc.2
      simp [rightBox, rightPlacement, normalizedMap] at h1
      linarith
    subst t
    refine ⟨rfl, ?_⟩
    by_cases hij : i = j
    · exact Or.inl hij
    · right
      have h0 := hc.1
      simp only [rightBox, rightPlacement, normalizedMap, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h0
      have hh : (strandSign i - strandSign j) * Real.cos (normalizedPhase w s) = 0 := by
        nlinarith
      rcases mul_eq_zero.mp hh with hsg | hz
      · exact False.elim (hij (strandSign_injective (sub_eq_zero.mp hsg)))
      · exact hz
  · rintro ⟨rfl, hij | hz⟩
    · rw [hij]
    · ext l
      fin_cases l <;> simp [project, rightBox, rightPlacement, normalizedMap, hz]

/-- Exact two-box cell indices; no named Conway interpretation is attached. -/
abbrev CrossingIndex (n k : ℕ) := Fin (2*n) ⊕ Fin (2*k)

def crossingClock {n k : ℕ} (q : CrossingIndex n k) (i : Fin 2) : ℝ :=
  match q with
  | .inl j => if i = 0 then cellSource (2*n) j else 7 - cellSource (2*n) j
  | .inr j => if i = 0 then 4 - cellSource (2*k) j else 17 + cellSource (2*k) j

def crossingSource {n k : ℕ} (q : CrossingIndex n k) (i : Fin 2) : Circle :=
  Circle.exp (2 * Real.pi / 28 * crossingClock q i)

def crossingPlane {n k : ℕ} (q : CrossingIndex n k) : Plane :=
  match q with
  | .inl j => ![-4 + 2 * cellSource (2*n) j, 0]
  | .inr j => ![3, 2 * cellSource (2*k) j - 1]

def crossingHeight {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (q : CrossingIndex n k) : ℝ :=
  match q with
  | .inl j => cellHeight u j
  | .inr j => cellHeight v j

theorem crossingHeight_sq {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (q : CrossingIndex n k) : crossingHeight u v q ^ 2 = 1 := by
  cases q <;> exact cellHeight_sq _ _

theorem crossingClock_mem_Ico {n k : ℕ} (q : CrossingIndex n k) (i : Fin 2) :
    crossingClock q i ∈ Ico (0 : ℝ) 28 := by
  cases q with
  | inl j =>
    have hj := cellSource_mem_Ioo (2*n) j
    fin_cases i <;> dsimp [crossingClock] <;> constructor <;> linarith [hj.1, hj.2]
  | inr j =>
    have hj := cellSource_mem_Ioo (2*k) j
    fin_cases i <;> dsimp [crossingClock] <;> constructor <;> linarith [hj.1, hj.2]



private theorem left_endpoint_height {N : ℕ} (w : Word N) (i : Fin 2) {t : ℝ}
    (ht : t = 0 ∨ t = 1) : leftBox w i t 2 = 0 := by
  rcases ht with ht | ht
  · subst t; rw [leftBox_left_endpoint]; rfl
  · subst t; rw [leftBox_right_endpoint]; rfl

private theorem right_endpoint_height {N : ℕ} (w : Word N) (i : Fin 2) {t : ℝ}
    (ht : t = 0 ∨ t = 1) : rightBox w i t 2 = 0 := by
  rcases ht with ht | ht
  · subst t; rw [rightBox_left_endpoint]; rfl
  · subst t; rw [rightBox_right_endpoint]; rfl

private theorem upper_height_zero (s : ℝ) : upperConnection s 2 = 0 := rfl
private theorem lower_height_zero (s : ℝ) : lowerConnection s 2 = 0 := rfl

/-- Literal height-zero flattening, used only to pass actual xy data to
the already proved geometric rectangle-contact lemmas. -/
def flatten (p : SphereChart.R3) : SphereChart.R3 := ![p 0, p 1, 0]

@[simp] theorem project_flatten (p : SphereChart.R3) : project (flatten p) = project p := rfl

private theorem flat_eq_of_project {f : SphereChart.R3} (hf : f 2 = 0)
    {p : SphereChart.R3} (h : project f = project p) : f = flatten p :=
  eq_of_project_eq hf rfl (h.trans (project_flatten p).symm)

theorem upper_project_left_lift {N : ℕ} (w : Word N) (i : Fin 2) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 2) (ht : t ∈ Icc (0 : ℝ) 1)
    (he : project (upperConnection s) = project (leftBox w i t)) :
    upperConnection s = leftBox w i t := by
  have hc := (project_eq_iff _ _).mp he
  have hu := upperConnection_bounds hs
  have hb := leftBox_bounds w i ht
  have hclock := leftBoxClock_leftBox w i t
  dsimp [leftBoxClock] at hclock
  have ht1 : t = 1 := by linarith [hc.1, hu.1.1, hb.1.2]
  exact eq_of_project_eq (upper_height_zero s)
    (left_endpoint_height w i (Or.inr ht1)) he

theorem upper_project_right_lift {N : ℕ} (w : Word N) (i : Fin 2) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 2) (ht : t ∈ Icc (0 : ℝ) 1)
    (he : project (upperConnection s) = project (rightBox w i t)) :
    upperConnection s = rightBox w i t := by
  have hc := (project_eq_iff _ _).mp he
  have hu := upperConnection_bounds hs
  have hb := rightBox_bounds w i ht
  have hclock := rightBoxClock_rightBox w i t
  dsimp [rightBoxClock] at hclock
  have ht1 : t = 1 := by linarith [hc.2, hu.2.1, hb.2.2]
  exact eq_of_project_eq (upper_height_zero s)
    (right_endpoint_height w i (Or.inr ht1)) he

theorem lower_project_left_lift {N : ℕ} (w : Word N) (i : Fin 2) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 2) (ht : t ∈ Icc (0 : ℝ) 1)
    (he : project (lowerConnection s) = project (leftBox w i t)) :
    lowerConnection s = leftBox w i t := by
  have hc := (project_eq_iff _ _).mp he
  have hl := lowerConnection_bounds hs
  have hb := leftBox_bounds w i ht
  have hclock := leftBoxClock_leftBox w i t
  dsimp [leftBoxClock] at hclock
  have ht1 : t = 1 := by linarith [hc.1, hl.1.1, hb.1.2]
  exact eq_of_project_eq (lower_height_zero s)
    (left_endpoint_height w i (Or.inr ht1)) he

theorem lower_project_right_lift {N : ℕ} (w : Word N) (i : Fin 2) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 2) (ht : t ∈ Icc (0 : ℝ) 1)
    (he : project (lowerConnection s) = project (rightBox w i t)) :
    lowerConnection s = rightBox w i t := by
  have hc := (project_eq_iff _ _).mp he
  have hl := lowerConnection_bounds hs
  have hb := rightBox_bounds w i ht
  have hclock := rightBoxClock_rightBox w i t
  dsimp [rightBoxClock] at hclock
  have ht0 : t = 0 := by linarith [hc.2, hl.2.1, hb.2.1]
  exact eq_of_project_eq (lower_height_zero s)
    (right_endpoint_height w i (Or.inl ht0)) he

theorem top_project_left_lift {N : ℕ} (w : Word N) (i : Fin 2) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 10) (ht : t ∈ Icc (0 : ℝ) 1)
    (he : project (topCap s) = project (leftBox w i t)) :
    topCap s = leftBox w i t := by
  have hb := leftBox_bounds w i ht
  have hf := flat_eq_of_project (topCap_height_zero s) he
  rcases topCap_rectangle_contact hs (x := flatten (leftBox w i t))
    (by change leftBox w i t 0 ∈ Icc (-4 : ℝ) 4
        exact ⟨hb.1.1, by linarith [hb.1.2]⟩) hb.2 hf with hh | hh
  · have hx : leftBox w i t 0 = 4 := hh.2.1
    exact False.elim (by linarith [hb.1.2])
  · have hx : leftBox w i t 0 = -4 := hh.2.1
    have hclock := leftBoxClock_leftBox w i t
    dsimp [leftBoxClock] at hclock
    have ht0 : t = 0 := by linarith
    exact eq_of_project_eq (topCap_height_zero s)
      (left_endpoint_height w i (Or.inl ht0)) he

theorem top_project_right_lift {N : ℕ} (w : Word N) (i : Fin 2) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 10) (ht : t ∈ Icc (0 : ℝ) 1)
    (he : project (topCap s) = project (rightBox w i t)) :
    topCap s = rightBox w i t := by
  have hc := (project_eq_iff _ _).mp he
  have hb := rightBox_bounds w i ht
  have hclock := rightBoxClock_rightBox w i t
  dsimp [rightBoxClock] at hclock
  have ht1 : t = 1 := by linarith [hc.2, topCap_y_ge_one hs, hb.2.2]
  exact eq_of_project_eq (topCap_height_zero s)
    (right_endpoint_height w i (Or.inr ht1)) he

theorem bottom_project_left_lift {N : ℕ} (w : Word N) (i : Fin 2) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 10) (ht : t ∈ Icc (0 : ℝ) 1)
    (he : project (bottomCap s) = project (leftBox w i t)) :
    bottomCap s = leftBox w i t := by
  have hb := leftBox_bounds w i ht
  have hf := flat_eq_of_project (bottomCap_height_zero s) he
  rcases bottomCap_rectangle_contact hs (x := flatten (leftBox w i t))
    (by change leftBox w i t 0 ∈ Icc (-4 : ℝ) 4
        exact ⟨hb.1.1, by linarith [hb.1.2]⟩) hb.2 hf with hh | hh
  · have hx : leftBox w i t 0 = -4 := hh.2.1
    have hclock := leftBoxClock_leftBox w i t
    dsimp [leftBoxClock] at hclock
    have ht0 : t = 0 := by linarith
    exact eq_of_project_eq (bottomCap_height_zero s)
      (left_endpoint_height w i (Or.inl ht0)) he
  · have hx : leftBox w i t 0 = 4 := hh.2.1
    exact False.elim (by linarith [hb.1.2])

theorem bottom_project_right_lift {N : ℕ} (w : Word N) (i : Fin 2) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 10) (ht : t ∈ Icc (0 : ℝ) 1)
    (he : project (bottomCap s) = project (rightBox w i t)) :
    bottomCap s = rightBox w i t := by
  have hc := (project_eq_iff _ _).mp he
  have hb := rightBox_bounds w i ht
  have hclock := rightBoxClock_rightBox w i t
  dsimp [rightBoxClock] at hclock
  have ht0 : t = 0 := by linarith [hc.2, bottomCap_y_le_neg_one hs, hb.2.1]
  exact eq_of_project_eq (bottomCap_height_zero s)
    (right_endpoint_height w i (Or.inl ht0)) he

theorem project_left_ne_right {N M : ℕ} (u : Word N) (v : Word M)
    (i j : Fin 2) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    project (leftBox u i s) ≠ project (rightBox v j t) := by
  intro he
  have hc := (project_eq_iff _ _).mp he
  have hb := leftBox_bounds u i hs
  have hr := rightBox_bounds v j ht
  linarith [hc.1, hb.1.2, hr.1.1]


private theorem projection_reversed_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    1-s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- Two genuine projected crossings have their literal global source clocks. -/
def CrossingClocks (n k : ℕ) (i j : Fin 8) (s t : ℝ) : Prop :=
  ∃ q : CrossingIndex n k,
    (arcOffset i+s = crossingClock q 0 ∧ arcOffset j+t = crossingClock q 1) ∨
    (arcOffset i+s = crossingClock q 1 ∧ arcOffset j+t = crossingClock q 0)

private theorem projected_contact_ordered {n k : ℕ}
    (u : Word (2*n)) (v : Word (2*k)) (i j : Fin 8) (hij : i ≤ j) {s t : ℝ}
    (hs : s ∈ Icc 0 (arcLength i)) (ht : t ∈ Icc 0 (arcLength j))
    (he : project (prescribedArc u v i s) = project (prescribedArc u v j t)) :
    prescribedArc u v i s = prescribedArc u v j t ∨ CrossingClocks n k i j s t := by
  fin_cases i <;> fin_cases j <;> norm_num at hij
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change project (leftBox u 0 s) = project (leftBox u 0 t) at he
    left
    change leftBox u 0 s = leftBox u 0 t
    have hh := (project_leftBox_eq_iff u 0 0 s t).mp he
    rw [hh.1]
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 2 at ht
    change project (leftBox u 0 s) = project (upperConnection t) at he
    left
    change leftBox u 0 s = upperConnection t
    exact (upper_project_left_lift u 0 ht hs he.symm).symm
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change project (leftBox u 0 s) = project (rightBox v 0 (1 - t)) at he
    exact False.elim (project_left_ne_right u v 0 0 hs (projection_reversed_mem ht) he)
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 2 at ht
    change project (leftBox u 0 s) = project (lowerConnection t) at he
    left
    change leftBox u 0 s = lowerConnection t
    exact (lower_project_left_lift u 0 ht hs he.symm).symm
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change project (leftBox u 0 s) = project (leftBox u 1 (1 - t)) at he
    have hh := (project_leftBox_eq_iff u 0 1 s (1 - t)).mp he
    have hz : Real.cos (normalizedPhase u s) = 0 := hh.2.resolve_left (by decide)
    rcases (normalized_cos_zero_iff u s).mp hz with ⟨q, hq⟩
    right
    refine ⟨Sum.inl q, Or.inl ?_⟩
    dsimp [arcOffset, crossingClock]
    constructor <;> linarith [hh.1]
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 10 at ht
    change project (leftBox u 0 s) = project (bottomCap t) at he
    left
    change leftBox u 0 s = bottomCap t
    exact (bottom_project_left_lift u 0 ht hs he.symm).symm
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change project (leftBox u 0 s) = project (rightBox v 1 t) at he
    exact False.elim (project_left_ne_right u v 0 1 hs ht he)
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 10 at ht
    change project (leftBox u 0 s) = project (topCap t) at he
    left
    change leftBox u 0 s = topCap t
    exact (top_project_left_lift u 0 ht hs he.symm).symm
  · change s ∈ Icc (0 : ℝ) 2 at hs
    change t ∈ Icc (0 : ℝ) 2 at ht
    change project (upperConnection s) = project (upperConnection t) at he
    left
    change upperConnection s = upperConnection t
    exact eq_of_project_eq (upper_height_zero s) (upper_height_zero t) he
  · change s ∈ Icc (0 : ℝ) 2 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change project (upperConnection s) = project (rightBox v 0 (1 - t)) at he
    left
    change upperConnection s = rightBox v 0 (1 - t)
    exact upper_project_right_lift v 0 hs (projection_reversed_mem ht) he
  · change s ∈ Icc (0 : ℝ) 2 at hs
    change t ∈ Icc (0 : ℝ) 2 at ht
    change project (upperConnection s) = project (lowerConnection t) at he
    left
    change upperConnection s = lowerConnection t
    exact eq_of_project_eq (upper_height_zero s) (lower_height_zero t) he
  · change s ∈ Icc (0 : ℝ) 2 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change project (upperConnection s) = project (leftBox u 1 (1 - t)) at he
    left
    change upperConnection s = leftBox u 1 (1 - t)
    exact upper_project_left_lift u 1 hs (projection_reversed_mem ht) he
  · change s ∈ Icc (0 : ℝ) 2 at hs
    change t ∈ Icc (0 : ℝ) 10 at ht
    change project (upperConnection s) = project (bottomCap t) at he
    left
    change upperConnection s = bottomCap t
    exact eq_of_project_eq (upper_height_zero s) (bottomCap_height_zero t) he
  · change s ∈ Icc (0 : ℝ) 2 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change project (upperConnection s) = project (rightBox v 1 t) at he
    left
    change upperConnection s = rightBox v 1 t
    exact upper_project_right_lift v 1 hs ht he
  · change s ∈ Icc (0 : ℝ) 2 at hs
    change t ∈ Icc (0 : ℝ) 10 at ht
    change project (upperConnection s) = project (topCap t) at he
    left
    change upperConnection s = topCap t
    exact eq_of_project_eq (upper_height_zero s) (topCap_height_zero t) he
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change project (rightBox v 0 (1 - s)) = project (rightBox v 0 (1 - t)) at he
    left
    change rightBox v 0 (1 - s) = rightBox v 0 (1 - t)
    have hh := (project_rightBox_eq_iff v 0 0 (1 - s) (1 - t)).mp he
    rw [hh.1]
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 2 at ht
    change project (rightBox v 0 (1 - s)) = project (lowerConnection t) at he
    left
    change rightBox v 0 (1 - s) = lowerConnection t
    exact (lower_project_right_lift v 0 ht (projection_reversed_mem hs) he.symm).symm
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change project (rightBox v 0 (1 - s)) = project (leftBox u 1 (1 - t)) at he
    exact False.elim (project_left_ne_right u v 1 0 (projection_reversed_mem ht) (projection_reversed_mem hs) he.symm)
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 10 at ht
    change project (rightBox v 0 (1 - s)) = project (bottomCap t) at he
    left
    change rightBox v 0 (1 - s) = bottomCap t
    exact (bottom_project_right_lift v 0 ht (projection_reversed_mem hs) he.symm).symm
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change project (rightBox v 0 (1 - s)) = project (rightBox v 1 t) at he
    have hh := (project_rightBox_eq_iff v 0 1 (1 - s) t).mp he
    have hz : Real.cos (normalizedPhase v (1 - s)) = 0 := hh.2.resolve_left (by decide)
    rcases (normalized_cos_zero_iff v (1 - s)).mp hz with ⟨q, hq⟩
    right
    refine ⟨Sum.inr q, Or.inl ?_⟩
    dsimp [arcOffset, crossingClock]
    constructor <;> linarith [hh.1]
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 10 at ht
    change project (rightBox v 0 (1 - s)) = project (topCap t) at he
    left
    change rightBox v 0 (1 - s) = topCap t
    exact (top_project_right_lift v 0 ht (projection_reversed_mem hs) he.symm).symm
  · change s ∈ Icc (0 : ℝ) 2 at hs
    change t ∈ Icc (0 : ℝ) 2 at ht
    change project (lowerConnection s) = project (lowerConnection t) at he
    left
    change lowerConnection s = lowerConnection t
    exact eq_of_project_eq (lower_height_zero s) (lower_height_zero t) he
  · change s ∈ Icc (0 : ℝ) 2 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change project (lowerConnection s) = project (leftBox u 1 (1 - t)) at he
    left
    change lowerConnection s = leftBox u 1 (1 - t)
    exact lower_project_left_lift u 1 hs (projection_reversed_mem ht) he
  · change s ∈ Icc (0 : ℝ) 2 at hs
    change t ∈ Icc (0 : ℝ) 10 at ht
    change project (lowerConnection s) = project (bottomCap t) at he
    left
    change lowerConnection s = bottomCap t
    exact eq_of_project_eq (lower_height_zero s) (bottomCap_height_zero t) he
  · change s ∈ Icc (0 : ℝ) 2 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change project (lowerConnection s) = project (rightBox v 1 t) at he
    left
    change lowerConnection s = rightBox v 1 t
    exact lower_project_right_lift v 1 hs ht he
  · change s ∈ Icc (0 : ℝ) 2 at hs
    change t ∈ Icc (0 : ℝ) 10 at ht
    change project (lowerConnection s) = project (topCap t) at he
    left
    change lowerConnection s = topCap t
    exact eq_of_project_eq (lower_height_zero s) (topCap_height_zero t) he
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change project (leftBox u 1 (1 - s)) = project (leftBox u 1 (1 - t)) at he
    left
    change leftBox u 1 (1 - s) = leftBox u 1 (1 - t)
    have hh := (project_leftBox_eq_iff u 1 1 (1 - s) (1 - t)).mp he
    rw [hh.1]
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 10 at ht
    change project (leftBox u 1 (1 - s)) = project (bottomCap t) at he
    left
    change leftBox u 1 (1 - s) = bottomCap t
    exact (bottom_project_left_lift u 1 ht (projection_reversed_mem hs) he.symm).symm
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change project (leftBox u 1 (1 - s)) = project (rightBox v 1 t) at he
    exact False.elim (project_left_ne_right u v 1 1 (projection_reversed_mem hs) ht he)
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 10 at ht
    change project (leftBox u 1 (1 - s)) = project (topCap t) at he
    left
    change leftBox u 1 (1 - s) = topCap t
    exact (top_project_left_lift u 1 ht (projection_reversed_mem hs) he.symm).symm
  · change s ∈ Icc (0 : ℝ) 10 at hs
    change t ∈ Icc (0 : ℝ) 10 at ht
    change project (bottomCap s) = project (bottomCap t) at he
    left
    change bottomCap s = bottomCap t
    exact eq_of_project_eq (bottomCap_height_zero s) (bottomCap_height_zero t) he
  · change s ∈ Icc (0 : ℝ) 10 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change project (bottomCap s) = project (rightBox v 1 t) at he
    left
    change bottomCap s = rightBox v 1 t
    exact bottom_project_right_lift v 1 hs ht he
  · change s ∈ Icc (0 : ℝ) 10 at hs
    change t ∈ Icc (0 : ℝ) 10 at ht
    change project (bottomCap s) = project (topCap t) at he
    left
    change bottomCap s = topCap t
    exact eq_of_project_eq (bottomCap_height_zero s) (topCap_height_zero t) he
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change project (rightBox v 1 s) = project (rightBox v 1 t) at he
    left
    change rightBox v 1 s = rightBox v 1 t
    have hh := (project_rightBox_eq_iff v 1 1 s t).mp he
    rw [hh.1]
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 10 at ht
    change project (rightBox v 1 s) = project (topCap t) at he
    left
    change rightBox v 1 s = topCap t
    exact (top_project_right_lift v 1 ht hs he.symm).symm
  · change s ∈ Icc (0 : ℝ) 10 at hs
    change t ∈ Icc (0 : ℝ) 10 at ht
    change project (topCap s) = project (topCap t) at he
    left
    change topCap s = topCap t
    exact eq_of_project_eq (topCap_height_zero s) (topCap_height_zero t) he

/-- All closed-piece projected contacts are actual spatial contacts or indexed box crossings. -/
theorem prescribedArc_project_contact {n k : ℕ}
    (u : Word (2*n)) (v : Word (2*k)) (i j : Fin 8) {s t : ℝ}
    (hs : s ∈ Icc 0 (arcLength i)) (ht : t ∈ Icc 0 (arcLength j))
    (he : project (prescribedArc u v i s) = project (prescribedArc u v j t)) :
    prescribedArc u v i s = prescribedArc u v j t ∨ CrossingClocks n k i j s t := by
  rcases le_total i j with hij | hji
  · exact projected_contact_ordered u v i j hij hs ht he
  · rcases projected_contact_ordered u v j i hji ht hs he.symm with h | h
    · exact Or.inl h.symm
    · right
      rcases h with ⟨q, h | h⟩
      · exact ⟨q, Or.inr ⟨h.2,h.1⟩⟩
      · exact ⟨q, Or.inl ⟨h.2,h.1⟩⟩

/-- Actual spatial coordinates at an independently generated word crossing. -/
def crossingPosition {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (q : CrossingIndex n k) (i : Fin 2) : SphereChart.R3 :=
  match q with
  | .inl j => ![-4+2*cellSource (2*n) j, 0, strandSign i*cellHeight u j]
  | .inr j => ![3, 2*cellSource (2*k) j-1, strandSign i*cellHeight v j]

/-- The four literal source schedules evaluate to the actual two box strands. -/
theorem circleCurve_crossingSource {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (q : CrossingIndex n k) (i : Fin 2) :
    circleCurve u v (crossingSource q i) = crossingPosition u v q i := by
  cases q with
  | inl j =>
    have hr := cellSource_mem_Ioo (2*n) j
    fin_cases i
    · have h := circleCurve_scaled_exp_arc u v (0 : Fin 8)
        (s := cellSource (2*n) j) ⟨le_of_lt hr.1, le_of_lt hr.2⟩
      have ha : 2*cellSource (2*n) j-1-3 = -4+2*cellSource (2*n) j := by ring
      simpa [arcOffset, prescribedArc, pairIndex, directedBox, crossingSource,
        crossingClock, crossingPosition, leftBox, leftPlacement, normalizedMap_cell,ha] using h
    · have hs : 1-cellSource (2*n) j ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have h := circleCurve_scaled_exp_arc u v (4 : Fin 8) hs
      have he : crossingSource (Sum.inl j : CrossingIndex n k) 1 =
          Circle.exp (2*Real.pi/28*(arcOffset 4+(1-cellSource (2*n) j))) := by
        unfold crossingSource crossingClock
        congr 1
        norm_num [arcOffset]
        ring
      change circleCurve u v (crossingSource (Sum.inl j) 1) =
        crossingPosition u v (Sum.inl j) 1
      rw [he, h]
      have hc : 1-(1-cellSource (2*n) j) = cellSource (2*n) j := by ring
      have ha : 2*cellSource (2*n) j-1-3 = -4+2*cellSource (2*n) j := by ring
      ext l
      fin_cases l <;> simp [prescribedArc, pairIndex, directedBox, crossingPosition, hc,
        leftBox, leftPlacement, normalizedMap_cell,ha]
  | inr j =>
    have hr := cellSource_mem_Ioo (2*k) j
    fin_cases i
    · have hs : 1-cellSource (2*k) j ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have h := circleCurve_scaled_exp_arc u v (2 : Fin 8) hs
      have he : crossingSource (Sum.inr j : CrossingIndex n k) 0 =
          Circle.exp (2*Real.pi/28*(arcOffset 2+(1-cellSource (2*k) j))) := by
        unfold crossingSource crossingClock
        congr 1
        norm_num [arcOffset]
        ring
      change circleCurve u v (crossingSource (Sum.inr j) 0) =
        crossingPosition u v (Sum.inr j) 0
      rw [he, h]
      have hc : 1-(1-cellSource (2*k) j) = cellSource (2*k) j := by ring
      simp [prescribedArc, pairIndex, directedBox, crossingPosition, hc,
        rightBox, rightPlacement, normalizedMap_cell]
    · have h := circleCurve_scaled_exp_arc u v (6 : Fin 8)
        (s := cellSource (2*k) j) ⟨le_of_lt hr.1, le_of_lt hr.2⟩
      simpa [arcOffset, prescribedArc, pairIndex, directedBox, crossingSource,
        crossingClock, crossingPosition, rightBox, rightPlacement, normalizedMap_cell] using h

theorem projectedPlane_crossingSource {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (q : CrossingIndex n k) (i : Fin 2) :
    projectedPlane u v (crossingSource q i) = crossingPlane q := by
  unfold projectedPlane
  dsimp only [Function.comp_def]
  rw [circleCurve_crossingSource]
  cases q <;> rfl

theorem height_crossingSource {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (q : CrossingIndex n k) (i : Fin 2) :
    height u v (crossingSource q i) = strandSign i*crossingHeight u v q := by
  unfold height
  rw [circleCurve_crossingSource]
  cases q <;> rfl

theorem crossingPlane_injective (n k : ℕ) :
    Function.Injective (crossingPlane : CrossingIndex n k → Plane) := by
  intro q r he
  cases q with
  | inl j =>
    cases r with
    | inl l =>
      apply congrArg Sum.inl
      apply cellSource_injective
      have hx := congrFun he 0
      change -4+2*cellSource (2*n) j = -4+2*cellSource (2*n) l at hx
      linarith
    | inr l =>
      have hx := congrFun he 0
      have hr := cellSource_mem_Ioo (2*n) j
      change -4+2*cellSource (2*n) j = 3 at hx
      linarith [hr.2]
  | inr j =>
    cases r with
    | inl l =>
      have hx := congrFun he 0
      have hr := cellSource_mem_Ioo (2*n) l
      change 3 = -4+2*cellSource (2*n) l at hx
      linarith [hr.2]
    | inr l =>
      apply congrArg Sum.inr
      apply cellSource_injective
      have hy := congrFun he 1
      change 2*cellSource (2*k) j-1 = 2*cellSource (2*k) l-1 at hy
      linarith

theorem crossingSource_injective {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) :
    Function.Injective (fun p : CrossingIndex n k × Fin 2 => crossingSource p.1 p.2) := by
  rintro ⟨q,i⟩ ⟨r,j⟩ he
  have hp := congrArg (projectedPlane u v) he
  rw [projectedPlane_crossingSource, projectedPlane_crossingSource] at hp
  have hqr := crossingPlane_injective n k hp
  change q = r at hqr
  subst r
  have hh := congrArg (height u v) he
  rw [height_crossingSource, height_crossingSource] at hh
  have hne : crossingHeight u v q ≠ 0 := by
    have hs := crossingHeight_sq u v q
    intro hz; rw [hz] at hs; norm_num at hs
  have hij := strandSign_injective (mul_right_cancel₀ hne hh)
  exact Prod.ext rfl hij

theorem crossingSource_ne {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (q : CrossingIndex n k) : crossingSource q 0 ≠ crossingSource q 1 := by
  intro h
  have hh := crossingSource_injective u v (a₁ := (q,0)) (a₂ := (q,1)) h
  have hi := congrArg Prod.snd hh
  norm_num at hi

/-- Every actual Circle point has a closed-piece representative. Endpoint duplicates
are genuine identical Circle points by the independently proved spatial embedding. -/
theorem circle_source_piece {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (x : Circle) :
    ∃ i : Fin 8, ∃ s ∈ Icc 0 (arcLength i),
      x = Circle.exp (2*Real.pi/28*(arcOffset i+s)) ∧
      circleCurve u v x = prescribedArc u v i s := by
  have hx : circleCurve u v x ∈ Set.range (circleCurve u v) := ⟨x,rfl⟩
  rw [circleCurve_range] at hx
  rcases Set.mem_iUnion.mp hx with ⟨i,s,hs,he⟩
  refine ⟨i,s,hs,?_,he.symm⟩
  exact ((data u v).circleCurve_injective
    ((circleCurve_scaled_exp_arc u v i hs).trans he)).symm

/-- Complete actual projected equality classification, including the diagonal. -/
theorem projectedPlane_eq_iff {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (x y : Circle) :
    projectedPlane u v x = projectedPlane u v y ↔
      x=y ∨ ∃ q : CrossingIndex n k,
        (x=crossingSource q 0 ∧ y=crossingSource q 1) ∨
        (x=crossingSource q 1 ∧ y=crossingSource q 0) := by
  constructor
  · intro he
    obtain ⟨i,s,hs,hx,hxi⟩ := circle_source_piece u v x
    obtain ⟨j,t,ht,hy,hyj⟩ := circle_source_piece u v y
    have hc : project (prescribedArc u v i s) = project (prescribedArc u v j t) := by
      simpa only [projectedPlane,Function.comp_def,hxi,hyj] using he
    rcases prescribedArc_project_contact u v i j hs ht hc with h | h
    · left
      exact (data u v).circleCurve_injective (hxi.trans (h.trans hyj.symm))
    · right
      rcases h with ⟨q,h | h⟩
      · refine ⟨q,Or.inl ⟨?_,?_⟩⟩
        · exact hx.trans (congrArg (fun a => Circle.exp (2*Real.pi/28*a)) h.1)
        · exact hy.trans (congrArg (fun a => Circle.exp (2*Real.pi/28*a)) h.2)
      · refine ⟨q,Or.inr ⟨?_,?_⟩⟩
        · exact hx.trans (congrArg (fun a => Circle.exp (2*Real.pi/28*a)) h.1)
        · exact hy.trans (congrArg (fun a => Circle.exp (2*Real.pi/28*a)) h.2)
  · rintro (rfl | ⟨q,h | h⟩)
    · rfl
    · rw [h.1,h.2,projectedPlane_crossingSource,projectedPlane_crossingSource]
    · rw [h.1,h.2,projectedPlane_crossingSource,projectedPlane_crossingSource]

/-- Exact non-diagonal projected pairs of the independent Circle. -/
theorem projectedPlane_double_iff {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (x y : Circle) :
    (x≠y ∧ projectedPlane u v x = projectedPlane u v y) ↔
      ∃ q : CrossingIndex n k,
        (x=crossingSource q 0 ∧ y=crossingSource q 1) ∨
        (x=crossingSource q 1 ∧ y=crossingSource q 0) := by
  constructor
  · rintro ⟨hne,he⟩
    exact ((projectedPlane_eq_iff u v x y).mp he).resolve_left hne
  · rintro ⟨q,h | h⟩
    · rcases h with ⟨rfl,rfl⟩
      exact ⟨crossingSource_ne u v q,
        (projectedPlane_crossingSource u v q 0).trans
          (projectedPlane_crossingSource u v q 1).symm⟩
    · rcases h with ⟨rfl,rfl⟩
      exact ⟨(crossingSource_ne u v q).symm,
        (projectedPlane_crossingSource u v q 1).trans
          (projectedPlane_crossingSource u v q 0).symm⟩

theorem projectedPlane_finite_double {n k : ℕ}
    (u : Word (2*n)) (v : Word (2*k)) :
    (orderedDouble (projectedPlane u v)).Finite := by
  let f : CrossingIndex n k × Bool → Circle × Circle := fun p =>
    if p.2 then (crossingSource p.1 0,crossingSource p.1 1)
      else (crossingSource p.1 1,crossingSource p.1 0)
  apply (Set.finite_range f).subset
  rintro ⟨x,y⟩ h
  obtain ⟨q,h | h⟩ := (projectedPlane_double_iff u v x y).mp h
  · exact ⟨(q,true),by simp [f,h.1,h.2]⟩
  · exact ⟨(q,false),by simp [f,h.1,h.2]⟩

theorem projectedPlane_no_triple {n k : ℕ}
    (u : Word (2*n)) (v : Word (2*k)) (x y z : Circle)
    (hxy : projectedPlane u v x = projectedPlane u v y)
    (hxz : projectedPlane u v x = projectedPlane u v z) :
    x=y ∨ x=z ∨ y=z := by
  by_cases hxy0 : x=y
  · exact Or.inl hxy0
  by_cases hxz0 : x=z
  · exact Or.inr (Or.inl hxz0)
  right; right
  obtain ⟨q,hq | hq⟩ := (projectedPlane_double_iff u v x y).mp ⟨hxy0,hxy⟩
  <;> obtain ⟨r,hr | hr⟩ := (projectedPlane_double_iff u v x z).mp ⟨hxz0,hxz⟩
  · have hh := crossingSource_injective u v (a₁ := (q,0)) (a₂ := (r,0))
        (hq.1.symm.trans hr.1)
    have he : q=r := congrArg Prod.fst hh
    rw [hq.2,hr.2,he]
  · have hh := crossingSource_injective u v (a₁ := (q,0)) (a₂ := (r,1))
        (hq.1.symm.trans hr.1)
    have hi := congrArg Prod.snd hh
    norm_num at hi
  · have hh := crossingSource_injective u v (a₁ := (q,1)) (a₂ := (r,0))
        (hq.1.symm.trans hr.1)
    have hi := congrArg Prod.snd hh
    norm_num at hi
  · have hh := crossingSource_injective u v (a₁ := (q,1)) (a₂ := (r,1))
        (hq.1.symm.trans hr.1)
    have he : q=r := congrArg Prod.fst hh
    rw [hq.2,hr.2,he]

/-- Projecting a genuine coordinate derivative computes the actual plane derivative. -/
theorem project_hasDerivAt {f : ℝ → SphereChart.R3} {v : SphereChart.R3} {s : ℝ}
    (h : HasDerivAt f v s) : HasDerivAt (project ∘ f) (project v) s := by
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · exact hasDerivAt_pi.mp h 0
  · exact hasDerivAt_pi.mp h 1

theorem project_deriv {f : ℝ → SphereChart.R3} (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    deriv (project ∘ f) s = project (deriv f s) :=
  (project_hasDerivAt ((hf.differentiable (by simp) s).hasDerivAt)).deriv

/-- Actual directed box projections stay regular along their entire real extensions. -/
theorem directedBox_project_regular {n k : ℕ}
    (u : Word (2*n)) (v : Word (2*k)) (i : Fin 4) (s : ℝ) :
    project (deriv (directedBox u v i) s) ≠ 0 := by
  intro hz
  have hd := ((directedBox_smooth u v i).differentiable (by simp) s).hasDerivAt
  fin_cases i
  · have hc := hasDerivAt_pi.mp hd 0
    have hl : HasDerivAt (fun t : ℝ => directedBox u v 0 t 0) (2 : ℝ) s := by
      have h := (((hasDerivAt_id s).const_mul 2).sub_const 1).sub_const 3
      convert h using 1
      · funext t
        simp [directedBox,leftBox,leftPlacement,normalizedMap]
      · norm_num
    have he := hc.unique hl
    change deriv (directedBox u v 0) s 0 = 2 at he
    have hh := congrFun hz 0
    change deriv (directedBox u v 0) s 0 = 0 at hh
    rw [he] at hh
    norm_num at hh
  · have hc := hasDerivAt_pi.mp hd 1
    have hl : HasDerivAt (fun t : ℝ => directedBox u v 1 t 1) (-2 : ℝ) s := by
      have h := (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).const_mul 2).sub_const 1
      convert h using 1
      · funext t
        simp [directedBox,rightBox,rightPlacement,normalizedMap]
      · norm_num
    have he := hc.unique hl
    change deriv (directedBox u v 1) s 1 = -2 at he
    have hh := congrFun hz 1
    change deriv (directedBox u v 1) s 1 = 0 at hh
    rw [he] at hh
    norm_num at hh
  · have hc := hasDerivAt_pi.mp hd 0
    have hl : HasDerivAt (fun t : ℝ => directedBox u v 2 t 0) (-2 : ℝ) s := by
      have h := ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).const_mul 2).sub_const 1).sub_const 3
      convert h using 1
      · funext t
        simp [directedBox,leftBox,leftPlacement,normalizedMap]
      · norm_num
    have he := hc.unique hl
    change deriv (directedBox u v 2) s 0 = -2 at he
    have hh := congrFun hz 0
    change deriv (directedBox u v 2) s 0 = 0 at hh
    rw [he] at hh
    norm_num at hh
  · have hc := hasDerivAt_pi.mp hd 1
    have hl : HasDerivAt (fun t : ℝ => directedBox u v 3 t 1) (2 : ℝ) s := by
      have h := ((hasDerivAt_id s).const_mul 2).sub_const 1
      convert h using 1
      · funext t
        simp [directedBox,rightBox,rightPlacement,normalizedMap]
      · norm_num
    have he := hc.unique hl
    change deriv (directedBox u v 3) s 1 = 2 at he
    have hh := congrFun hz 1
    change deriv (directedBox u v 3) s 1 = 0 at hh
    rw [he] at hh
    norm_num at hh

private theorem connection_height_zero (i : Fin 4) (s : ℝ) :
    actualConnection i s 2 = 0 := by
  fin_cases i
  · rfl
  · rfl
  · exact bottomCap_height_zero s
  · exact topCap_height_zero s

/-- Actual projection derivatives of all eight closed arcs are nonzero. -/
theorem arc_project_regular {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (i : Fin 8) {s : ℝ} (hs : s ∈ Icc 0 (arcLength i)) :
    project (deriv (arc u v i) s) ≠ 0 := by
  by_cases he : i.val%2=0
  · have hs' : s ∈ Icc (0 : ℝ) 1 := by simpa only [arcLength,he,ite_true] using hs
    simp only [arc,he,ite_true]
    change project (deriv (extendedBox u v (pairIndex i)) s) ≠ 0
    rw [extendedBox_deriv_eq u v (pairIndex i) hs']
    exact directedBox_project_regular u v (pairIndex i) s
  · have hd := ((arc_smooth u v i).differentiable (by simp) s).hasDerivAt
    have hc := hasDerivAt_pi.mp hd 2
    have hz : deriv (arc u v i) s 2 = 0 := by
      have hh : HasDerivAt (fun t : ℝ => arc u v i t 2) 0 s := by
        have heq : (fun t : ℝ => arc u v i t 2) = fun _ => (0 : ℝ) := by
          funext t
          simp only [arc,he,ite_false,connection_height_zero]
        rw [heq]
        exact hasDerivAt_const s 0
      exact hc.unique hh
    intro hp
    apply arc_regular u v i hs
    exact eq_of_project_eq hz rfl (by simpa [project] using hp)

/-- The actual xy curve on the real periodic source clock. -/
def periodicPlane {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) : ℝ → Plane :=
  project ∘ TwoBoxClosedCurve.periodicCurve u v

theorem periodicPlane_smooth {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) :
    ContDiff ℝ ∞ (periodicPlane u v) :=
  project_smooth.comp (periodicCurve_smooth u v)

/-- Nonzero actual xy velocities on every real clock, including wrap seams. -/
theorem periodicPlane_regular {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) (t : ℝ) :
    deriv (periodicPlane u v) t ≠ 0 := by
  let D := data u v
  obtain ⟨δ,hδ,hseam⟩ := D.rawCurve_seam
  let r := toIcoMod D.period_pos 0 t
  have hr : r ∈ Ico 0 D.period := by
    simpa only [zero_add] using toIcoMod_mem_Ico D.period_pos 0 t
  obtain ⟨i,hi⟩ := D.clock_cover r hr
  have hb := hi.2
  rw [D.clock_succ,D.lengthAt_eq i.val i.isLt] at hb
  have hs : r-D.clock i.val ∈ Icc 0 (D.length i) :=
    ⟨by linarith [hi.1],by linarith⟩
  have hd := PeriodicCircleCurve.periodize_hasDerivAt D.period_pos D.rawCurve_smooth
    hδ hseam t
  have hp := project_hasDerivAt hd
  change HasDerivAt (project ∘ D.periodicCurve) (project (deriv D.rawCurve r)) t at hp
  change deriv (project ∘ D.periodicCurve) t ≠ 0
  rw [hp.deriv,(D.rawCurve_hasDerivAt i r hi).deriv]
  exact arc_project_regular u v i hs

theorem projectedPlane_scaled_exp {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) (t : ℝ) :
    projectedPlane u v (Circle.exp (2*Real.pi/28*t)) = periodicPlane u v t := by
  have h := (data u v).circleCurve_scaled_exp t
  rw [data_period_eq] at h
  exact congrArg project h

/-- Actual immersion of the independently generated projected Circle. -/
theorem projectedPlane_regular {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) (x : Circle) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ,Plane) (projectedPlane u v) x := by
  obtain ⟨t,rfl⟩ := PeriodicCircleCurve.scaled_exp_surjective (by norm_num : (0:ℝ)<28) x
  have he : (projectedPlane u v) ∘ (fun r : ℝ => Circle.exp (2*Real.pi/28*r)) =
      periodicPlane u v := funext (projectedPlane_scaled_exp u v)
  have hd : HasDerivAt ((projectedPlane u v) ∘
      (fun r : ℝ => Circle.exp (2*Real.pi/28*r))) (deriv (periodicPlane u v) t) t := by
    rw [he]
    exact ((periodicPlane_smooth u v).differentiable (by simp) t).hasDerivAt
  exact circle_isDiffImmersionAt_of_hasDerivAt_comp
    (γ := fun r : ℝ => Circle.exp (2*Real.pi/28*r)) (t := t)
    ((projectedPlane_smooth u v).mdifferentiable (by simp) _)
    ((PeriodicCircleCurve.scaled_exp_contMDiff 28).mdifferentiable (by simp) t)
    hd (periodicPlane_regular u v t)

/-- Actual xy speed of a word cell, in its unrotated normalized source. -/
def cellPlaneSpeed {N : ℕ} (w : Word N) (j : Fin N) : ℝ :=
  2*Real.pi*prefixFactor w j*((N : ℝ)+2)

theorem cellPlaneSpeed_ne_zero {N : ℕ} (w : Word N) (j : Fin N) :
    cellPlaneSpeed w j ≠ 0 := by
  unfold cellPlaneSpeed
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
    (prefixFactor_ne_zero w j)) (by positivity)

/-- Actual three-coordinate derivative, including the zero z velocity at a crossing. -/
theorem normalizedMap_hasDerivAt_cell {N : ℕ} (w : Word N) (j : Fin N) (i : Fin 2) :
    HasDerivAt (normalizedMap w i)
      ![2,-strandSign i*cellPlaneSpeed w j,0] (cellSource N j) := by
  have hp := normalizedPhase_hasDerivAt_cell w j
  apply hasDerivAt_pi.mpr
  intro l
  fin_cases l
  · change HasDerivAt (fun t : ℝ => 2*t-1) 2 (cellSource N j)
    simpa only [id_eq,mul_one] using
      ((hasDerivAt_id (cellSource N j)).const_mul 2).sub_const 1
  · change HasDerivAt (fun t : ℝ => strandSign i*Real.cos (normalizedPhase w t))
      (-strandSign i*cellPlaneSpeed w j) (cellSource N j)
    have h := hp.cos.const_mul (strandSign i)
    convert h using 1
    simp only [sin_normalizedPhase_cell]
    unfold cellPlaneSpeed cellHeight
    cases w j <;> simp only [HalfTurn.coefficient] <;> ring
  · change HasDerivAt (fun t : ℝ => strandSign i*Real.sin (normalizedPhase w t))
      0 (cellSource N j)
    have h := hp.sin.const_mul (strandSign i)
    simpa only [cos_normalizedPhase_cell,mul_zero,zero_mul] using! h

theorem leftBox_hasDerivAt_cell {N : ℕ} (w : Word N) (j : Fin N) (i : Fin 2) :
    HasDerivAt (leftBox w i) ![2,-strandSign i*cellPlaneSpeed w j,0] (cellSource N j) := by
  have h := normalizedMap_hasDerivAt_cell w j i
  apply hasDerivAt_pi.mpr
  intro l
  fin_cases l
  · simpa [leftBox,leftPlacement] using! (hasDerivAt_pi.mp h 0).sub_const 3
  · exact hasDerivAt_pi.mp h 1
  · exact hasDerivAt_pi.mp h 2

theorem rightBox_hasDerivAt_cell {N : ℕ} (w : Word N) (j : Fin N) (i : Fin 2) :
    HasDerivAt (rightBox w i) ![strandSign i*cellPlaneSpeed w j,2,0] (cellSource N j) := by
  have h := normalizedMap_hasDerivAt_cell w j i
  apply hasDerivAt_pi.mpr
  intro l
  fin_cases l
  · simpa [rightBox,rightPlacement] using! (hasDerivAt_pi.mp h 1).const_sub 3
  · exact hasDerivAt_pi.mp h 0
  · exact hasDerivAt_pi.mp h 2

/-- Constant conversion between the period-28 clock and positive angular source. -/
def clockScale : ℝ := 28/(2*Real.pi)

theorem clockScale_pos : 0<clockScale := by
  unfold clockScale
  positivity

theorem clockScale_ne_zero : clockScale ≠ 0 := clockScale_pos.ne'

/-- The actual angular tangent on every interior literal piece. -/
theorem angularTangent_arc {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (i : Fin 8) {s : ℝ} (hs : s ∈ Ioo 0 (arcLength i)) :
    angularTangent (projectedPlane u v) (Circle.exp (2*Real.pi/28*(arcOffset i+s))) =
      clockScale • project (deriv (arc u v i) s) := by
  have ha := project_hasDerivAt ((arc_smooth u v i).differentiable (by simp) s).hasDerivAt
  have hc : HasDerivAt (fun r : ℝ => s+clockScale*r) clockScale 0 := by
    simpa only [id_eq,mul_one,zero_add] using
      ((hasDerivAt_id 0).const_mul clockScale).const_add s
  have hd := ha.scomp_of_eq 0 hc (by simp)
  have hh : HasDerivAt (fun r : ℝ => projectedPlane u v
      (Circle.exp (2*Real.pi/28*(arcOffset i+s))*Circle.exp r))
      (clockScale • project (deriv (arc u v i) s)) 0 := by
    apply hd.congr_of_eventuallyEq
    have hcont : ContinuousAt (fun r : ℝ => s+clockScale*r) 0 := by fun_prop
    have hm : Ioo (0 : ℝ) (arcLength i) ∈ 𝓝 (s+clockScale*0) := by
      simpa only [mul_zero,add_zero] using Ioo_mem_nhds hs.1 hs.2
    filter_upwards [hcont.eventually hm] with r hr
    have harg : 2*Real.pi/28*(arcOffset i+s)+r =
        2*Real.pi/28*(arcOffset i+(s+clockScale*r)) := by
      unfold clockScale
      field_simp [Real.pi_ne_zero]
      ring
    rw [← Circle.exp_add,harg]
    change project (circleCurve u v (Circle.exp (2*Real.pi/28*(arcOffset i+(s+clockScale*r))))) =
      project (arc u v i (s+clockScale*r))
    rw [circleCurve_scaled_exp_arc u v i ⟨hr.1.le,hr.2.le⟩,
      arc_eq_prescribed u v i ⟨hr.1.le,hr.2.le⟩]
  exact hh.deriv

/-- Exact source-clock xy vectors; reverse traversals and the pure right quarter-turn
are both visible, without any convention inferred from a named knot. -/
def crossingVector {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (q : CrossingIndex n k) (i : Fin 2) : Plane :=
  match q with
  | .inl j => if i=0 then ![2,-cellPlaneSpeed u j] else ![-2,-cellPlaneSpeed u j]
  | .inr j => if i=0 then ![-cellPlaneSpeed v j,-2] else ![-cellPlaneSpeed v j,2]

theorem leftBox_reverse_hasDerivAt_cell {N : ℕ} (w : Word N) (j : Fin N) (i : Fin 2) :
    HasDerivAt (fun s => leftBox w i (1-s))
      ![-2,strandSign i*cellPlaneSpeed w j,0] (1-cellSource N j) := by
  have h := (leftBox_hasDerivAt_cell w j i).scomp_of_eq (1-cellSource N j)
    ((hasDerivAt_const (1-cellSource N j) (1 : ℝ)).sub (hasDerivAt_id _))
    (by change cellSource N j = 1-(1-cellSource N j); ring)
  simpa [Pi.smul_apply] using! h

theorem rightBox_reverse_hasDerivAt_cell {N : ℕ} (w : Word N) (j : Fin N) (i : Fin 2) :
    HasDerivAt (fun s => rightBox w i (1-s))
      ![-strandSign i*cellPlaneSpeed w j,-2,0] (1-cellSource N j) := by
  have h := (rightBox_hasDerivAt_cell w j i).scomp_of_eq (1-cellSource N j)
    ((hasDerivAt_const (1-cellSource N j) (1 : ℝ)).sub (hasDerivAt_id _))
    (by change cellSource N j = 1-(1-cellSource N j); ring)
  simpa [Pi.smul_apply] using! h

/-- The actual four crossing angular vectors of the independent smooth Circle. -/
theorem angularTangent_crossingSource {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (q : CrossingIndex n k) (i : Fin 2) :
    angularTangent (projectedPlane u v) (crossingSource q i) =
      clockScale • crossingVector u v q i := by
  cases q with
  | inl j =>
    have hr := cellSource_mem_Ioo (2*n) j
    fin_cases i
    · have ha := angularTangent_arc u v (0 : Fin 8) hr
      have hd := (leftBox_hasDerivAt_cell u j 0).deriv
      have he : project (deriv (arc u v 0) (cellSource (2*n) j)) = ![2,-cellPlaneSpeed u j] := by
        change project (deriv (extendedBox u v 0) (cellSource (2*n) j)) = _
        rw [extendedBox_deriv_eq u v 0 ⟨hr.1.le,hr.2.le⟩]
        change project (deriv (leftBox u 0) (cellSource (2*n) j)) = _
        rw [hd]
        simp [project]
      rw [he] at ha
      simpa [crossingSource,crossingClock,crossingVector,arcOffset] using ha
    · have hs : 1-cellSource (2*n) j ∈ Ioo (0 : ℝ) 1 :=
        ⟨by linarith [hr.2],by linarith [hr.1]⟩
      have ha := angularTangent_arc u v (4 : Fin 8) hs
      have hd := (leftBox_reverse_hasDerivAt_cell u j 1).deriv
      have he : project (deriv (arc u v 4) (1-cellSource (2*n) j)) = ![-2,-cellPlaneSpeed u j] := by
        change project (deriv (extendedBox u v 2) (1-cellSource (2*n) j)) = _
        rw [extendedBox_deriv_eq u v 2 ⟨hs.1.le,hs.2.le⟩]
        change project (deriv (fun s => leftBox u 1 (1-s)) (1-cellSource (2*n) j)) = _
        rw [hd]
        simp [project]
      rw [he] at ha
      have hc : 6+(1-cellSource (2*n) j)=7-cellSource (2*n) j := by ring
      simpa [crossingSource,crossingClock,crossingVector,arcOffset,hc] using ha
  | inr j =>
    have hr := cellSource_mem_Ioo (2*k) j
    fin_cases i
    · have hs : 1-cellSource (2*k) j ∈ Ioo (0 : ℝ) 1 :=
        ⟨by linarith [hr.2],by linarith [hr.1]⟩
      have ha := angularTangent_arc u v (2 : Fin 8) hs
      have hd := (rightBox_reverse_hasDerivAt_cell v j 0).deriv
      have he : project (deriv (arc u v 2) (1-cellSource (2*k) j)) = ![-cellPlaneSpeed v j,-2] := by
        change project (deriv (extendedBox u v 1) (1-cellSource (2*k) j)) = _
        rw [extendedBox_deriv_eq u v 1 ⟨hs.1.le,hs.2.le⟩]
        change project (deriv (fun s => rightBox v 0 (1-s)) (1-cellSource (2*k) j)) = _
        rw [hd]
        simp [project]
      rw [he] at ha
      have hc : 3+(1-cellSource (2*k) j)=4-cellSource (2*k) j := by ring
      simpa [crossingSource,crossingClock,crossingVector,arcOffset,hc] using ha
    · have ha := angularTangent_arc u v (6 : Fin 8) hr
      have hd := (rightBox_hasDerivAt_cell v j 1).deriv
      have he : project (deriv (arc u v 6) (cellSource (2*k) j)) = ![-cellPlaneSpeed v j,2] := by
        change project (deriv (extendedBox u v 3) (cellSource (2*k) j)) = _
        rw [extendedBox_deriv_eq u v 3 ⟨hr.1.le,hr.2.le⟩]
        change project (deriv (rightBox v 1) (cellSource (2*k) j)) = _
        rw [hd]
        simp [project]
      rw [he] at ha
      simpa [crossingSource,crossingClock,crossingVector,arcOffset] using ha

/-- Literal oriented area determinant in the fixed x-right/y-up plane. -/
def det2 (a b : Plane) : ℝ := a 0*b 1-a 1*b 0

private theorem independent_of_det2_ne_zero (a b : Plane) (hn : det2 a b ≠ 0) :
    LinearIndependent ℝ ![a,b] := by
  apply linearIndependent_fin2.mpr
  constructor
  · intro hb
    change b=0 at hb
    apply hn
    simp [det2,hb]
  · intro r hr
    have h0 := congrFun hr 0
    have h1 := congrFun hr 1
    change r*b 0=a 0 at h0
    change r*b 1=a 1 at h1
    apply hn
    unfold det2
    rw [← h0,← h1]
    ring

def crossingSpeed {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (q : CrossingIndex n k) : ℝ :=
  match q with
  | .inl j => cellPlaneSpeed u j
  | .inr j => cellPlaneSpeed v j

def crossingCoefficient {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (q : CrossingIndex n k) : ℝ :=
  match q with
  | .inl j => HalfTurn.coefficient (u j)
  | .inr j => HalfTurn.coefficient (v j)

def crossingNormalization {n k : ℕ} (q : CrossingIndex n k) : ℝ :=
  match q with
  | .inl _ => (2*n : ℕ)+2
  | .inr _ => (2*k : ℕ)+2

theorem crossingSpeed_ne_zero {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (q : CrossingIndex n k) : crossingSpeed u v q ≠ 0 := by
  cases q <;> exact cellPlaneSpeed_ne_zero _ _

theorem crossingNormalization_pos {n k : ℕ} (q : CrossingIndex n k) :
    0<crossingNormalization q := by
  cases q <;> simp only [crossingNormalization] <;> positivity

/-- Actual determinant with source label 0 followed by source label 1. -/
theorem crossingSource_det2 {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (q : CrossingIndex n k) :
    det2 (angularTangent (projectedPlane u v) (crossingSource q 0))
      (angularTangent (projectedPlane u v) (crossingSource q 1)) =
      -4*clockScale^2*crossingSpeed u v q := by
  rw [angularTangent_crossingSource,angularTangent_crossingSource]
  cases q <;> simp [det2,crossingVector,crossingSpeed,Pi.smul_apply] <;> ring

theorem crossingSource_transverse {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (q : CrossingIndex n k) :
    LinearIndependent ℝ ![
      angularTangent (projectedPlane u v) (crossingSource q 0),
      angularTangent (projectedPlane u v) (crossingSource q 1)] := by
  apply independent_of_det2_ne_zero
  rw [crossingSource_det2]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 clockScale_ne_zero))
    (crossingSpeed_ne_zero u v q)

theorem projectedPlane_transverse {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (c : OrderedDouble (projectedPlane u v)) :
    LinearIndependent ℝ ![angularTangent (projectedPlane u v) c.val.1,
      angularTangent (projectedPlane u v) c.val.2] := by
  obtain ⟨q,h | h⟩ := (projectedPlane_double_iff u v c.val.1 c.val.2).mp c.property
  · rw [h.1,h.2]
    exact crossingSource_transverse u v q
  · rw [h.1,h.2]
    exact LinearIndependent.pair_symm_iff.mpr (crossingSource_transverse u v q)

/-- Every actual non-diagonal xy double pair has unequal literal z heights. -/
theorem orderedDouble_height_ne {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (c : OrderedDouble (projectedPlane u v)) :
    height u v c.val.1 ≠ height u v c.val.2 := by
  intro hh
  apply c.property.1
  apply (data u v).circleCurve_injective
  have hp := (project_eq_iff _ _).mp c.property.2
  ext l
  fin_cases l
  · exact hp.1
  · exact hp.2
  · exact hh

/-- The physical choice of over strand is larger actual z. -/
def physicalOver {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (c : OrderedDouble (projectedPlane u v)) : Bool :=
  decide (height u v c.val.2 < height u v c.val.1)

theorem over_swap {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (c : OrderedDouble (projectedPlane u v)) :
    physicalOver u v (swapDouble c) = !physicalOver u v c := by
  have hn := orderedDouble_height_ne u v c
  unfold physicalOver
  simp only [swapDouble_fst,swapDouble_snd]
  by_cases h : height u v c.val.2 < height u v c.val.1
  · simp [h,not_lt.mpr h.le]
  · have hh : height u v c.val.1 < height u v c.val.2 :=
      lt_of_le_of_ne (le_of_not_gt h) hn
    simp [h,hh]

/-- The independent actual Diagram; all geometric fields are proved from its curves. -/
def diagram {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) : Diagram where
  curve := projectedPlane u v
  smooth := projectedPlane_smooth u v
  regular := projectedPlane_regular u v
  finite_double := projectedPlane_finite_double u v
  noTriple := projectedPlane_no_triple u v
  transverse := projectedPlane_transverse u v
  «over» := physicalOver u v
  over_swap := over_swap u v

/-- The literal actual ordered pair at one independently generated cell crossing. -/
def crossingDouble {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (q : CrossingIndex n k) : OrderedDouble (projectedPlane u v) :=
  ⟨(crossingSource q 0,crossingSource q 1),
    (projectedPlane_double_iff u v _ _).mpr ⟨q,Or.inl ⟨rfl,rfl⟩⟩⟩

theorem orderedDouble_classify {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (c : OrderedDouble (projectedPlane u v)) :
    ∃ q : CrossingIndex n k, c=crossingDouble u v q ∨ c=swapDouble (crossingDouble u v q) := by
  obtain ⟨q,h | h⟩ := (projectedPlane_double_iff u v c.val.1 c.val.2).mp c.property
  · exact ⟨q,Or.inl (Subtype.ext (Prod.ext h.1 h.2))⟩
  · exact ⟨q,Or.inr (Subtype.ext (Prod.ext h.1 h.2))⟩

theorem over_crossingDouble {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (q : CrossingIndex n k) :
    physicalOver u v (crossingDouble u v q) = decide (0<crossingHeight u v q) := by
  unfold physicalOver crossingDouble
  rw [height_crossingSource,height_crossingSource]
  simp only [strandSign_zero,strandSign_one,one_mul,neg_one_mul]
  have he : (-crossingHeight u v q < crossingHeight u v q) ↔ 0<crossingHeight u v q := by
    constructor <;> intro h <;> linarith
  simp only [he]

/-- Actual over/under determinant, selected by literal spatial height. -/
def overUnderDet {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (q : CrossingIndex n k) : ℝ :=
  if physicalOver u v (crossingDouble u v q) then
    det2 (angularTangent (projectedPlane u v) (crossingSource q 0))
      (angularTangent (projectedPlane u v) (crossingSource q 1))
  else
    det2 (angularTangent (projectedPlane u v) (crossingSource q 1))
      (angularTangent (projectedPlane u v) (crossingSource q 0))

theorem crossingHeight_mul_speed {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (q : CrossingIndex n k) :
    crossingHeight u v q*crossingSpeed u v q =
      2*Real.pi*crossingCoefficient u v q*crossingNormalization q := by
  cases q with
  | inl j =>
    unfold crossingHeight crossingSpeed crossingCoefficient crossingNormalization cellHeight cellPlaneSpeed
    calc
      _ = 2*Real.pi*HalfTurn.coefficient (u j)*((2*n : ℕ)+2)*(prefixFactor u j)^2 := by ring
      _ = _ := by rw [prefixFactor_sq]; ring
  | inr j =>
    unfold crossingHeight crossingSpeed crossingCoefficient crossingNormalization cellHeight cellPlaneSpeed
    calc
      _ = 2*Real.pi*HalfTurn.coefficient (v j)*((2*k : ℕ)+2)*(prefixFactor v j)^2 := by ring
      _ = _ := by rw [prefixFactor_sq]; ring

/-- The literal physical crossing sign depends on the input half-turn coefficient. -/
theorem overUnderDet_eq {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (q : CrossingIndex n k) :
    overUnderDet u v q =
      -8*Real.pi*crossingCoefficient u v q*crossingNormalization q*clockScale^2 := by
  have hs := crossingHeight_sq u v q
  have hm := crossingHeight_mul_speed u v q
  have hswap : det2 (angularTangent (projectedPlane u v) (crossingSource q 1))
      (angularTangent (projectedPlane u v) (crossingSource q 0)) =
      -det2 (angularTangent (projectedPlane u v) (crossingSource q 0))
        (angularTangent (projectedPlane u v) (crossingSource q 1)) := by
    unfold det2; ring
  unfold overUnderDet
  rw [over_crossingDouble,hswap,crossingSource_det2]
  by_cases h : 0<crossingHeight u v q
  · have hh : crossingHeight u v q=1 := by nlinarith
    simp only [h,decide_true,ite_true]
    rw [hh,one_mul] at hm
    rw [hm]
    ring
  · have hh : crossingHeight u v q= -1 := by nlinarith
    simp only [h,decide_false,Bool.false_eq_true,ite_false]
    rw [hh,neg_one_mul] at hm
    have hv : crossingSpeed u v q =
        -(2*Real.pi*crossingCoefficient u v q*crossingNormalization q) := by linarith
    rw [hv]
    ring

/-- Constant decreasing words give actual positive over/under determinants in both boxes. -/
theorem decreasing_overUnderDet_pos (n k : ℕ) (q : CrossingIndex n k) :
    0<overUnderDet (decreasingWord n) (decreasingWord k) q := by
  rw [overUnderDet_eq]
  have hn := crossingNormalization_pos q
  have hs := sq_pos_of_ne_zero clockScale_ne_zero
  have hc : crossingCoefficient (decreasingWord n) (decreasingWord k) q= -1 := by
    cases q <;> rfl
  rw [hc]
  nlinarith [Real.pi_pos,mul_pos Real.pi_pos hn,mul_pos (mul_pos Real.pi_pos hn) hs]

def decreasingDiagram (n k : ℕ) : Diagram :=
  diagram (decreasingWord n) (decreasingWord k)

theorem crossingIndex_card (n k : ℕ) : Fintype.card (CrossingIndex n k)=2*n+2*k := by
  simp only [Fintype.card_sum,Fintype.card_fin]

theorem crossingPlane_range_ncard (n k : ℕ) :
    (range (crossingPlane : CrossingIndex n k → Plane)).ncard=2*n+2*k := by
  rw [← image_univ,ncard_image_of_injective _ (crossingPlane_injective n k)]
  simpa only [ncard_univ,Nat.card_eq_fintype_card] using crossingIndex_card n k

theorem crossingSource_range_ncard {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) :
    (range (fun p : CrossingIndex n k × Fin 2 => crossingSource p.1 p.2)).ncard=4*(n+k) := by
  rw [← image_univ,ncard_image_of_injective _ (crossingSource_injective u v)]
  simp only [ncard_univ,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
  omega

/-- A complete finite actual ordered-double parametrization, with orientation reversal visible. -/
def orderedDoubleMap {n k : ℕ} (u : Word (2*n)) (v : Word (2*k))
    (p : CrossingIndex n k × Bool) : OrderedDouble (projectedPlane u v) :=
  if p.2 then crossingDouble u v p.1 else swapDouble (crossingDouble u v p.1)

theorem orderedDoubleMap_injective {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) :
    Function.Injective (orderedDoubleMap u v) := by
  rintro ⟨q,b⟩ ⟨r,c⟩ he
  cases b <;> cases c
  · have hp : crossingSource q 1=crossingSource r 1 :=
      congrArg (fun a => a.val.1) he
    have hh := crossingSource_injective u v (a₁ := (q,1)) (a₂ := (r,1)) hp
    have hqr : q=r := congrArg Prod.fst hh
    exact Prod.ext hqr rfl
  · have hp : crossingSource q 1=crossingSource r 0 :=
      congrArg (fun a => a.val.1) he
    have hh := crossingSource_injective u v (a₁ := (q,1)) (a₂ := (r,0)) hp
    have hi := congrArg Prod.snd hh
    norm_num at hi
  · have hp : crossingSource q 0=crossingSource r 1 :=
      congrArg (fun a => a.val.1) he
    have hh := crossingSource_injective u v (a₁ := (q,0)) (a₂ := (r,1)) hp
    have hi := congrArg Prod.snd hh
    norm_num at hi
  · have hp : crossingSource q 0=crossingSource r 0 :=
      congrArg (fun a => a.val.1) he
    have hh := crossingSource_injective u v (a₁ := (q,0)) (a₂ := (r,0)) hp
    have hqr : q=r := congrArg Prod.fst hh
    exact Prod.ext hqr rfl

theorem orderedDoubleMap_surjective {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) :
    Function.Surjective (orderedDoubleMap u v) := by
  intro c
  obtain ⟨q,h | h⟩ := orderedDouble_classify u v c
  · exact ⟨(q,true),h.symm⟩
  · exact ⟨(q,false),h.symm⟩

def orderedDoubleEquiv {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) :
    (CrossingIndex n k × Bool) ≃ OrderedDouble (projectedPlane u v) :=
  Equiv.ofBijective (orderedDoubleMap u v)
    ⟨orderedDoubleMap_injective u v,orderedDoubleMap_surjective u v⟩

theorem orderedDouble_card {n k : ℕ} (u : Word (2*n)) (v : Word (2*k)) :
    Nat.card (OrderedDouble (projectedPlane u v))=4*(n+k) := by
  rw [← Nat.card_congr (orderedDoubleEquiv u v)]
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,crossingIndex_card,Fintype.card_bool]
  ring

end KnotHolonomy.Family.TwoBoxProjection

