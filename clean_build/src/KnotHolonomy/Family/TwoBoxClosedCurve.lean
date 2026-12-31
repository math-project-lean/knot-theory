import KnotHolonomy.Family.TwoBoxNumeratorCaps
import KnotHolonomy.Geometry.FiniteRegularArcCircle
import Mathlib.Analysis.Calculus.TangentCone.Real
import TauCeti.KnotTheory.SmoothCircle

/-!
# An independent actual eight-arc numerator circle

The finite signed words are independent inputs. The second box uses the
orientation-preserving quarter-turn, not the reflected reciprocal. Four
explicit box extensions match the fixed connectors as functions on full
seam neighborhoods while preserving each actual closed box interval.
No named Conway identification or comparison with actualKnot is assumed.
-/

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace KnotHolonomy.Family.TwoBoxClosedCurve

open IntegerTwistTangle NormalizedIntegerTangle TwoBoxTangleClosure SmoothTwistBox
open TwoBoxNumeratorCaps
open KnotHolonomy.Unknotting
open KnotHolonomy.Geometry

abbrev R3 := SphereChart.R3

/-- Index of the actual box/connector pair containing a source piece. -/
def pairIndex (i : Fin 8) : Fin 4 := ⟨i.val / 2, by have hi := i.isLt; omega⟩

/-- The four independently proved actual connectors, in traversal order. -/
def actualConnection (i : Fin 4) : ℝ → R3 :=
  ![upperConnection, lowerConnection, bottomCap, topCap] i

def connectionLength (i : Fin 4) : ℝ := ![2, 2, 10, 10] i

theorem actualConnection_smooth (i : Fin 4) :
    ContDiff ℝ ∞ (actualConnection i) := by
  fin_cases i
  · exact upperConnection_smooth
  · exact lowerConnection_smooth
  · exact bottomCap_smooth
  · exact topCap_smooth

/-- Eight actual directed pieces, with clock lengths in the specified order. -/
def arcLength (i : Fin 8) : ℝ :=
  if i.val % 2 = 0 then 1 else connectionLength (pairIndex i)

/-- Literal cumulative clocks; the total clock is 28. -/
def arcOffset (i : Fin 8) : ℝ := ![0, 1, 3, 4, 6, 7, 17, 18] i

theorem arcLength_pos (i : Fin 8) : 0 < arcLength i := by
  fin_cases i <;> norm_num [arcLength, pairIndex, connectionLength]

theorem arcLength_eq_vector (i : Fin 8) :
    arcLength i = ![1, 2, 1, 2, 1, 10, 1, 10] i := by
  fin_cases i <;> rfl

@[simp] theorem even_endLabel (n : ℕ) (i : Fin 2) : endLabel (2 * n) i = i := by
  simp [endLabel]

/-- The affine ray shared by the two collars of each even-word directed box. -/
def boxRay (i : Fin 4) (s : ℝ) : R3 :=
  ![![-4 + 2 * s, 1, 0], ![2, 1 - 2 * s, 0],
    ![-2 - 2 * s, -1, 0], ![4, -1 + 2 * s, 0]] i

theorem boxRay_smooth (i : Fin 4) : ContDiff ℝ ∞ (boxRay i) := by
  fin_cases i
  · change ContDiff ℝ ∞ (fun s : ℝ => ![-4 + 2 * s, 1, 0])
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · change ContDiff ℝ ∞ (fun s : ℝ => -4 + 2 * s)
      fun_prop
    · change ContDiff ℝ ∞ (fun s : ℝ => 1)
      fun_prop
    · change ContDiff ℝ ∞ (fun s : ℝ => 0)
      fun_prop
  · change ContDiff ℝ ∞ (fun s : ℝ => ![2, 1 - 2 * s, 0])
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · change ContDiff ℝ ∞ (fun s : ℝ => 2)
      fun_prop
    · change ContDiff ℝ ∞ (fun s : ℝ => 1 - 2 * s)
      fun_prop
    · change ContDiff ℝ ∞ (fun s : ℝ => 0)
      fun_prop
  · change ContDiff ℝ ∞ (fun s : ℝ => ![-2 - 2 * s, -1, 0])
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · change ContDiff ℝ ∞ (fun s : ℝ => -2 - 2 * s)
      fun_prop
    · change ContDiff ℝ ∞ (fun s : ℝ => -1)
      fun_prop
    · change ContDiff ℝ ∞ (fun s : ℝ => 0)
      fun_prop
  · change ContDiff ℝ ∞ (fun s : ℝ => ![4, -1 + 2 * s, 0])
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · change ContDiff ℝ ∞ (fun s : ℝ => 4)
      fun_prop
    · change ContDiff ℝ ∞ (fun s : ℝ => -1 + 2 * s)
      fun_prop
    · change ContDiff ℝ ∞ (fun s : ℝ => 0)
      fun_prop

/-- Independent box formulas in the actual traversal directions. -/
def directedBox {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k))
    (i : Fin 4) : ℝ → R3 :=
  ![leftBox u 0, (fun s => rightBox v 0 (1 - s)),
    (fun s => leftBox u 1 (1 - s)), rightBox v 1] i

/-- The literal approved physical schedule, with a computationally small dispatch. -/
def prescribedArc {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k))
    (i : Fin 8) : ℝ → R3 :=
  if i.val % 2 = 0 then directedBox u v (pairIndex i)
    else actualConnection (pairIndex i)

theorem directedBox_smooth {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k))
    (i : Fin 4) : ContDiff ℝ ∞ (directedBox u v i) := by
  fin_cases i
  · exact leftBox_smooth u 0
  · exact (rightBox_smooth v 0).comp (contDiff_const.sub contDiff_id)
  · exact (leftBox_smooth u 1).comp (contDiff_const.sub contDiff_id)
  · exact rightBox_smooth v 1

private theorem normalized_left_ray {n : ℕ} (w : Word (2 * n)) (i : Fin 2)
    {s : ℝ} (hs : s ≤ 0) :
    normalizedMap w i s = ![2 * s - 1, strandSign i, 0] := by
  apply normalizedMap_left_collar
  dsimp [sourceClock]
  have hn : (0 : ℝ) ≤ (2 * n : ℕ) := Nat.cast_nonneg _
  nlinarith

private theorem normalized_right_ray {n : ℕ} (w : Word (2 * n)) (i : Fin 2)
    {s : ℝ} (hs : 1 ≤ s) :
    normalizedMap w i s = ![2 * s - 1, strandSign i, 0] := by
  simpa only [even_endLabel] using normalizedMap_right_collar w i (by
    dsimp [sourceClock]
    have hn : (0 : ℝ) ≤ (2 * n : ℕ) := Nat.cast_nonneg _
    nlinarith)

/-- Both actual exterior box rays, using the proved even-word parity. -/
theorem directedBox_outside {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k))
    (i : Fin 4) {s : ℝ} (hs : s ≤ 0 ∨ 1 ≤ s) :
    directedBox u v i s = boxRay i s := by
  fin_cases i <;> rcases hs with hs | hs
  all_goals dsimp [directedBox, leftBox, rightBox]
  · rw [normalized_left_ray u 0 hs]
    ext j; fin_cases j <;> simp [leftPlacement, boxRay, strandSign]; ring
  · rw [normalized_right_ray u 0 hs]
    ext j; fin_cases j <;> simp [leftPlacement, boxRay, strandSign]; ring
  · rw [normalized_right_ray v 0 (by linarith)]
    ext j; fin_cases j <;> simp [rightPlacement, boxRay, strandSign] <;> ring
  · rw [normalized_left_ray v 0 (by linarith)]
    ext j; fin_cases j <;> simp [rightPlacement, boxRay, strandSign] <;> ring
  · rw [normalized_right_ray u 1 (by linarith)]
    ext j; fin_cases j <;> simp [leftPlacement, boxRay, strandSign]; ring
  · rw [normalized_left_ray u 1 (by linarith)]
    ext j; fin_cases j <;> simp [leftPlacement, boxRay, strandSign]; ring
  · rw [normalized_left_ray v 1 hs]
    ext j; fin_cases j <;> simp [rightPlacement, boxRay, strandSign] <;> ring
  · rw [normalized_right_ray v 1 hs]
    ext j; fin_cases j <;> simp [rightPlacement, boxRay, strandSign] <;> ring

private theorem normalized_left_germ {n : ℕ} (w : Word (2 * n)) (i : Fin 2) :
    normalizedMap w i =ᶠ[𝓝 0] (fun s => ![2 * s - 1, strandSign i, 0]) := by
  have he : {s : ℝ | sourceClock (2 * n) s < 0} ∈ 𝓝 0 :=
    (isOpen_lt (sourceClock_smooth (2 * n)).continuous continuous_const).mem_nhds (by norm_num [sourceClock])
  filter_upwards [he] with s hs
  exact normalizedMap_left_collar w i hs.le

private theorem normalized_right_germ {n : ℕ} (w : Word (2 * n)) (i : Fin 2) :
    (fun s => normalizedMap w i (1 + s)) =ᶠ[𝓝 0]
      (fun s => ![2 * (1 + s) - 1, strandSign i, 0]) := by
  have he : {s : ℝ | (2 * n : ℕ) < sourceClock (2 * n) (1 + s)} ∈ 𝓝 0 :=
    (isOpen_lt continuous_const ((sourceClock_smooth (2 * n)).continuous.comp (continuous_const.add continuous_id))).mem_nhds (by
      change (2 * n : ℕ) < sourceClock (2 * n) (1 + 0)
      rw [add_zero, sourceClock_one]
      linarith)
  filter_upwards [he] with s hs
  simpa only [even_endLabel] using normalizedMap_right_collar w i hs.le

/-- True full-neighborhood initial box collar; interior points are included. -/
theorem directedBox_left_germ {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k))
    (i : Fin 4) : directedBox u v i =ᶠ[𝓝 0] boxRay i := by
  have hn : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
  fin_cases i
  · filter_upwards [normalized_left_germ u 0] with s hs
    dsimp [directedBox, leftBox]; rw [hs]
    ext j; fin_cases j <;> simp [leftPlacement, boxRay, strandSign]; ring
  · filter_upwards [(normalized_right_germ v 0).comp_tendsto hn] with s hs
    dsimp only [Function.comp_def] at hs
    dsimp [directedBox, rightBox]
    rw [show 1 - s = 1 + -s by ring, hs]
    ext j; fin_cases j <;> simp [rightPlacement, boxRay, strandSign] <;> ring
  · filter_upwards [(normalized_right_germ u 1).comp_tendsto hn] with s hs
    dsimp only [Function.comp_def] at hs
    dsimp [directedBox, leftBox]
    rw [show 1 - s = 1 + -s by ring, hs]
    ext j; fin_cases j <;> simp [leftPlacement, boxRay, strandSign]; ring
  · filter_upwards [normalized_left_germ v 1] with s hs
    dsimp [directedBox, rightBox]; rw [hs]
    ext j; fin_cases j <;> simp [rightPlacement, boxRay, strandSign] <;> ring

/-- True full-neighborhood final box collar. -/
theorem directedBox_right_germ {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k))
    (i : Fin 4) :
    (fun s => directedBox u v i (1 + s)) =ᶠ[𝓝 0] (fun s => boxRay i (1 + s)) := by
  have hn : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto
  fin_cases i
  · filter_upwards [normalized_right_germ u 0] with s hs
    dsimp [directedBox, leftBox]; rw [hs]
    ext j; fin_cases j <;> simp [leftPlacement, boxRay, strandSign]; ring
  · filter_upwards [(normalized_left_germ v 0).comp_tendsto hn] with s hs
    dsimp only [Function.comp_def] at hs
    dsimp [directedBox, rightBox]; rw [show 1 - (1 + s) = -s by ring, hs]
    ext j; fin_cases j <;> simp [rightPlacement, boxRay, strandSign] <;> ring
  · filter_upwards [(normalized_left_germ u 1).comp_tendsto hn] with s hs
    dsimp only [Function.comp_def] at hs
    dsimp [directedBox, leftBox]; rw [show 1 - (1 + s) = -s by ring, hs]
    ext j; fin_cases j <;> simp [leftPlacement, boxRay, strandSign]; ring
  · filter_upwards [normalized_right_germ v 1] with s hs
    dsimp [directedBox, rightBox]; rw [hs]
    ext j; fin_cases j <;> simp [rightPlacement, boxRay, strandSign] <;> ring

/-- Previous connector with its end clock shifted to the current box start. -/
def previousConnection (i : Fin 4) : ℝ → R3 :=
  ![(fun s => topCap (10 + s)), (fun s => upperConnection (2 + s)),
    (fun s => lowerConnection (2 + s)), (fun s => bottomCap (10 + s))] i

/-- Following connector shifted to the current box end. -/
def followingConnection (i : Fin 4) : ℝ → R3 :=
  ![(fun s => upperConnection (s - 1)), (fun s => lowerConnection (s - 1)),
    (fun s => bottomCap (s - 1)), (fun s => topCap (s - 1))] i

theorem previousConnection_smooth (i : Fin 4) :
    ContDiff ℝ ∞ (previousConnection i) := by
  fin_cases i
  · exact topCap_smooth.comp (contDiff_const.add contDiff_id)
  · exact upperConnection_smooth.comp (contDiff_const.add contDiff_id)
  · exact lowerConnection_smooth.comp (contDiff_const.add contDiff_id)
  · exact bottomCap_smooth.comp (contDiff_const.add contDiff_id)

theorem followingConnection_smooth (i : Fin 4) :
    ContDiff ℝ ∞ (followingConnection i) := by
  fin_cases i
  · exact upperConnection_smooth.comp (contDiff_id.sub contDiff_const)
  · exact lowerConnection_smooth.comp (contDiff_id.sub contDiff_const)
  · exact bottomCap_smooth.comp (contDiff_id.sub contDiff_const)
  · exact topCap_smooth.comp (contDiff_id.sub contDiff_const)

theorem previousConnection_ray (i : Fin 4) {s : ℝ} (hs : 0 ≤ s) :
    previousConnection i s = boxRay i s := by
  fin_cases i
  · dsimp [previousConnection]; rw [topCap_right_collar (by linarith)]
    ext j; fin_cases j <;> simp [boxRay]; ring
  · dsimp [previousConnection]; rw [upperConnection_right_collar (by linarith)]
    ext j; fin_cases j <;> simp [boxRay]; ring
  · dsimp [previousConnection]; rw [lowerConnection_right_collar (by linarith)]
    ext j; fin_cases j <;> simp [boxRay]; ring
  · dsimp [previousConnection]; rw [bottomCap_right_collar (by linarith)]
    ext j; fin_cases j <;> simp [boxRay]; ring

theorem followingConnection_ray (i : Fin 4) {s : ℝ} (hs : s ≤ 1) :
    followingConnection i s = boxRay i s := by
  fin_cases i
  · dsimp [followingConnection]; rw [upperConnection_left_collar (by linarith)]
    ext j; fin_cases j <;> simp [boxRay]; ring
  · dsimp [followingConnection]; rw [lowerConnection_left_collar (by linarith)]
    ext j; fin_cases j <;> simp [boxRay]; ring
  · dsimp [followingConnection]; rw [bottomCap_left_collar (by linarith)]
    ext j; fin_cases j <;> simp [boxRay]; ring
  · dsimp [followingConnection]; rw [topCap_left_collar (by linarith)]
    ext j; fin_cases j <;> simp [boxRay]; ring

/-- Finite actual smooth extension; the box itself is unchanged on [0,1]. -/
def extendedBox {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k))
    (i : Fin 4) (s : ℝ) : R3 :=
  directedBox u v i s + previousConnection i s + followingConnection i s
    - boxRay i s - boxRay i s

theorem extendedBox_smooth {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k))
    (i : Fin 4) : ContDiff ℝ ∞ (extendedBox u v i) := by
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℝ ∞ (fun s =>
    directedBox u v i s j + previousConnection i s j + followingConnection i s j
      - boxRay i s j - boxRay i s j)
  exact ((((contDiff_pi.mp (directedBox_smooth u v i) j).add
    (contDiff_pi.mp (previousConnection_smooth i) j)).add
    (contDiff_pi.mp (followingConnection_smooth i) j)).sub
    (contDiff_pi.mp (boxRay_smooth i) j)).sub (contDiff_pi.mp (boxRay_smooth i) j)

theorem extendedBox_eq_previous {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k))
    (i : Fin 4) {s : ℝ} (hs : s ≤ 0) :
    extendedBox u v i s = previousConnection i s := by
  rw [extendedBox, directedBox_outside u v i (Or.inl hs),
    followingConnection_ray i (by linarith)]
  ext j
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

theorem extendedBox_eq_directed {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k))
    (i : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    extendedBox u v i s = directedBox u v i s := by
  rw [extendedBox, previousConnection_ray i hs.1, followingConnection_ray i hs.2]
  ext j
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

theorem extendedBox_eq_following {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k))
    (i : Fin 4) {s : ℝ} (hs : 1 ≤ s) :
    extendedBox u v i s = followingConnection i s := by
  rw [extendedBox, directedBox_outside u v i (Or.inr hs),
    previousConnection_ray i (by linarith)]
  ext j
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

theorem extendedBox_start_seam {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k))
    (i : Fin 4) : previousConnection i =ᶠ[𝓝 0] extendedBox u v i := by
  have he : Iio (1 : ℝ) ∈ 𝓝 0 := Iio_mem_nhds (by norm_num)
  filter_upwards [directedBox_left_germ u v i, he] with s hbox hs
  by_cases hneg : s ≤ 0
  · exact (extendedBox_eq_previous u v i hneg).symm
  · rw [extendedBox_eq_directed u v i ⟨(lt_of_not_ge hneg).le, hs.le⟩, hbox]
    exact previousConnection_ray i ((lt_of_not_ge hneg).le)

theorem extendedBox_end_seam {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k))
    (i : Fin 4) :
    (fun s => extendedBox u v i (1 + s)) =ᶠ[𝓝 0]
      (fun s => followingConnection i (1 + s)) := by
  have he : Ioi (-1 : ℝ) ∈ 𝓝 0 := Ioi_mem_nhds (by norm_num)
  filter_upwards [directedBox_right_germ u v i, he] with s hbox hs
  change (-1 : ℝ) < s at hs
  by_cases hpos : 0 ≤ s
  · exact extendedBox_eq_following u v i (s := 1 + s) (by linarith)
  · have hmid : extendedBox u v i (1 + s) = directedBox u v i (1 + s) :=
      extendedBox_eq_directed u v i (s := 1 + s) ⟨by linarith, by linarith⟩
    rw [hmid, hbox]
    have hr : followingConnection i (1 + s) = boxRay i (1 + s) :=
      followingConnection_ray i (s := 1 + s) (by linarith)
    exact hr.symm

/-- Globally smooth actual arcs with the literal prescribed compact intervals. -/
def arc {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k))
    (i : Fin 8) : ℝ → R3 :=
  if i.val % 2 = 0 then extendedBox u v (pairIndex i)
    else actualConnection (pairIndex i)

theorem arc_smooth {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k))
    (i : Fin 8) : ContDiff ℝ ∞ (arc u v i) := by
  unfold arc
  split_ifs
  · exact extendedBox_smooth u v _
  · exact actualConnection_smooth _

theorem arc_eq_prescribed {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k))
    (i : Fin 8) {s : ℝ} (hs : s ∈ Icc 0 (arcLength i)) :
    arc u v i s = prescribedArc u v i s := by
  by_cases h : i.val % 2 = 0
  · simp only [arc, prescribedArc, ite_eq_left h]
    exact extendedBox_eq_directed u v _ (by simpa only [arcLength, ite_eq_left h] using hs)
  · simp only [arc, prescribedArc, ite_eq_right h]

@[simp] theorem next_eq (i : Fin 8) :
    finRotate 8 i = ![(1 : Fin 8), 2, 3, 4, 5, 6, 7, 0] i := by
  fin_cases i <;> decide

/-- Function equality on full seam neighborhoods, including the closing seam. -/
theorem arc_seam {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k)) (i : Fin 8) :
    (fun s => arc u v i (arcLength i + s)) =ᶠ[𝓝 0]
      arc u v (finRotate 8 i) := by
  rw [next_eq]
  fin_cases i
  · simpa [arc, arcLength, pairIndex, actualConnection, connectionLength, followingConnection] using extendedBox_end_seam u v 0
  · simpa [arc, arcLength, pairIndex, actualConnection, connectionLength, previousConnection] using extendedBox_start_seam u v 1
  · simpa [arc, arcLength, pairIndex, actualConnection, connectionLength, followingConnection] using extendedBox_end_seam u v 1
  · simpa [arc, arcLength, pairIndex, actualConnection, connectionLength, previousConnection] using extendedBox_start_seam u v 2
  · simpa [arc, arcLength, pairIndex, actualConnection, connectionLength, followingConnection] using extendedBox_end_seam u v 2
  · simpa [arc, arcLength, pairIndex, actualConnection, connectionLength, previousConnection] using extendedBox_start_seam u v 3
  · simpa [arc, arcLength, pairIndex, actualConnection, connectionLength, followingConnection] using extendedBox_end_seam u v 3
  · simpa [arc, arcLength, pairIndex, actualConnection, connectionLength, previousConnection] using extendedBox_start_seam u v 0

private theorem fderiv_injective_of_leftInverse
    (f : ℝ → R3) (g : R3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hgf : LeftInverse g f) (s : ℝ) : Injective (fderiv ℝ f s) := by
  have hd := ((hg.differentiable (by simp) (f s)).hasFDerivAt).comp s
    ((hf.differentiable (by simp) s).hasFDerivAt)
  have he : g ∘ f = id := funext hgf
  have hid : (fderiv ℝ g (f s)).comp (fderiv ℝ f s) =
      ContinuousLinearMap.id ℝ ℝ := by
    simpa [he] using hd.fderiv.symm
  intro a b hab
  have h := congrArg (fderiv ℝ g (f s)) hab
  change ((fderiv ℝ g (f s)).comp (fderiv ℝ f s)) a =
    ((fderiv ℝ g (f s)).comp (fderiv ℝ f s)) b at h
  rw [hid] at h
  exact h

private theorem deriv_ne_zero_of_fderiv_injective (f : ℝ → R3) (s : ℝ)
    (hi : Injective (fderiv ℝ f s)) : deriv f s ≠ 0 := by
  intro hz
  have h : (fderiv ℝ f s) 1 = (fderiv ℝ f s) 0 := by
    rw [fderiv_apply_one_eq_deriv, hz, map_zero]
  have he := hi h
  norm_num at he

/-- Actual smooth left-inverse clocks for the four directed boxes. -/
def directedBoxClock (i : Fin 4) (x : R3) : ℝ :=
  ![leftBoxClock x, 1 - rightBoxClock x, 1 - leftBoxClock x, rightBoxClock x] i

theorem directedBoxClock_smooth (i : Fin 4) :
    ContDiff ℝ ∞ (directedBoxClock i) := by
  fin_cases i
  · exact leftBoxClock_smooth
  · exact contDiff_const.sub rightBoxClock_smooth
  · exact contDiff_const.sub leftBoxClock_smooth
  · exact rightBoxClock_smooth

@[simp] theorem directedBoxClock_directedBox {n k : ℕ}
    (u : Word (2 * n)) (v : Word (2 * k)) (i : Fin 4) (s : ℝ) :
    directedBoxClock i (directedBox u v i s) = s := by
  fin_cases i <;> simp [directedBoxClock, directedBox]

theorem directedBox_regular {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k))
    (i : Fin 4) (s : ℝ) : deriv (directedBox u v i) s ≠ 0 :=
  deriv_ne_zero_of_fderiv_injective _ _ (fderiv_injective_of_leftInverse _ _
    (directedBox_smooth u v i) (directedBoxClock_smooth i)
      (directedBoxClock_directedBox u v i) s)

/-- Derivatives agree at both endpoints as well as in the interior of [0,1].
The proof uses unique differentiability of the closed interval, not an
unavailable open-neighborhood equality of the two exterior extensions. -/
private theorem deriv_eq_of_closed_interval (f g : ℝ → R3)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : ∀ s ∈ Icc (0 : ℝ) 1, f s = g s)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : deriv f s = deriv g s := by
  have hud := uniqueDiffOn_Icc_zero_one s hs
  have hraw : HasDerivWithinAt g (deriv g s) (Icc (0 : ℝ) 1) s :=
    ((hg.differentiable (by simp) s).hasDerivAt).hasDerivWithinAt
  have ht := hraw.congr_of_mem he hs
  have hactual : HasDerivWithinAt f (deriv f s) (Icc (0 : ℝ) 1) s :=
    ((hf.differentiable (by simp) s).hasDerivAt).hasDerivWithinAt
  exact (hactual.derivWithin hud).symm.trans (ht.derivWithin hud)

theorem extendedBox_deriv_eq {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k))
    (i : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    deriv (extendedBox u v i) s = deriv (directedBox u v i) s :=
  deriv_eq_of_closed_interval _ _ (extendedBox_smooth u v i) (directedBox_smooth u v i)
    (fun _ hx => extendedBox_eq_directed u v i hx) hs

theorem extendedBox_regular {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k))
    (i : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    deriv (extendedBox u v i) s ≠ 0 := by
  rw [extendedBox_deriv_eq u v i hs]
  exact directedBox_regular u v i s

private theorem upper_regular (s : ℝ) : deriv upperConnection s ≠ 0 :=
  deriv_ne_zero_of_fderiv_injective _ _ (fderiv_injective_of_leftInverse _ _
    upperConnection_smooth upperConnectionClock_smooth upperConnectionClock_upperConnection s)

private theorem lower_regular (s : ℝ) : deriv lowerConnection s ≠ 0 :=
  deriv_ne_zero_of_fderiv_injective _ _ (fderiv_injective_of_leftInverse _ _
    lowerConnection_smooth lowerConnectionClock_smooth lowerConnectionClock_lowerConnection s)

private theorem connection_regular (i : Fin 4) (s : ℝ) :
    deriv (actualConnection i) s ≠ 0 := by
  fin_cases i
  · exact upper_regular s
  · exact lower_regular s
  · exact deriv_ne_zero_of_fderiv_injective _ _ (bottomCap_fderiv_injective s)
  · exact deriv_ne_zero_of_fderiv_injective _ _ (topCap_fderiv_injective s)

/-- Actual regularity on all eight closed source pieces. -/
theorem arc_regular {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k))
    (i : Fin 8) {s : ℝ} (hs : s ∈ Icc 0 (arcLength i)) :
    deriv (arc u v i) s ≠ 0 := by
  by_cases h : i.val % 2 = 0
  · rw [arc, ite_eq_left h]
    exact extendedBox_regular u v _ (by simpa only [arcLength, ite_eq_left h] using hs)
  · rw [arc, ite_eq_right h]
    exact connection_regular _ s




/-- Actual directed collar vectors, all with coordinate speed two. -/
def boxVelocity (i : Fin 4) : R3 :=
  ![![2, 0, 0], ![0, -2, 0], ![-2, 0, 0], ![0, 2, 0]] i

theorem boxRay_hasDerivAt (i : Fin 4) (s : ℝ) :
    HasDerivAt (boxRay i) (boxVelocity i) s := by
  fin_cases i
  · change HasDerivAt (fun t : ℝ => ![-4 + 2 * t, 1, 0]) ![2, 0, 0] s
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases j
    · change HasDerivAt (fun t : ℝ => -4 + 2 * t) 2 s
      simpa using! ((hasDerivAt_id s).const_mul 2).const_add (-4)
    · change HasDerivAt (fun t : ℝ => 1) 0 s
      simpa using! hasDerivAt_const s (1 : ℝ)
    · change HasDerivAt (fun t : ℝ => 0) 0 s
      simpa using! hasDerivAt_const s (0 : ℝ)
  · change HasDerivAt (fun t : ℝ => ![2, 1 - 2 * t, 0]) ![0, -2, 0] s
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases j
    · change HasDerivAt (fun t : ℝ => 2) 0 s
      simpa using! hasDerivAt_const s (2 : ℝ)
    · change HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) s
      simpa using! ((hasDerivAt_id s).const_mul 2).const_sub 1
    · change HasDerivAt (fun t : ℝ => 0) 0 s
      simpa using! hasDerivAt_const s (0 : ℝ)
  · change HasDerivAt (fun t : ℝ => ![-2 - 2 * t, -1, 0]) ![-2, 0, 0] s
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases j
    · change HasDerivAt (fun t : ℝ => -2 - 2 * t) (-2) s
      simpa using! ((hasDerivAt_id s).const_mul 2).const_sub (-2)
    · change HasDerivAt (fun t : ℝ => -1) 0 s
      simpa using! hasDerivAt_const s (-1 : ℝ)
    · change HasDerivAt (fun t : ℝ => 0) 0 s
      simpa using! hasDerivAt_const s (0 : ℝ)
  · change HasDerivAt (fun t : ℝ => ![4, -1 + 2 * t, 0]) ![0, 2, 0] s
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases j
    · change HasDerivAt (fun t : ℝ => 4) 0 s
      simpa using! hasDerivAt_const s (4 : ℝ)
    · change HasDerivAt (fun t : ℝ => -1 + 2 * t) 2 s
      simpa using! ((hasDerivAt_id s).const_mul 2).const_add (-1)
    · change HasDerivAt (fun t : ℝ => 0) 0 s
      simpa using! hasDerivAt_const s (0 : ℝ)

private theorem deriv_shift (f : ℝ → R3) (hf : ContDiff ℝ ∞ f) (L : ℝ) :
    deriv (fun s => f (L + s)) 0 = deriv f L := by
  have h := ((hf.differentiable (by simp) (L + 0)).hasDerivAt).scomp 0
    ((hasDerivAt_id (0 : ℝ)).const_add L)
  simpa only [Function.comp_def, add_zero, one_smul] using! h.deriv

theorem directedBox_initial_deriv {n k : ℕ}
    (u : Word (2 * n)) (v : Word (2 * k)) (i : Fin 4) :
    deriv (directedBox u v i) 0 = boxVelocity i :=
  (directedBox_left_germ u v i).deriv_eq.trans (boxRay_hasDerivAt i 0).deriv

theorem directedBox_final_deriv {n k : ℕ}
    (u : Word (2 * n)) (v : Word (2 * k)) (i : Fin 4) :
    deriv (directedBox u v i) 1 = boxVelocity i := by
  have h := (directedBox_right_germ u v i).deriv_eq
  rw [deriv_shift _ (directedBox_smooth u v i),
    deriv_shift _ (boxRay_smooth i)] at h
  exact h.trans (boxRay_hasDerivAt i 1).deriv

theorem extendedBox_initial_deriv {n k : ℕ}
    (u : Word (2 * n)) (v : Word (2 * k)) (i : Fin 4) :
    deriv (extendedBox u v i) 0 = boxVelocity i := by
  rw [extendedBox_deriv_eq u v i (by norm_num), directedBox_initial_deriv]

theorem extendedBox_final_deriv {n k : ℕ}
    (u : Word (2 * n)) (v : Word (2 * k)) (i : Fin 4) :
    deriv (extendedBox u v i) 1 = boxVelocity i := by
  rw [extendedBox_deriv_eq u v i (by norm_num), directedBox_final_deriv]

/-- Exact initial directed velocities in the eight-piece cycle. -/
def initialVelocity (i : Fin 8) : R3 :=
  ![![2, 0, 0], ![2, 0, 0], ![0, -2, 0], ![0, -2, 0],
    ![-2, 0, 0], ![-2, 0, 0], ![0, 2, 0], ![0, 2, 0]] i

theorem arc_initial_deriv {n k : ℕ}
    (u : Word (2 * n)) (v : Word (2 * k)) (i : Fin 8) :
    deriv (arc u v i) 0 = initialVelocity i := by
  fin_cases i
  · exact extendedBox_initial_deriv u v 0
  · have h := (arc_seam u v (0 : Fin 8)).deriv_eq
    rw [deriv_shift _ (arc_smooth u v 0)] at h
    change deriv (extendedBox u v 0) 1 = deriv upperConnection 0 at h
    exact h.symm.trans (extendedBox_final_deriv u v 0)
  · exact extendedBox_initial_deriv u v 1
  · have h := (arc_seam u v (2 : Fin 8)).deriv_eq
    rw [deriv_shift _ (arc_smooth u v 2)] at h
    change deriv (extendedBox u v 1) 1 = deriv lowerConnection 0 at h
    exact h.symm.trans (extendedBox_final_deriv u v 1)
  · exact extendedBox_initial_deriv u v 2
  · exact bottomCap_hasDerivAt_zero.deriv
  · exact extendedBox_initial_deriv u v 3
  · exact topCap_hasDerivAt_zero.deriv

/-- Actual speed and directed velocity agree across every boundary, including wrap. -/
theorem arc_final_deriv {n k : ℕ}
    (u : Word (2 * n)) (v : Word (2 * k)) (i : Fin 8) :
    deriv (arc u v i) (arcLength i) = initialVelocity (finRotate 8 i) := by
  have h := (arc_seam u v i).deriv_eq
  rw [deriv_shift _ (arc_smooth u v i)] at h
  exact h.trans (arc_initial_deriv u v _)

theorem initialVelocity_quadratic (i : Fin 8) :
    (initialVelocity i 0)^2 + (initialVelocity i 1)^2 +
      (initialVelocity i 2)^2 = 4 := by
  fin_cases i <;> norm_num [initialVelocity]


/-- Actual even-word endpoints in the fixed physical coordinates. -/
theorem leftBox_start {n : ℕ} (u : Word (2 * n)) (i : Fin 2) :
    leftBox u i 0 = ![-4, strandSign i, 0] := by
  rw [leftBox_left_endpoint, leftEndpoint_coordinates]
  norm_num

theorem leftBox_end {n : ℕ} (u : Word (2 * n)) (i : Fin 2) :
    leftBox u i 1 = ![-2, strandSign i, 0] := by
  rw [leftBox_right_endpoint, even_endLabel, leftEndpoint_coordinates]
  norm_num

theorem rightBox_start {k : ℕ} (v : Word (2 * k)) (i : Fin 2) :
    rightBox v i 0 = ![3 - strandSign i, -1, 0] := by
  rw [rightBox_left_endpoint, rightEndpoint_coordinates]
  norm_num

theorem rightBox_end {k : ℕ} (v : Word (2 * k)) (i : Fin 2) :
    rightBox v i 1 = ![3 - strandSign i, 1, 0] := by
  rw [rightBox_right_endpoint, even_endLabel, rightEndpoint_coordinates]
  norm_num

private theorem reversed_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩

private theorem prescribed_incidence_ordered {n k : ℕ}
    (u : Word (2 * n)) (v : Word (2 * k))
    (i j : Fin 8) (hij : i ≤ j) {s t : ℝ}
    (hs : s ∈ Icc 0 (arcLength i)) (ht : t ∈ Icc 0 (arcLength j))
    (he : prescribedArc u v i s = prescribedArc u v j t) :
    (i = j ∧ s = t) ∨
    (j = finRotate 8 i ∧ s = arcLength i ∧ t = 0) ∨
    (i = finRotate 8 j ∧ s = 0 ∧ t = arcLength j) := by
  fin_cases i <;> fin_cases j <;> norm_num at hij
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change leftBox u 0 s = leftBox u 0 t at he
    exact Or.inl ⟨rfl, (leftBox_isSmoothEmbedding u 0).2.injective he⟩
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 2 at ht
    change leftBox u 0 s = upperConnection t at he
    have h := upperConnection_eq_leftBox_sources u 0 ht hs he.symm
    exact Or.inr (Or.inl ⟨by decide, h.2, h.1⟩)
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change leftBox u 0 s = rightBox v 0 (1 - t) at he
    exact False.elim (leftBox_ne_rightBox u v 0 0 hs (reversed_mem ht) he)
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 2 at ht
    change leftBox u 0 s = lowerConnection t at he
    have h := lowerConnection_eq_leftBox_sources u 0 ht hs he.symm
    have hs' : s = 1 := by linarith [h.1, h.2]
    have ht' : t = 2 := by linarith [h.1, h.2]
    subst s
    subst t
    have hc := congrFun he 1
    norm_num [leftBox_start, leftBox_end, rightBox_start, rightBox_end, strandSign] at hc
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change leftBox u 0 s = leftBox u 1 (1 - t) at he
    have h : ((0 : Fin 2), s) = (1, 1 - t) := leftBox_union_injective u he
    have hlabel := congrArg Prod.fst h
    norm_num at hlabel
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 10 at ht
    change leftBox u 0 s = bottomCap t at he
    have h := bottomCap_eq_leftBox_sources u 0 ht hs he.symm
    have hs' : s = 0 := by linarith [h.1, h.2]
    have ht' : t = 0 := by linarith [h.1, h.2]
    subst s
    subst t
    have hc := congrFun he 1
    norm_num [leftBox_start, leftBox_end, rightBox_start, rightBox_end, strandSign] at hc
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change leftBox u 0 s = rightBox v 1 t at he
    exact False.elim (leftBox_ne_rightBox u v 0 1 hs ht he)
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 10 at ht
    change leftBox u 0 s = topCap t at he
    have h := topCap_eq_leftBox_sources u 0 ht hs he.symm
    exact Or.inr (Or.inr ⟨by decide, h.2, h.1⟩)
  · change s ∈ Icc (0 : ℝ) 2 at hs
    change t ∈ Icc (0 : ℝ) 2 at ht
    change upperConnection s = upperConnection t at he
    exact Or.inl ⟨rfl, upperConnection_isSmoothEmbedding.2.injective he⟩
  · change s ∈ Icc (0 : ℝ) 2 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change upperConnection s = rightBox v 0 (1 - t) at he
    have h := upperConnection_eq_rightBox_sources v 0 hs (reversed_mem ht) he
    exact Or.inr (Or.inl ⟨by decide, h.1, by linarith [h.2]⟩)
  · change s ∈ Icc (0 : ℝ) 2 at hs
    change t ∈ Icc (0 : ℝ) 2 at ht
    change upperConnection s = lowerConnection t at he
    exact False.elim (upperConnection_ne_lowerConnection hs ht he)
  · change s ∈ Icc (0 : ℝ) 2 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change upperConnection s = leftBox u 1 (1 - t) at he
    have h := upperConnection_eq_leftBox_sources u 1 hs (reversed_mem ht) he
    have hs' : s = 0 := by linarith [h.1, h.2]
    have ht' : t = 0 := by linarith [h.1, h.2]
    subst s
    subst t
    have hc := congrFun he 1
    norm_num [leftBox_start, leftBox_end, rightBox_start, rightBox_end, strandSign] at hc
  · change s ∈ Icc (0 : ℝ) 2 at hs
    change t ∈ Icc (0 : ℝ) 10 at ht
    change upperConnection s = bottomCap t at he
    exact False.elim (bottomCap_ne_upperConnection ht hs he.symm)
  · change s ∈ Icc (0 : ℝ) 2 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change upperConnection s = rightBox v 1 t at he
    have h := upperConnection_eq_rightBox_sources v 1 hs ht he
    have hs' : s = 2 := by linarith [h.1, h.2]
    have ht' : t = 1 := by linarith [h.1, h.2]
    subst s
    subst t
    have hc := congrFun he 0
    norm_num [leftBox_start, leftBox_end, rightBox_start, rightBox_end, strandSign] at hc
  · change s ∈ Icc (0 : ℝ) 2 at hs
    change t ∈ Icc (0 : ℝ) 10 at ht
    change upperConnection s = topCap t at he
    exact False.elim (topCap_ne_upperConnection ht hs he.symm)
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change rightBox v 0 (1 - s) = rightBox v 0 (1 - t) at he
    exact Or.inl ⟨rfl, by have hh := (rightBox_isSmoothEmbedding v 0).2.injective he; linarith⟩
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 2 at ht
    change rightBox v 0 (1 - s) = lowerConnection t at he
    have h := lowerConnection_eq_rightBox_sources v 0 ht (reversed_mem hs) he.symm
    exact Or.inr (Or.inl ⟨by decide, by
      change s = 1
      linarith [h.2], h.1⟩)
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change rightBox v 0 (1 - s) = leftBox u 1 (1 - t) at he
    exact False.elim (leftBox_ne_rightBox u v 1 0 (reversed_mem ht) (reversed_mem hs) he.symm)
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 10 at ht
    change rightBox v 0 (1 - s) = bottomCap t at he
    have h := bottomCap_eq_rightBox_sources v 0 ht (reversed_mem hs) he.symm
    have hs' : s = 1 := by linarith [h.1, h.2]
    have ht' : t = 10 := by linarith [h.1, h.2]
    subst s
    subst t
    have hc := congrFun he 0
    norm_num [leftBox_start, leftBox_end, rightBox_start, rightBox_end, strandSign] at hc
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change rightBox v 0 (1 - s) = rightBox v 1 t at he
    have h : ((0 : Fin 2), 1 - s) = (1, t) := rightBox_union_injective v he
    have hlabel := congrArg Prod.fst h
    norm_num at hlabel
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 10 at ht
    change rightBox v 0 (1 - s) = topCap t at he
    have h := topCap_eq_rightBox_sources v 0 ht (reversed_mem hs) he.symm
    have hs' : s = 0 := by linarith [h.1, h.2]
    have ht' : t = 0 := by linarith [h.1, h.2]
    subst s
    subst t
    have hc := congrFun he 0
    norm_num [leftBox_start, leftBox_end, rightBox_start, rightBox_end, strandSign] at hc
  · change s ∈ Icc (0 : ℝ) 2 at hs
    change t ∈ Icc (0 : ℝ) 2 at ht
    change lowerConnection s = lowerConnection t at he
    exact Or.inl ⟨rfl, lowerConnection_isSmoothEmbedding.2.injective he⟩
  · change s ∈ Icc (0 : ℝ) 2 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change lowerConnection s = leftBox u 1 (1 - t) at he
    have h := lowerConnection_eq_leftBox_sources u 1 hs (reversed_mem ht) he
    exact Or.inr (Or.inl ⟨by decide, h.1, by linarith [h.2]⟩)
  · change s ∈ Icc (0 : ℝ) 2 at hs
    change t ∈ Icc (0 : ℝ) 10 at ht
    change lowerConnection s = bottomCap t at he
    exact False.elim (bottomCap_ne_lowerConnection ht hs he.symm)
  · change s ∈ Icc (0 : ℝ) 2 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change lowerConnection s = rightBox v 1 t at he
    have h := lowerConnection_eq_rightBox_sources v 1 hs ht he
    have hs' : s = 0 := by linarith [h.1, h.2]
    have ht' : t = 0 := by linarith [h.1, h.2]
    subst s
    subst t
    have hc := congrFun he 0
    norm_num [leftBox_start, leftBox_end, rightBox_start, rightBox_end, strandSign] at hc
  · change s ∈ Icc (0 : ℝ) 2 at hs
    change t ∈ Icc (0 : ℝ) 10 at ht
    change lowerConnection s = topCap t at he
    exact False.elim (topCap_ne_lowerConnection ht hs he.symm)
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change leftBox u 1 (1 - s) = leftBox u 1 (1 - t) at he
    exact Or.inl ⟨rfl, by have hh := (leftBox_isSmoothEmbedding u 1).2.injective he; linarith⟩
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 10 at ht
    change leftBox u 1 (1 - s) = bottomCap t at he
    have h := bottomCap_eq_leftBox_sources u 1 ht (reversed_mem hs) he.symm
    exact Or.inr (Or.inl ⟨by decide, by
      change s = 1
      linarith [h.2], h.1⟩)
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change leftBox u 1 (1 - s) = rightBox v 1 t at he
    exact False.elim (leftBox_ne_rightBox u v 1 1 (reversed_mem hs) ht he)
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 10 at ht
    change leftBox u 1 (1 - s) = topCap t at he
    have h := topCap_eq_leftBox_sources u 1 ht (reversed_mem hs) he.symm
    have hs' : s = 1 := by linarith [h.1, h.2]
    have ht' : t = 10 := by linarith [h.1, h.2]
    subst s
    subst t
    have hc := congrFun he 1
    norm_num [leftBox_start, leftBox_end, rightBox_start, rightBox_end, strandSign] at hc
  · change s ∈ Icc (0 : ℝ) 10 at hs
    change t ∈ Icc (0 : ℝ) 10 at ht
    change bottomCap s = bottomCap t at he
    exact Or.inl ⟨rfl, bottomCap_injOn hs ht he⟩
  · change s ∈ Icc (0 : ℝ) 10 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change bottomCap s = rightBox v 1 t at he
    have h := bottomCap_eq_rightBox_sources v 1 hs ht he
    exact Or.inr (Or.inl ⟨by decide, h.1, h.2⟩)
  · change s ∈ Icc (0 : ℝ) 10 at hs
    change t ∈ Icc (0 : ℝ) 10 at ht
    change bottomCap s = topCap t at he
    exact False.elim (topCap_ne_bottomCap ht hs he.symm)
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 1 at ht
    change rightBox v 1 s = rightBox v 1 t at he
    exact Or.inl ⟨rfl, (rightBox_isSmoothEmbedding v 1).2.injective he⟩
  · change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) 10 at ht
    change rightBox v 1 s = topCap t at he
    have h := topCap_eq_rightBox_sources v 1 ht hs he.symm
    exact Or.inr (Or.inl ⟨by decide, h.2, h.1⟩)
  · change s ∈ Icc (0 : ℝ) 10 at hs
    change t ∈ Icc (0 : ℝ) 10 at ht
    change topCap s = topCap t at he
    exact Or.inl ⟨rfl, topCap_injOn hs ht he⟩

/-- Actual compact-arc collisions are precisely same-piece points or adjacent endpoints. -/
theorem prescribedArc_incidence {n k : ℕ}
    (u : Word (2 * n)) (v : Word (2 * k))
    (i j : Fin 8) {s t : ℝ}
    (hs : s ∈ Icc 0 (arcLength i)) (ht : t ∈ Icc 0 (arcLength j))
    (he : prescribedArc u v i s = prescribedArc u v j t) :
    (i = j ∧ s = t) ∨
    (j = finRotate 8 i ∧ s = arcLength i ∧ t = 0) ∨
    (i = finRotate 8 j ∧ s = 0 ∧ t = arcLength j) := by
  rcases le_total i j with hij | hji
  · exact prescribed_incidence_ordered u v i j hij hs ht he
  · rcases prescribed_incidence_ordered u v j i hji ht hs he.symm with h | h | h
    · exact Or.inl ⟨h.1.symm, h.2.symm⟩
    · exact Or.inr (Or.inr ⟨h.1, h.2.2, h.2.1⟩)
    · exact Or.inr (Or.inl ⟨h.1, h.2.2, h.2.1⟩)

theorem arc_incidence {n k : ℕ}
    (u : Word (2 * n)) (v : Word (2 * k))
    (i j : Fin 8) {s t : ℝ}
    (hs : s ∈ Icc 0 (arcLength i)) (ht : t ∈ Icc 0 (arcLength j))
    (he : arc u v i s = arc u v j t) :
    (i = j ∧ s = t) ∨
    (j = finRotate 8 i ∧ s = arcLength i ∧ t = 0) ∨
    (i = finRotate 8 j ∧ s = 0 ∧ t = arcLength j) := by
  rw [arc_eq_prescribed u v i hs, arc_eq_prescribed u v j ht] at he
  exact prescribedArc_incidence u v i j hs ht he


/-- Actual finite geometric data: every proof field is proved above from coordinates. -/
def data {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k)) :
    FiniteRegularArcCircle.Data 8 R3 where
  two_le := by norm_num
  length := arcLength
  length_pos := arcLength_pos
  arc := arc u v
  arc_smooth := arc_smooth u v
  arc_regular := fun i _ hs => arc_regular u v i hs
  seam := arc_seam u v
  incidence := fun i j _ _ hs ht he => arc_incidence u v i j hs ht he

theorem data_period_eq {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k)) :
    (data u v).period = 28 := by
  rw [FiniteRegularArcCircle.Data.period_eq_sum]
  change (∑ i : Fin 8, arcLength i) = 28
  norm_num [arcLength, pairIndex, connectionLength, Fin.sum_univ_succ]

theorem data_clock_eq {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k))
    (i : Fin 8) : (data u v).clock i.val = arcOffset i := by
  fin_cases i <;>
    norm_num [FiniteRegularArcCircle.Data.clock, FiniteRegularArcCircle.Data.lengthAt,
      data, arcLength, pairIndex, connectionLength, arcOffset, Finset.sum_range_succ]

/-- The actual finite-piece concatenation, with no pre-existing family curve as input. -/
def rawCurve {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k)) : ℝ → R3 :=
  (data u v).rawCurve

/-- Actual smooth periodic concatenation with proved period 28. -/
def periodicCurve {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k)) : ℝ → R3 :=
  (data u v).periodicCurve

/-- Actual quotient descent of the independent periodic curve to Circle. -/
def circleCurve {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k)) : Circle → R3 :=
  (data u v).circleCurve

theorem rawCurve_smooth {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k)) :
    ContDiff ℝ ∞ (rawCurve u v) := (data u v).rawCurve_smooth

theorem periodicCurve_periodic {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k)) :
    Function.Periodic (periodicCurve u v) 28 := by
  simpa only [periodicCurve, data_period_eq] using (data u v).periodicCurve_periodic

theorem periodicCurve_smooth {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k)) :
    ContDiff ℝ ∞ (periodicCurve u v) := (data u v).periodicCurve_smooth

theorem periodicCurve_regular {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k))
    (t : ℝ) : deriv (periodicCurve u v) t ≠ 0 := (data u v).periodicCurve_regular t

theorem periodicCurve_eq_raw {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 28) :
    periodicCurve u v t = rawCurve u v t := by
  exact (data u v).periodicCurve_eq_raw t (by simpa only [data_period_eq] using ht)

/-- Literal closed-interval schedule on the actual Circle, including every seam endpoint. -/
theorem circleCurve_scaled_exp_arc {n k : ℕ}
    (u : Word (2 * n)) (v : Word (2 * k))
    (i : Fin 8) {s : ℝ} (hs : s ∈ Icc 0 (arcLength i)) :
    circleCurve u v (Circle.exp (2 * Real.pi / 28 * (arcOffset i + s))) =
      prescribedArc u v i s := by
  have h := (data u v).circleCurve_scaled_exp_arc i s hs
  rw [data_period_eq, data_clock_eq] at h
  exact h.trans (arc_eq_prescribed u v i hs)

theorem circleCurve_range {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k)) :
    Set.range (circleCurve u v) =
      ⋃ i : Fin 8, prescribedArc u v i '' Icc 0 (arcLength i) := by
  rw [circleCurve, FiniteRegularArcCircle.Data.circleCurve_range]
  apply congrArg (fun f : Fin 8 → Set R3 => ⋃ i, f i)
  funext i
  apply Set.image_congr
  intro s hs
  exact arc_eq_prescribed u v i hs

/-- Genuine native circle embedding proved from actual finite-piece separation. -/
theorem circleCurve_isSmoothEmbedding {n k : ℕ}
    (u : Word (2 * n)) (v : Word (2 * k)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, R3) ∞ (circleCurve u v) :=
  (data u v).circleCurve_isSmoothEmbedding

/-- A concrete actual space embedding obtained from the proved independent curve. -/
def spaceEmbedding {n k : ℕ} (u : Word (2 * n)) (v : Word (2 * k)) :
    TauCeti.SmoothCircleEmbedding 𝓘(ℝ, R3) R3 :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (circleCurve u v)
    (circleCurve_isSmoothEmbedding u v)

@[simp] theorem spaceEmbedding_apply {n k : ℕ}
    (u : Word (2 * n)) (v : Word (2 * k)) (z : Circle) :
    spaceEmbedding u v z = circleCurve u v z := rfl


/-- Independent actual numerator embedding for two constant decreasing words.
This is a literal specialization of the constructed word closure, not a
renaming of any existing knot or diagram family. -/
def decreasingSpaceEmbedding (n k : ℕ) :
    TauCeti.SmoothCircleEmbedding 𝓘(ℝ, R3) R3 :=
  spaceEmbedding (decreasingWord n) (decreasingWord k)

/-- Exact first-box comparison input to the frozen generic phase, in physical coordinates. -/
theorem leftBox_decreasingWord_coordinates (n : ℕ) (i : Fin 2) (s : ℝ) :
    leftBox (decreasingWord n) i s =
      ![2 * s - 4, strandSign i * Real.cos (fullPhase n (sourceClock (2 * n) s)),
        strandSign i * Real.sin (fullPhase n (sourceClock (2 * n) s))] := by
  ext j
  fin_cases j <;>
    simp [leftBox, leftPlacement, normalizedMap, normalizedPhase,
      phase_decreasingWord_eq_fullPhase]
  ring

/-- Exact second-box comparison input; the pure quarter-turn preserves height sign. -/
theorem rightBox_decreasingWord_coordinates (k : ℕ) (i : Fin 2) (s : ℝ) :
    rightBox (decreasingWord k) i s =
      ![3 - strandSign i * Real.cos (fullPhase k (sourceClock (2 * k) s)),
        2 * s - 1, strandSign i * Real.sin (fullPhase k (sourceClock (2 * k) s))] := by
  ext j
  fin_cases j <;>
    simp [rightBox, rightPlacement, normalizedMap, normalizedPhase,
      phase_decreasingWord_eq_fullPhase]


end KnotHolonomy.Family.TwoBoxClosedCurve
