import KnotHolonomy.Family.NormalizedIntegerTangle

/-!
# Actual two-box placement and inner collared connections

This is the first geometric gluing stage of an independent two-integer-box
numerator construction. Actual finite signed words are placed in separate
boxes; the second box is rotated by the actual orientation-preserving
quarter-turn. Two explicit globally smooth embedded planar connections have
the exact required endpoints and straight collars.

The outer numerator caps and the embedded closed-circle curve remain a later
stage. No actualKnot/actualDiagram alias, Conway convention, mirror isotopy,
or assumed desired knot equivalence occurs in this module.
-/

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace KnotHolonomy.Family.TwoBoxTangleClosure

open IntegerTwistTangle NormalizedIntegerTangle SmoothTwistBox
open KnotHolonomy.Unknotting

abbrev R3 := SphereChart.R3

/-- A smooth actual left inverse proves immersion by the derivative chain rule. -/
private theorem fderiv_injective_of_smooth_leftInverse
    (f : ℝ → R3) (g : R3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hgf : LeftInverse g f) (s : ℝ) : Injective (fderiv ℝ f s) := by
  have hd := ((hg.differentiable (by simp) (f s)).hasFDerivAt).comp s
    ((hf.differentiable (by simp) s).hasFDerivAt)
  have he : g ∘ f = id := funext hgf
  have hid : (fderiv ℝ g (f s)).comp (fderiv ℝ f s) =
      ContinuousLinearMap.id ℝ ℝ := by
    simpa [he] using hd.fderiv.symm
  intro u v huv
  have h := congrArg (fderiv ℝ g (f s)) huv
  change ((fderiv ℝ g (f s)).comp (fderiv ℝ f s)) u =
    ((fderiv ℝ g (f s)).comp (fderiv ℝ f s)) v at h
  rw [hid] at h
  exact h

private theorem isSmoothEmbedding_of_smooth_leftInverse
    (f : ℝ → R3) (g : R3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hgf : LeftInverse g f) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, R3) ∞ f := by
  constructor
  · apply TauCeti.isImmersion_iff_forall_isImmersionAt.mpr
    intro s
    exact KnotHolonomy.Unknotting.DiagramEquivalence.isImmersionAt_of_injective_fderiv
      hf s (fderiv_injective_of_smooth_leftInverse f g hf hg hgf s)
  · exact hgf.isEmbedding hg.continuous hf.continuous

/-- Actual affine placement of the first box at centre (-3,0,0). -/
def leftPlacement (x : R3) : R3 := ![x 0 - 3, x 1, x 2]

/-- Actual quarter-turn followed by placement at centre (+3,0,0). -/
def rightPlacement (x : R3) : R3 := ![3 - x 1, x 0, x 2]

theorem rightPlacement_eq_translate_quarterTurn (x : R3) :
    rightPlacement x = ![quarterTurn x 0 + 3, quarterTurn x 1, quarterTurn x 2] := by
  ext j
  fin_cases j <;> simp [rightPlacement, quarterTurn]; ring

theorem leftPlacement_smooth : ContDiff ℝ ∞ leftPlacement := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact (contDiff_apply ℝ ℝ 0).sub contDiff_const
  · exact contDiff_apply ℝ ℝ 1
  · exact contDiff_apply ℝ ℝ 2

theorem rightPlacement_smooth : ContDiff ℝ ∞ rightPlacement := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact contDiff_const.sub (contDiff_apply ℝ ℝ 1)
  · exact contDiff_apply ℝ ℝ 0
  · exact contDiff_apply ℝ ℝ 2

theorem leftPlacement_injective : Injective leftPlacement := by
  intro x y h
  ext j
  fin_cases j
  · have h0 := congrFun h 0
    simp [leftPlacement] at h0
    exact h0
  · exact congrFun h 1
  · exact congrFun h 2

theorem rightPlacement_injective : Injective rightPlacement := by
  intro x y h
  ext j
  fin_cases j
  · exact congrFun h 1
  · have h0 := congrFun h 0
    simp [rightPlacement] at h0
    exact h0
  · exact congrFun h 2

/-- Actual independently generated first integer-box curves. -/
def leftBox {n : ℕ} (w : Word n) (i : Fin 2) (s : ℝ) : R3 :=
  leftPlacement (normalizedMap w i s)

/-- Actual independently generated quarter-turned second integer-box curves. -/
def rightBox {n : ℕ} (w : Word n) (i : Fin 2) (s : ℝ) : R3 :=
  rightPlacement (normalizedMap w i s)

/-- The reflected reciprocal second box is separately constructed. -/
def rightReciprocalBox {n : ℕ} (w : Word n) (i : Fin 2) (s : ℝ) : R3 :=
  rightPlacement (planeMirror (normalizedMap w i s))

theorem rightReciprocalBox_eq_negateWord {n : ℕ}
    (w : Word n) (i : Fin 2) (s : ℝ) :
    rightReciprocalBox w i s = rightBox (negateWord w) i s := by
  rw [rightBox, normalizedMap_negateWord]
  rfl

def leftBoxClock (x : R3) : ℝ := (x 0 + 4) / 2

def rightBoxClock (x : R3) : ℝ := (x 1 + 1) / 2

theorem leftBoxClock_smooth : ContDiff ℝ ∞ leftBoxClock :=
  ((contDiff_apply ℝ ℝ 0).add contDiff_const).div_const 2

theorem rightBoxClock_smooth : ContDiff ℝ ∞ rightBoxClock :=
  ((contDiff_apply ℝ ℝ 1).add contDiff_const).div_const 2

@[simp] theorem leftBoxClock_leftBox {n : ℕ} (w : Word n) (i : Fin 2) (s : ℝ) :
    leftBoxClock (leftBox w i s) = s := by
  simp [leftBoxClock, leftBox, leftPlacement, normalizedMap]
  ring

@[simp] theorem rightBoxClock_rightBox {n : ℕ} (w : Word n) (i : Fin 2) (s : ℝ) :
    rightBoxClock (rightBox w i s) = s := by
  simp [rightBoxClock, rightBox, rightPlacement, normalizedMap]

theorem leftBox_smooth {n : ℕ} (w : Word n) (i : Fin 2) :
    ContDiff ℝ ∞ (leftBox w i) :=
  leftPlacement_smooth.comp (normalizedMap_smooth w i)

theorem rightBox_smooth {n : ℕ} (w : Word n) (i : Fin 2) :
    ContDiff ℝ ∞ (rightBox w i) :=
  rightPlacement_smooth.comp (normalizedMap_smooth w i)

theorem leftBox_isSmoothEmbedding {n : ℕ} (w : Word n) (i : Fin 2) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, R3) ∞ (leftBox w i) :=
  isSmoothEmbedding_of_smooth_leftInverse _ leftBoxClock
    (leftBox_smooth w i) leftBoxClock_smooth (leftBoxClock_leftBox w i)

theorem rightBox_isSmoothEmbedding {n : ℕ} (w : Word n) (i : Fin 2) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, R3) ∞ (rightBox w i) :=
  isSmoothEmbedding_of_smooth_leftInverse _ rightBoxClock
    (rightBox_smooth w i) rightBoxClock_smooth (rightBoxClock_rightBox w i)

theorem leftBox_union_injective {n : ℕ} (w : Word n) :
    Injective (fun p : Fin 2 × ℝ => leftBox w p.1 p.2) := by
  intro p q h
  exact normalizedMap_union_injective w (leftPlacement_injective h)

theorem rightBox_union_injective {n : ℕ} (w : Word n) :
    Injective (fun p : Fin 2 × ℝ => rightBox w p.1 p.2) := by
  intro p q h
  exact normalizedMap_union_injective w (rightPlacement_injective h)

def leftEndpoint (p : EndpointIndex) : R3 := leftPlacement (endpoint p)

def rightEndpoint (p : EndpointIndex) : R3 := rightPlacement (endpoint p)

theorem leftEndpoint_coordinates (p : EndpointIndex) :
    leftEndpoint p = ![2 * (p.1.val : ℝ) - 4, strandSign p.2, 0] := by
  ext j
  fin_cases j <;> simp [leftEndpoint, leftPlacement, endpoint]; ring

theorem rightEndpoint_coordinates (p : EndpointIndex) :
    rightEndpoint p = ![3 - strandSign p.2, 2 * (p.1.val : ℝ) - 1, 0] := rfl

theorem leftBox_left_endpoint {n : ℕ} (w : Word n) (i : Fin 2) :
    leftBox w i 0 = leftEndpoint (0, i) :=
  congrArg leftPlacement (normalizedMap_left_endpoint w i)

theorem leftBox_right_endpoint {n : ℕ} (w : Word n) (i : Fin 2) :
    leftBox w i 1 = leftEndpoint (1, endLabel n i) :=
  congrArg leftPlacement (normalizedMap_right_endpoint w i)

theorem rightBox_left_endpoint {n : ℕ} (w : Word n) (i : Fin 2) :
    rightBox w i 0 = rightEndpoint (0, i) :=
  congrArg rightPlacement (normalizedMap_left_endpoint w i)

theorem rightBox_right_endpoint {n : ℕ} (w : Word n) (i : Fin 2) :
    rightBox w i 1 = rightEndpoint (1, endLabel n i) :=
  congrArg rightPlacement (normalizedMap_right_endpoint w i)

/-- Actual source endpoints of inner upper/lower and outer top/bottom connections.
The last two entries prescribe endpoints only; outer caps are not yet built. -/
def connectionEndpointPair (c : Fin 4) : R3 × R3 :=
  ![(leftEndpoint (1, 0), rightEndpoint (1, 0)),
    (rightEndpoint (0, 0), leftEndpoint (1, 1)),
    (rightEndpoint (1, 1), leftEndpoint (0, 0)),
    (leftEndpoint (0, 1), rightEndpoint (0, 1))] c

theorem connectionEndpointPair_coordinates (c : Fin 4) :
    connectionEndpointPair c =
      ![(![-2, 1, 0], ![2, 1, 0]), (![2, -1, 0], ![-2, -1, 0]),
        (![4, 1, 0], ![-4, 1, 0]), (![-4, -1, 0], ![4, -1, 0])] c := by
  fin_cases c <;>
    norm_num [connectionEndpointPair, leftEndpoint, rightEndpoint, leftPlacement,
      rightPlacement, endpoint, strandSign]

/-- A literal smooth terminal bend, with east initial and south final collars. -/
def terminalBend (t : ℝ) : R3 :=
  ![t + (1 - t) * Real.smoothTransition t,
    (1 - t) * Real.smoothTransition t, 0]

def bendClock (x : R3) : ℝ := x 0 - x 1

theorem bendClock_smooth : ContDiff ℝ ∞ bendClock :=
  (contDiff_apply ℝ ℝ 0).sub (contDiff_apply ℝ ℝ 1)

@[simp] theorem bendClock_terminalBend (t : ℝ) : bendClock (terminalBend t) = t := by
  simp [bendClock, terminalBend]

theorem terminalBend_smooth : ContDiff ℝ ∞ terminalBend := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact contDiff_id.add
      ((contDiff_const.sub contDiff_id).mul Real.smoothTransition.contDiff)
  · exact (contDiff_const.sub contDiff_id).mul Real.smoothTransition.contDiff
  · exact contDiff_const

theorem terminalBend_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, R3) ∞ terminalBend :=
  isSmoothEmbedding_of_smooth_leftInverse terminalBend bendClock
    terminalBend_smooth bendClock_smooth bendClock_terminalBend

theorem terminalBend_left_collar {t : ℝ} (ht : t ≤ 0) :
    terminalBend t = ![t, 0, 0] := by
  simp [terminalBend, Real.smoothTransition.zero_of_nonpos ht]

theorem terminalBend_right_collar {t : ℝ} (ht : 1 ≤ t) :
    terminalBend t = ![1, 1 - t, 0] := by
  ext j
  fin_cases j <;> simp [terminalBend, Real.smoothTransition.one_of_one_le ht]

theorem terminalBend_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    terminalBend t 0 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ terminalBend t 1 ∧ terminalBend t 2 = 0 := by
  have hh0 := Real.smoothTransition.nonneg t
  have hh1 := Real.smoothTransition.le_one t
  have h0 : 0 ≤ (1 - t) * Real.smoothTransition t :=
    mul_nonneg (by linarith [ht.2]) hh0
  have h1 : 0 ≤ (1 - t) * (1 - Real.smoothTransition t) :=
    mul_nonneg (by linarith [ht.2]) (by linarith)
  simp only [terminalBend, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact ⟨⟨by linarith [ht.1], by nlinarith⟩, h0, by trivial⟩

/-- Upper inner connector, on the actual source interval [0,2]. -/
def upperConnection (s : ℝ) : R3 :=
  ![-2 + 4 * terminalBend (s / 2) 0, 1 + 4 * terminalBend (s / 2) 1, 0]

/-- Lower inner connector, with the actual south-to-west orientation. -/
def lowerConnection (s : ℝ) : R3 :=
  ![upperConnection (2 - s) 0, -upperConnection (2 - s) 1, 0]

def upperConnectionClock (x : R3) : ℝ := (x 0 - x 1 + 3) / 2

def lowerConnectionClock (x : R3) : ℝ := (1 - x 0 - x 1) / 2

theorem upperConnectionClock_smooth : ContDiff ℝ ∞ upperConnectionClock :=
  (((contDiff_apply ℝ ℝ 0).sub (contDiff_apply ℝ ℝ 1)).add contDiff_const).div_const 2

theorem lowerConnectionClock_smooth : ContDiff ℝ ∞ lowerConnectionClock :=
  ((contDiff_const.sub (contDiff_apply ℝ ℝ 0)).sub (contDiff_apply ℝ ℝ 1)).div_const 2

@[simp] theorem upperConnectionClock_upperConnection (s : ℝ) :
    upperConnectionClock (upperConnection s) = s := by
  simp [upperConnectionClock, upperConnection, terminalBend]
  ring

@[simp] theorem lowerConnectionClock_lowerConnection (s : ℝ) :
    lowerConnectionClock (lowerConnection s) = s := by
  simp [lowerConnectionClock, lowerConnection, upperConnection, terminalBend]
  ring

theorem upperConnection_smooth : ContDiff ℝ ∞ upperConnection := by
  have hb := terminalBend_smooth.comp (contDiff_id.div_const 2)
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact contDiff_const.add (contDiff_const.mul (contDiff_pi.mp hb 0))
  · exact contDiff_const.add (contDiff_const.mul (contDiff_pi.mp hb 1))
  · exact contDiff_const

theorem lowerConnection_smooth : ContDiff ℝ ∞ lowerConnection := by
  have hh : ContDiff ℝ ∞ (fun s : ℝ => 2 - s) := contDiff_const.sub contDiff_id
  have hu := upperConnection_smooth.comp hh
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact contDiff_pi.mp hu 0
  · exact (contDiff_pi.mp hu 1).neg
  · exact contDiff_const

theorem upperConnection_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, R3) ∞ upperConnection :=
  isSmoothEmbedding_of_smooth_leftInverse upperConnection upperConnectionClock
    upperConnection_smooth upperConnectionClock_smooth upperConnectionClock_upperConnection

theorem lowerConnection_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, R3) ∞ lowerConnection :=
  isSmoothEmbedding_of_smooth_leftInverse lowerConnection lowerConnectionClock
    lowerConnection_smooth lowerConnectionClock_smooth lowerConnectionClock_lowerConnection

theorem upperConnection_left_collar {s : ℝ} (hs : s ≤ 0) :
    upperConnection s = ![-2 + 2 * s, 1, 0] := by
  rw [upperConnection, terminalBend_left_collar (by linarith : s / 2 ≤ 0)]
  ext j
  fin_cases j <;> simp; ring

theorem upperConnection_right_collar {s : ℝ} (hs : 2 ≤ s) :
    upperConnection s = ![2, 5 - 2 * s, 0] := by
  rw [upperConnection, terminalBend_right_collar (by linarith : 1 ≤ s / 2)]
  ext j
  fin_cases j <;> simp <;> ring

theorem lowerConnection_left_collar {s : ℝ} (hs : s ≤ 0) :
    lowerConnection s = ![2, -1 - 2 * s, 0] := by
  rw [lowerConnection, upperConnection_right_collar (by linarith : 2 ≤ 2 - s)]
  ext j
  fin_cases j <;> simp; ring

theorem lowerConnection_right_collar {s : ℝ} (hs : 2 ≤ s) :
    lowerConnection s = ![2 - 2 * s, -1, 0] := by
  rw [lowerConnection, upperConnection_left_collar (by linarith : 2 - s ≤ 0)]
  ext j
  fin_cases j <;> simp; ring

@[simp] theorem upperConnection_zero : upperConnection 0 = ![-2, 1, 0] := by
  simpa using upperConnection_left_collar (by norm_num : (0 : ℝ) ≤ 0)

@[simp] theorem upperConnection_two : upperConnection 2 = ![2, 1, 0] := by
  have h := upperConnection_right_collar (by norm_num : (2 : ℝ) ≤ 2)
  norm_num at h
  exact h

@[simp] theorem lowerConnection_zero : lowerConnection 0 = ![2, -1, 0] := by
  simp [lowerConnection]

@[simp] theorem lowerConnection_two : lowerConnection 2 = ![-2, -1, 0] := by
  simp [lowerConnection]

theorem upperConnection_endpoints :
    (upperConnection 0, upperConnection 2) = connectionEndpointPair 0 := by
  rw [connectionEndpointPair_coordinates]
  simp

theorem lowerConnection_endpoints :
    (lowerConnection 0, lowerConnection 2) = connectionEndpointPair 1 := by
  rw [connectionEndpointPair_coordinates]
  simp

theorem upperConnection_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) :
    upperConnection s 0 ∈ Icc (-2 : ℝ) 2 ∧ 1 ≤ upperConnection s 1 ∧
      upperConnection s 2 = 0 := by
  have hb := terminalBend_bounds (t := s / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  simp only [upperConnection, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact ⟨⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩,
    by linarith [hb.2.1], by trivial⟩

theorem lowerConnection_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) :
    lowerConnection s 0 ∈ Icc (-2 : ℝ) 2 ∧ lowerConnection s 1 ≤ -1 ∧
      lowerConnection s 2 = 0 := by
  have hu := upperConnection_bounds (s := 2 - s)
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  simp only [lowerConnection, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact ⟨hu.1, by linarith [hu.2.1], by trivial⟩


/-- Actual first-box coordinate bounds on the normalized compact source. -/
theorem leftBox_bounds {n : ℕ} (w : Word n) (i : Fin 2)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    leftBox w i s 0 ∈ Icc (-4 : ℝ) (-2) ∧
      leftBox w i s 1 ∈ Icc (-1 : ℝ) 1 := by
  have hc0 := Real.neg_one_le_cos (normalizedPhase w s)
  have hc1 := Real.cos_le_one (normalizedPhase w s)
  constructor
  · simp only [leftBox, leftPlacement, normalizedMap, Matrix.cons_val_zero]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · fin_cases i <;> simp [leftBox, leftPlacement, normalizedMap, strandSign] <;>
      constructor <;> linarith

/-- Actual rotated second-box coordinate bounds; no sign convention is inferred. -/
theorem rightBox_bounds {n : ℕ} (w : Word n) (i : Fin 2)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    rightBox w i s 0 ∈ Icc (2 : ℝ) 4 ∧
      rightBox w i s 1 ∈ Icc (-1 : ℝ) 1 := by
  have hc0 := Real.neg_one_le_cos (normalizedPhase w s)
  have hc1 := Real.cos_le_one (normalizedPhase w s)
  constructor
  · fin_cases i <;> simp [rightBox, rightPlacement, normalizedMap, strandSign] <;>
      constructor <;> linarith
  · simp only [rightBox, rightPlacement, normalizedMap, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- All actual compact first-box points are separated from all second-box points. -/
theorem leftBox_ne_rightBox {n k : ℕ} (u : Word n) (v : Word k)
    (i j : Fin 2) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    leftBox u i s ≠ rightBox v j t := by
  intro h
  have hx := congrFun h 0
  have hl := (leftBox_bounds u i hs).1.2
  have hr := (rightBox_bounds v j ht).1.1
  linarith

theorem upperConnection_ne_lowerConnection {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 2) (ht : t ∈ Icc (0 : ℝ) 2) :
    upperConnection s ≠ lowerConnection t := by
  intro h
  have hy := congrFun h 1
  have hu := (upperConnection_bounds hs).2.1
  have hl := (lowerConnection_bounds ht).2.1
  linarith

/-- The inner connection can meet the actual first box only at their joint endpoint. -/
theorem upperConnection_eq_leftBox_sources {n : ℕ} (w : Word n) (i : Fin 2)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : upperConnection s = leftBox w i t) : s = 0 ∧ t = 1 := by
  have hu := upperConnection_bounds hs
  have hb := leftBox_bounds w i ht
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hx0 : upperConnection s 0 = -2 := by linarith [hu.1.1, hb.1.2]
  have hy1 : upperConnection s 1 = 1 := by linarith [hu.2.1, hb.2.2]
  have hc := upperConnectionClock_upperConnection s
  have hc' := leftBoxClock_leftBox w i t
  dsimp [upperConnectionClock] at hc
  dsimp [leftBoxClock] at hc'
  constructor <;> linarith

theorem upperConnection_eq_rightBox_sources {n : ℕ} (w : Word n) (i : Fin 2)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : upperConnection s = rightBox w i t) : s = 2 ∧ t = 1 := by
  have hu := upperConnection_bounds hs
  have hb := rightBox_bounds w i ht
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hx2 : upperConnection s 0 = 2 := by linarith [hu.1.2, hb.1.1]
  have hy1 : upperConnection s 1 = 1 := by linarith [hu.2.1, hb.2.2]
  have hc := upperConnectionClock_upperConnection s
  have hc' := rightBoxClock_rightBox w i t
  dsimp [upperConnectionClock] at hc
  dsimp [rightBoxClock] at hc'
  constructor <;> linarith

theorem lowerConnection_eq_leftBox_sources {n : ℕ} (w : Word n) (i : Fin 2)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : lowerConnection s = leftBox w i t) : s = 2 ∧ t = 1 := by
  have hl := lowerConnection_bounds hs
  have hb := leftBox_bounds w i ht
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hx0 : lowerConnection s 0 = -2 := by linarith [hl.1.1, hb.1.2]
  have hy1 : lowerConnection s 1 = -1 := by linarith [hl.2.1, hb.2.1]
  have hc := lowerConnectionClock_lowerConnection s
  have hc' := leftBoxClock_leftBox w i t
  dsimp [lowerConnectionClock] at hc
  dsimp [leftBoxClock] at hc'
  constructor <;> linarith

theorem lowerConnection_eq_rightBox_sources {n : ℕ} (w : Word n) (i : Fin 2)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : lowerConnection s = rightBox w i t) : s = 0 ∧ t = 0 := by
  have hl := lowerConnection_bounds hs
  have hb := rightBox_bounds w i ht
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hx2 : lowerConnection s 0 = 2 := by linarith [hl.1.2, hb.1.1]
  have hy1 : lowerConnection s 1 = -1 := by linarith [hl.2.1, hb.2.1]
  have hc := lowerConnectionClock_lowerConnection s
  have hc' := rightBoxClock_rightBox w i t
  dsimp [lowerConnectionClock] at hc
  dsimp [rightBoxClock] at hc'
  constructor <;> linarith

/-- Literal source/collar matching of the first joint, including the correct parity label. -/
theorem upperConnection_leftBox_collar_match {n : ℕ} (w : Word n)
    {s : ℝ} (hs : s ≤ 0) (hc : (n : ℝ) ≤ sourceClock n (1 + s)) :
    upperConnection s = leftBox w (endLabel n 0) (1 + s) := by
  rw [upperConnection_left_collar hs, leftBox,
    normalizedMap_right_collar w (endLabel n 0) hc, endLabel_involutive n 0]
  ext j
  fin_cases j <;> simp [leftPlacement, strandSign]; ring

theorem upperConnection_rightBox_collar_match {n : ℕ} (w : Word n)
    {r : ℝ} (hr : 0 ≤ r) (hc : (n : ℝ) ≤ sourceClock n (1 - r)) :
    upperConnection (2 + r) = rightBox w (endLabel n 0) (1 - r) := by
  rw [upperConnection_right_collar (by linarith : 2 ≤ 2 + r), rightBox,
    normalizedMap_right_collar w (endLabel n 0) hc, endLabel_involutive n 0]
  ext j
  fin_cases j <;> simp [rightPlacement, strandSign] <;> ring

theorem lowerConnection_rightBox_collar_match {n : ℕ} (w : Word n)
    {s : ℝ} (hs : s ≤ 0) (hc : sourceClock n (-s) ≤ 0) :
    lowerConnection s = rightBox w 0 (-s) := by
  rw [lowerConnection_left_collar hs, rightBox, normalizedMap_left_collar w 0 hc]
  ext j
  fin_cases j <;> simp [rightPlacement, strandSign] <;> ring

theorem lowerConnection_leftBox_collar_match {n : ℕ} (w : Word n)
    {r : ℝ} (hr : 0 ≤ r) (hc : (n : ℝ) ≤ sourceClock n (1 - r)) :
    lowerConnection (2 + r) = leftBox w (endLabel n 1) (1 - r) := by
  rw [lowerConnection_right_collar (by linarith : 2 ≤ 2 + r), leftBox,
    normalizedMap_right_collar w (endLabel n 1) hc, endLabel_involutive n 1]
  ext j
  fin_cases j <;> simp [leftPlacement, strandSign]; ring

end KnotHolonomy.Family.TwoBoxTangleClosure
