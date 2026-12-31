import KnotHolonomy.Family.TwoBoxTangleClosure
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Actual outer numerator cap curves

The actual top cap is a global smooth telescoping sum of three explicit
collared corners. Its embedding statement concerns the compact source
interval [0,10], not its infinite affine extensions. The bottom cap is a
separate reflected and source-reversed curve. Neither operation asserts a
mirror isotopy or any named Conway-family identification.
-/

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace KnotHolonomy.Family.TwoBoxNumeratorCaps

open IntegerTwistTangle NormalizedIntegerTangle SmoothTwistBox TwoBoxTangleClosure
open KnotHolonomy.Unknotting

abbrev R3 := SphereChart.R3
abbrev CapSource := {s : ℝ // s ∈ Icc (0 : ℝ) 10}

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


/-- Actual right wing, north to west, source [0,3]. -/
def rightCorner (s : ℝ) : R3 :=
  ![4 + 6 * terminalBend (s / 3) 1, 1 + 6 * terminalBend (s / 3) 0, 0]

/-- Actual outer top span, west to south, source [0,4]. -/
def acrossCorner (s : ℝ) : R3 :=
  ![4 - 8 * terminalBend (s / 4) 0, 7 + 8 * terminalBend (s / 4) 1, 0]

/-- Actual left wing, south to east, source [0,3]. -/
def leftCorner (s : ℝ) : R3 :=
  ![-4 - 6 * terminalBend (s / 3) 1, 7 - 6 * terminalBend (s / 3) 0, 0]

def rightCornerClock (x : R3) : ℝ := (x 1 - x 0 + 3) / 2
def acrossCornerClock (x : R3) : ℝ := (11 - x 0 - x 1) / 2
def leftCornerClock (x : R3) : ℝ := (11 + x 0 - x 1) / 2

theorem rightCornerClock_smooth : ContDiff ℝ ∞ rightCornerClock :=
  (((contDiff_apply ℝ ℝ 1).sub (contDiff_apply ℝ ℝ 0)).add contDiff_const).div_const 2

theorem acrossCornerClock_smooth : ContDiff ℝ ∞ acrossCornerClock :=
  ((contDiff_const.sub (contDiff_apply ℝ ℝ 0)).sub (contDiff_apply ℝ ℝ 1)).div_const 2

theorem leftCornerClock_smooth : ContDiff ℝ ∞ leftCornerClock :=
  ((contDiff_const.add (contDiff_apply ℝ ℝ 0)).sub (contDiff_apply ℝ ℝ 1)).div_const 2

@[simp] theorem rightCornerClock_rightCorner (s : ℝ) :
    rightCornerClock (rightCorner s) = s := by
  simp [rightCornerClock, rightCorner, terminalBend]
  ring

@[simp] theorem acrossCornerClock_acrossCorner (s : ℝ) :
    acrossCornerClock (acrossCorner s) = s := by
  simp [acrossCornerClock, acrossCorner, terminalBend]
  ring

@[simp] theorem leftCornerClock_leftCorner (s : ℝ) :
    leftCornerClock (leftCorner s) = s := by
  simp [leftCornerClock, leftCorner, terminalBend]
  ring

theorem rightCorner_smooth : ContDiff ℝ ∞ rightCorner := by
  have hb := terminalBend_smooth.comp (contDiff_id.div_const 3)
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact contDiff_const.add (contDiff_const.mul (contDiff_pi.mp hb 1))
  · exact contDiff_const.add (contDiff_const.mul (contDiff_pi.mp hb 0))
  · exact contDiff_const

theorem acrossCorner_smooth : ContDiff ℝ ∞ acrossCorner := by
  have hb := terminalBend_smooth.comp (contDiff_id.div_const 4)
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact contDiff_const.sub (contDiff_const.mul (contDiff_pi.mp hb 0))
  · exact contDiff_const.add (contDiff_const.mul (contDiff_pi.mp hb 1))
  · exact contDiff_const

theorem leftCorner_smooth : ContDiff ℝ ∞ leftCorner := by
  have hb := terminalBend_smooth.comp (contDiff_id.div_const 3)
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact contDiff_const.sub (contDiff_const.mul (contDiff_pi.mp hb 1))
  · exact contDiff_const.sub (contDiff_const.mul (contDiff_pi.mp hb 0))
  · exact contDiff_const

theorem rightCorner_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, R3) ∞ rightCorner :=
  isSmoothEmbedding_of_smooth_leftInverse _ _ rightCorner_smooth
    rightCornerClock_smooth rightCornerClock_rightCorner

theorem acrossCorner_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, R3) ∞ acrossCorner :=
  isSmoothEmbedding_of_smooth_leftInverse _ _ acrossCorner_smooth
    acrossCornerClock_smooth acrossCornerClock_acrossCorner

theorem leftCorner_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, R3) ∞ leftCorner :=
  isSmoothEmbedding_of_smooth_leftInverse _ _ leftCorner_smooth
    leftCornerClock_smooth leftCornerClock_leftCorner

theorem rightCorner_left_collar {s : ℝ} (hs : s ≤ 0) :
    rightCorner s = ![4, 1 + 2 * s, 0] := by
  rw [rightCorner, terminalBend_left_collar (by linarith : s / 3 ≤ 0)]
  ext j
  fin_cases j <;> simp; ring

theorem rightCorner_right_collar {s : ℝ} (hs : 3 ≤ s) :
    rightCorner s = ![10 - 2 * s, 7, 0] := by
  rw [rightCorner, terminalBend_right_collar (by linarith : 1 ≤ s / 3)]
  ext j
  fin_cases j <;> simp <;> ring

theorem acrossCorner_left_collar {s : ℝ} (hs : s ≤ 0) :
    acrossCorner s = ![4 - 2 * s, 7, 0] := by
  rw [acrossCorner, terminalBend_left_collar (by linarith : s / 4 ≤ 0)]
  ext j
  fin_cases j <;> simp; ring

theorem acrossCorner_right_collar {s : ℝ} (hs : 4 ≤ s) :
    acrossCorner s = ![-4, 15 - 2 * s, 0] := by
  rw [acrossCorner, terminalBend_right_collar (by linarith : 1 ≤ s / 4)]
  ext j
  fin_cases j <;> simp <;> ring

theorem leftCorner_left_collar {s : ℝ} (hs : s ≤ 0) :
    leftCorner s = ![-4, 7 - 2 * s, 0] := by
  rw [leftCorner, terminalBend_left_collar (by linarith : s / 3 ≤ 0)]
  ext j
  fin_cases j <;> simp; ring

theorem leftCorner_right_collar {s : ℝ} (hs : 3 ≤ s) :
    leftCorner s = ![-10 + 2 * s, 1, 0] := by
  rw [leftCorner, terminalBend_right_collar (by linarith : 1 ≤ s / 3)]
  ext j
  fin_cases j <;> simp <;> ring

def firstSeamLine (s : ℝ) : R3 := ![10 - 2 * s, 7, 0]
def secondSeamLine (s : ℝ) : R3 := ![-4, 21 - 2 * s, 0]

/-- Actual globally C∞ telescope, with no assumed gluing certificate. -/
def topCap (s : ℝ) : R3 :=
  rightCorner s + acrossCorner (s - 3) + leftCorner (s - 7) -
    firstSeamLine s - secondSeamLine s

def flipY (x : R3) : R3 := ![x 0, -x 1, x 2]

def bottomCap (s : ℝ) : R3 := flipY (topCap (10 - s))

@[simp] theorem flipY_flipY (x : R3) : flipY (flipY x) = x := by
  ext j
  fin_cases j <;> simp [flipY]

theorem flipY_injective : Injective flipY :=
  (show LeftInverse flipY flipY from flipY_flipY).injective

theorem topCap_eq_rightCorner {s : ℝ} (hs : s ≤ 3) :
    topCap s = rightCorner s := by
  rw [topCap, acrossCorner_left_collar (by linarith : s - 3 ≤ 0),
    leftCorner_left_collar (by linarith : s - 7 ≤ 0)]
  ext j
  fin_cases j <;> simp [firstSeamLine, secondSeamLine, rightCorner, terminalBend] <;> ring

theorem topCap_eq_acrossCorner {s : ℝ} (hs : 3 ≤ s) (ht : s ≤ 7) :
    topCap s = acrossCorner (s - 3) := by
  rw [topCap, rightCorner_right_collar hs,
    leftCorner_left_collar (by linarith : s - 7 ≤ 0)]
  ext j
  fin_cases j <;> simp [firstSeamLine, secondSeamLine, acrossCorner, terminalBend] <;> ring

theorem topCap_eq_leftCorner {s : ℝ} (hs : 7 ≤ s) :
    topCap s = leftCorner (s - 7) := by
  rw [topCap, rightCorner_right_collar (by linarith : 3 ≤ s),
    acrossCorner_right_collar (by linarith : 4 ≤ s - 3)]
  ext j
  fin_cases j <;> simp [firstSeamLine, secondSeamLine, leftCorner, terminalBend] <;> ring

theorem topCap_smooth : ContDiff ℝ ∞ topCap := by
  have h2 : ContDiff ℝ ∞ (fun s : ℝ => acrossCorner (s - 3)) :=
    acrossCorner_smooth.comp (contDiff_id.sub contDiff_const)
  have h3 : ContDiff ℝ ∞ (fun s : ℝ => leftCorner (s - 7)) :=
    leftCorner_smooth.comp (contDiff_id.sub contDiff_const)
  have hL1 : ContDiff ℝ ∞ firstSeamLine := by
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · exact contDiff_const.sub (contDiff_const.mul contDiff_id)
    · exact contDiff_const
    · exact contDiff_const
  have hL2 : ContDiff ℝ ∞ secondSeamLine := by
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · exact contDiff_const
    · exact contDiff_const.sub (contDiff_const.mul contDiff_id)
    · exact contDiff_const
  exact ((rightCorner_smooth.add h2).add h3).sub hL1 |>.sub hL2

theorem flipY_smooth : ContDiff ℝ ∞ flipY := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact contDiff_apply ℝ ℝ 0
  · exact (contDiff_apply ℝ ℝ 1).neg
  · exact contDiff_apply ℝ ℝ 2

theorem bottomCap_smooth : ContDiff ℝ ∞ bottomCap := by
  have hc : ContDiff ℝ ∞ (fun s : ℝ => 10 - s) := contDiff_const.sub contDiff_id
  exact flipY_smooth.comp (topCap_smooth.comp hc)

theorem topCap_left_collar {s : ℝ} (hs : s ≤ 0) :
    topCap s = ![4, 1 + 2 * s, 0] := by
  rw [topCap_eq_rightCorner (by linarith : s ≤ 3), rightCorner_left_collar hs]

theorem topCap_right_collar {s : ℝ} (hs : 10 ≤ s) :
    topCap s = ![-24 + 2 * s, 1, 0] := by
  rw [topCap_eq_leftCorner (by linarith : 7 ≤ s),
    leftCorner_right_collar (by linarith : 3 ≤ s - 7)]
  ext j
  fin_cases j <;> simp; ring

theorem bottomCap_left_collar {s : ℝ} (hs : s ≤ 0) :
    bottomCap s = ![-4 - 2 * s, -1, 0] := by
  rw [bottomCap, topCap_right_collar (by linarith : 10 ≤ 10 - s)]
  ext j
  fin_cases j <;> simp [flipY]; ring

theorem bottomCap_right_collar {s : ℝ} (hs : 10 ≤ s) :
    bottomCap s = ![4, -21 + 2 * s, 0] := by
  rw [bottomCap, topCap_left_collar (by linarith : 10 - s ≤ 0)]
  ext j
  fin_cases j <;> simp [flipY]; ring

@[simp] theorem topCap_zero : topCap 0 = ![4, 1, 0] := by
  simpa using topCap_left_collar (by norm_num : (0 : ℝ) ≤ 0)

@[simp] theorem topCap_ten : topCap 10 = ![-4, 1, 0] := by
  have h := topCap_right_collar (by norm_num : (10 : ℝ) ≤ 10)
  norm_num at h
  exact h

@[simp] theorem bottomCap_zero : bottomCap 0 = ![-4, -1, 0] := by
  simp [bottomCap, flipY]

@[simp] theorem bottomCap_ten : bottomCap 10 = ![4, -1, 0] := by
  simp [bottomCap, flipY]

theorem topCap_endpoints : (topCap 0, topCap 10) = connectionEndpointPair 2 := by
  rw [connectionEndpointPair_coordinates]
  simp

theorem bottomCap_endpoints : (bottomCap 0, bottomCap 10) = connectionEndpointPair 3 := by
  rw [connectionEndpointPair_coordinates]
  simp



theorem rightCorner_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 3) :
    4 ≤ rightCorner s 0 ∧ rightCorner s 1 ∈ Icc (1 : ℝ) 7 := by
  have hb := terminalBend_bounds (t := s / 3) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  simp only [rightCorner, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by linarith [hb.2.1], ⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩⟩

theorem acrossCorner_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 4) :
    acrossCorner s 0 ∈ Icc (-4 : ℝ) 4 ∧ 7 ≤ acrossCorner s 1 := by
  have hb := terminalBend_bounds (t := s / 4) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  simp only [acrossCorner, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨⟨by linarith [hb.1.2], by linarith [hb.1.1]⟩, by linarith [hb.2.1]⟩

theorem leftCorner_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 3) :
    leftCorner s 0 ≤ -4 ∧ leftCorner s 1 ∈ Icc (1 : ℝ) 7 := by
  have hb := terminalBend_bounds (t := s / 3) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  simp only [leftCorner, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by linarith [hb.2.1], ⟨by linarith [hb.1.2], by linarith [hb.1.1]⟩⟩

theorem rightCorner_eq_acrossCorner_sources {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 3) (ht : t ∈ Icc (0 : ℝ) 4)
    (h : rightCorner s = acrossCorner t) : s = 3 ∧ t = 0 := by
  have hb := rightCorner_bounds hs
  have hc := acrossCorner_bounds ht
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hx4 : rightCorner s 0 = 4 := by linarith [hb.1, hc.1.2]
  have hy7 : rightCorner s 1 = 7 := by linarith [hb.2.2, hc.2]
  have hs' := rightCornerClock_rightCorner s
  have ht' := acrossCornerClock_acrossCorner t
  dsimp [rightCornerClock] at hs'
  dsimp [acrossCornerClock] at ht'
  constructor <;> linarith

theorem acrossCorner_eq_leftCorner_sources {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 4) (ht : t ∈ Icc (0 : ℝ) 3)
    (h : acrossCorner s = leftCorner t) : s = 4 ∧ t = 0 := by
  have hb := acrossCorner_bounds hs
  have hc := leftCorner_bounds ht
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hx4 : acrossCorner s 0 = -4 := by linarith [hb.1.1, hc.1]
  have hy7 : acrossCorner s 1 = 7 := by linarith [hb.2, hc.2.2]
  have hs' := acrossCornerClock_acrossCorner s
  have ht' := leftCornerClock_leftCorner t
  dsimp [acrossCornerClock] at hs'
  dsimp [leftCornerClock] at ht'
  constructor <;> linarith

theorem rightCorner_ne_leftCorner {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 3) (ht : t ∈ Icc (0 : ℝ) 3) :
    rightCorner s ≠ leftCorner t := by
  intro h
  have hx := congrFun h 0
  have hb := (rightCorner_bounds hs).1
  have hc := (leftCorner_bounds ht).1
  linarith

/-- Actual finite piece decomposition of the smooth telescope. -/
theorem topCap_cases {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 10) :
    (s ∈ Icc (0 : ℝ) 3 ∧ topCap s = rightCorner s) ∨
    (s ∈ Icc (3 : ℝ) 7 ∧ topCap s = acrossCorner (s - 3)) ∨
    (s ∈ Icc (7 : ℝ) 10 ∧ topCap s = leftCorner (s - 7)) := by
  by_cases h3 : s ≤ 3
  · exact Or.inl ⟨⟨hs.1, h3⟩, topCap_eq_rightCorner h3⟩
  · by_cases h7 : s ≤ 7
    · have h3' : 3 ≤ s := le_of_lt (lt_of_not_ge h3)
      exact Or.inr (Or.inl ⟨⟨h3', h7⟩, topCap_eq_acrossCorner h3' h7⟩)
    · have h7' : 7 ≤ s := le_of_lt (lt_of_not_ge h7)
      exact Or.inr (Or.inr ⟨⟨h7', hs.2⟩, topCap_eq_leftCorner h7'⟩)

theorem topCap_injOn : InjOn topCap (Icc (0 : ℝ) 10) := by
  intro s hs t ht h
  rcases topCap_cases hs with ⟨hs, he⟩ | ⟨hs, he⟩ | ⟨hs, he⟩ <;>
    rcases topCap_cases ht with ⟨ht, hf⟩ | ⟨ht, hf⟩ | ⟨ht, hf⟩
  all_goals rw [he, hf] at h
  · have hh := congrArg rightCornerClock h
    simpa using hh
  · have hh := rightCorner_eq_acrossCorner_sources hs
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ h
    linarith [hh.1, hh.2]
  · exact False.elim (rightCorner_ne_leftCorner hs
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ h)
  · have hh := rightCorner_eq_acrossCorner_sources ht
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ h.symm
    linarith [hh.1, hh.2]
  · have hh := congrArg acrossCornerClock h
    simp only [acrossCornerClock_acrossCorner] at hh
    linarith
  · have hh := acrossCorner_eq_leftCorner_sources
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ h
    linarith [hh.1, hh.2]
  · exact False.elim (rightCorner_ne_leftCorner ht
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ h.symm)
  · have hh := acrossCorner_eq_leftCorner_sources
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ h.symm
    linarith [hh.1, hh.2]
  · have hh := congrArg leftCornerClock h
    simp only [leftCornerClock_leftCorner] at hh
    linarith

theorem bottomCap_injOn : InjOn bottomCap (Icc (0 : ℝ) 10) := by
  intro s hs t ht h
  have he : topCap (10 - s) = topCap (10 - t) := by
    have hh := congrArg flipY h
    simpa [bottomCap] using hh
  have hh := topCap_injOn
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
    ⟨by linarith [ht.2], by linarith [ht.1]⟩ he
  linarith

/-- Actual compact-source embedding. The global affine extensions are excluded. -/
theorem topCap_restricted_isEmbedding :
    IsEmbedding (fun s : CapSource => topCap s.1) := by
  refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
  · exact topCap_smooth.continuous.comp continuous_subtype_val
  · intro s t h
    exact Subtype.ext (topCap_injOn s.2 t.2 h)

theorem bottomCap_restricted_isEmbedding :
    IsEmbedding (fun s : CapSource => bottomCap s.1) := by
  refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
  · exact bottomCap_smooth.continuous.comp continuous_subtype_val
  · intro s t h
    exact Subtype.ext (bottomCap_injOn s.2 t.2 h)

@[simp] theorem topCap_height_zero (s : ℝ) : topCap s 2 = 0 := by
  simp [topCap, rightCorner, acrossCorner, leftCorner, firstSeamLine, secondSeamLine]

@[simp] theorem bottomCap_height_zero (s : ℝ) : bottomCap s 2 = 0 := by
  simp [bottomCap, flipY]

theorem topCap_projection_injOn :
    InjOn (fun s => (topCap s 0, topCap s 1)) (Icc (0 : ℝ) 10) := by
  intro s hs t ht h
  apply topCap_injOn hs ht
  ext j
  fin_cases j
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h
  · simp

theorem bottomCap_projection_injOn :
    InjOn (fun s => (bottomCap s 0, bottomCap s 1)) (Icc (0 : ℝ) 10) := by
  intro s hs t ht h
  apply bottomCap_injOn hs ht
  ext j
  fin_cases j
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h
  · simp

/-- Exactly two cap endpoints can touch the central rectangle containing the boxes. -/
theorem topCap_rectangle_contact {s : ℝ} {x : R3}
    (hs : s ∈ Icc (0 : ℝ) 10) (hx : x 0 ∈ Icc (-4 : ℝ) 4)
    (hy : x 1 ∈ Icc (-1 : ℝ) 1) (h : topCap s = x) :
    (s = 0 ∧ x 0 = 4 ∧ x 1 = 1) ∨
      (s = 10 ∧ x 0 = -4 ∧ x 1 = 1) := by
  rcases topCap_cases hs with ⟨hs, he⟩ | ⟨hs, he⟩ | ⟨hs, he⟩
  · rw [he] at h
    have hb := rightCorner_bounds hs
    have hx' := congrFun h 0
    have hy' := congrFun h 1
    have hx4 : x 0 = 4 := by linarith [hb.1, hx.2]
    have hy1 : x 1 = 1 := by linarith [hb.2.1, hy.2]
    have hc := rightCornerClock_rightCorner s
    dsimp [rightCornerClock] at hc
    exact Or.inl ⟨by linarith, hx4, hy1⟩
  · rw [he] at h
    have hb := acrossCorner_bounds (s := s - 3)
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hy' := congrFun h 1
    exact False.elim (by linarith [hb.2, hy.2])
  · rw [he] at h
    have hb := leftCorner_bounds (s := s - 7)
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hx' := congrFun h 0
    have hy' := congrFun h 1
    have hx4 : x 0 = -4 := by linarith [hb.1, hx.1]
    have hy1 : x 1 = 1 := by linarith [hb.2.1, hy.2]
    have hc := leftCornerClock_leftCorner (s - 7)
    dsimp [leftCornerClock] at hc
    exact Or.inr ⟨by linarith, hx4, hy1⟩

theorem bottomCap_rectangle_contact {s : ℝ} {x : R3}
    (hs : s ∈ Icc (0 : ℝ) 10) (hx : x 0 ∈ Icc (-4 : ℝ) 4)
    (hy : x 1 ∈ Icc (-1 : ℝ) 1) (h : bottomCap s = x) :
    (s = 0 ∧ x 0 = -4 ∧ x 1 = -1) ∨
      (s = 10 ∧ x 0 = 4 ∧ x 1 = -1) := by
  have he : topCap (10 - s) = flipY x := by
    have hh := congrArg flipY h
    simpa [bottomCap] using hh
  have hx' : flipY x 0 ∈ Icc (-4 : ℝ) 4 := hx
  have hy' : flipY x 1 ∈ Icc (-1 : ℝ) 1 := by
    change -x 1 ∈ Icc (-1 : ℝ) 1
    exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  rcases topCap_rectangle_contact
      ⟨by linarith [hs.2], by linarith [hs.1]⟩ hx' hy' he with hh | hh
  · have hy1 : -x 1 = 1 := by simpa [flipY] using hh.2.2
    exact Or.inr ⟨by linarith [hh.1], hh.2.1, by linarith⟩
  · have hy1 : -x 1 = 1 := by simpa [flipY] using hh.2.2
    exact Or.inl ⟨by linarith [hh.1], hh.2.1, by linarith⟩

theorem topCap_y_ge_one {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 10) : 1 ≤ topCap s 1 := by
  rcases topCap_cases hs with ⟨hs, he⟩ | ⟨hs, he⟩ | ⟨hs, he⟩
  · rw [he]
    exact (rightCorner_bounds hs).2.1
  · rw [he]
    have hb := acrossCorner_bounds (s := s - 3)
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    linarith [hb.2]
  · rw [he]
    exact (leftCorner_bounds ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.1

theorem bottomCap_y_le_neg_one {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 10) :
    bottomCap s 1 ≤ -1 := by
  have hh := topCap_y_ge_one (s := 10 - s)
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  change -topCap (10 - s) 1 ≤ -1
  linarith

theorem topCap_ne_bottomCap {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 10)
    (ht : t ∈ Icc (0 : ℝ) 10) : topCap s ≠ bottomCap t := by
  intro h
  have hy := congrFun h 1
  have hh := topCap_y_ge_one hs
  have hh' := bottomCap_y_le_neg_one ht
  linarith

theorem upperConnection_y_le_five {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 2) :
    upperConnection s 1 ≤ 5 := by
  have hh := Real.smoothTransition.le_one (s / 2)
  have hp := mul_nonneg (show 0 ≤ s / 2 by linarith [hs.1])
    (Real.smoothTransition.nonneg (s / 2))
  simp [upperConnection, terminalBend]
  nlinarith

theorem topCap_ne_upperConnection {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 10)
    (ht : t ∈ Icc (0 : ℝ) 2) : topCap s ≠ upperConnection t := by
  intro h
  have hu := upperConnection_bounds ht
  have hyu := upperConnection_y_le_five ht
  rcases topCap_cases hs with ⟨hs, he⟩ | ⟨hs, he⟩ | ⟨hs, he⟩
  · rw [he] at h
    have hc := rightCorner_bounds hs
    have hx := congrFun h 0
    linarith [hu.1.2, hc.1]
  · rw [he] at h
    have hc := acrossCorner_bounds (s := s - 3)
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hy := congrFun h 1
    linarith [hc.2]
  · rw [he] at h
    have hc := leftCorner_bounds (s := s - 7)
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hx := congrFun h 0
    linarith [hu.1.1, hc.1]

theorem topCap_ne_lowerConnection {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 10)
    (ht : t ∈ Icc (0 : ℝ) 2) : topCap s ≠ lowerConnection t := by
  intro h
  have hy := congrFun h 1
  have hc := topCap_y_ge_one hs
  have hl := (lowerConnection_bounds ht).2.1
  linarith

theorem bottomCap_ne_upperConnection {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 10)
    (ht : t ∈ Icc (0 : ℝ) 2) : bottomCap s ≠ upperConnection t := by
  intro h
  have hy := congrFun h 1
  have hc := bottomCap_y_le_neg_one hs
  have hu := (upperConnection_bounds ht).2.1
  linarith

theorem bottomCap_ne_lowerConnection {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 10)
    (ht : t ∈ Icc (0 : ℝ) 2) : bottomCap s ≠ lowerConnection t := by
  intro h
  have he : topCap (10 - s) = upperConnection (2 - t) := by
    have hf : flipY (lowerConnection t) = upperConnection (2 - t) := by
      ext j
      fin_cases j <;> simp [flipY, lowerConnection, upperConnection]
    simpa only [bottomCap, flipY_flipY, hf] using congrArg flipY h
  exact topCap_ne_upperConnection
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
    ⟨by linarith [ht.2], by linarith [ht.1]⟩ he

theorem topCap_eq_leftBox_sources {n : ℕ} (w : Word n) (i : Fin 2)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 10) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : topCap s = leftBox w i t) : s = 10 ∧ t = 0 := by
  have hb := leftBox_bounds w i ht
  rcases topCap_rectangle_contact hs ⟨hb.1.1, by linarith [hb.1.2]⟩ hb.2 h with hh | hh
  · exact False.elim (by linarith [hh.2.1, hb.1.2])
  · have hc := leftBoxClock_leftBox w i t
    dsimp [leftBoxClock] at hc
    exact ⟨hh.1, by linarith [hh.2.1]⟩

theorem topCap_eq_rightBox_sources {n : ℕ} (w : Word n) (i : Fin 2)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 10) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : topCap s = rightBox w i t) : s = 0 ∧ t = 1 := by
  have hb := rightBox_bounds w i ht
  rcases topCap_rectangle_contact hs ⟨by linarith [hb.1.1], hb.1.2⟩ hb.2 h with hh | hh
  · have hc := rightBoxClock_rightBox w i t
    dsimp [rightBoxClock] at hc
    exact ⟨hh.1, by linarith [hh.2.2]⟩
  · exact False.elim (by linarith [hh.2.1, hb.1.1])

theorem bottomCap_eq_leftBox_sources {n : ℕ} (w : Word n) (i : Fin 2)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 10) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : bottomCap s = leftBox w i t) : s = 0 ∧ t = 0 := by
  have hb := leftBox_bounds w i ht
  rcases bottomCap_rectangle_contact hs ⟨hb.1.1, by linarith [hb.1.2]⟩ hb.2 h with hh | hh
  · have hc := leftBoxClock_leftBox w i t
    dsimp [leftBoxClock] at hc
    exact ⟨hh.1, by linarith [hh.2.1]⟩
  · exact False.elim (by linarith [hh.2.1, hb.1.2])

theorem bottomCap_eq_rightBox_sources {n : ℕ} (w : Word n) (i : Fin 2)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 10) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : bottomCap s = rightBox w i t) : s = 10 ∧ t = 0 := by
  have hb := rightBox_bounds w i ht
  rcases bottomCap_rectangle_contact hs ⟨by linarith [hb.1.1], hb.1.2⟩ hb.2 h with hh | hh
  · exact False.elim (by linarith [hh.2.1, hb.1.1])
  · have hc := rightBoxClock_rightBox w i t
    dsimp [rightBoxClock] at hc
    exact ⟨hh.1, by linarith [hh.2.2]⟩

theorem topCap_not_global_injective : ¬Injective topCap := by
  intro h
  have hp : topCap 14 = topCap 0 := by
    rw [topCap_right_collar (by norm_num : (10 : ℝ) ≤ 14), topCap_zero]
    norm_num
  have hh := h hp
  norm_num at hh



/-- Transition is at its actual global minimum on the initial collar. -/
theorem transition_deriv_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    deriv Real.smoothTransition t = 0 := by
  have hm : IsLocalMin Real.smoothTransition t :=
    Filter.Eventually.of_forall fun x => by
      rw [Real.smoothTransition.zero_of_nonpos ht]
      exact Real.smoothTransition.nonneg x
  exact hm.deriv_eq_zero

/-- Transition is at its actual global maximum on the final collar. -/
theorem transition_deriv_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    deriv Real.smoothTransition t = 0 := by
  have hm : IsLocalMax Real.smoothTransition t :=
    Filter.Eventually.of_forall fun x => by
      rw [Real.smoothTransition.one_of_one_le ht]
      exact Real.smoothTransition.le_one x
  exact hm.deriv_eq_zero

def bendVelocity (t : ℝ) : R3 :=
  ![1 - Real.smoothTransition t + (1 - t) * deriv Real.smoothTransition t,
    -Real.smoothTransition t + (1 - t) * deriv Real.smoothTransition t, 0]

theorem terminalBend_hasDerivAt (t : ℝ) :
    HasDerivAt terminalBend (bendVelocity t) t := by
  have hsm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hh := (hsm.differentiable (by simp) t).hasDerivAt
  have hp := ((hasDerivAt_id t).const_sub 1).mul hh
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · convert (hasDerivAt_id t).add hp using 1
    · funext x
      simp [terminalBend, Pi.add_apply, Pi.mul_apply]
    · simp [bendVelocity]
      ring
  · convert hp using 1 <;> simp [terminalBend, bendVelocity]
    funext x
    simp only [Pi.mul_apply]
  · exact hasDerivAt_const t 0

theorem bendVelocity_left_collar {t : ℝ} (ht : t ≤ 0) :
    bendVelocity t = ![1, 0, 0] := by
  simp [bendVelocity, Real.smoothTransition.zero_of_nonpos ht,
    transition_deriv_zero_of_nonpos ht]

theorem bendVelocity_right_collar {t : ℝ} (ht : 1 ≤ t) :
    bendVelocity t = ![0, -1, 0] := by
  simp [bendVelocity, Real.smoothTransition.one_of_one_le ht,
    transition_deriv_zero_of_one_le ht]

def rightVelocity (s : ℝ) : R3 :=
  ![2 * bendVelocity (s / 3) 1, 2 * bendVelocity (s / 3) 0, 0]

def acrossVelocity (s : ℝ) : R3 :=
  ![-2 * bendVelocity (s / 4) 0, 2 * bendVelocity (s / 4) 1, 0]

def leftVelocity (s : ℝ) : R3 :=
  ![-2 * bendVelocity (s / 3) 1, -2 * bendVelocity (s / 3) 0, 0]

theorem rightCorner_hasDerivAt (s : ℝ) :
    HasDerivAt rightCorner (rightVelocity s) s := by
  have hh := terminalBend_hasDerivAt (s / 3)
  have hd0 := (hasDerivAt_pi.mp hh 0).comp s ((hasDerivAt_id s).div_const 3)
  have hd1 := (hasDerivAt_pi.mp hh 1).comp s ((hasDerivAt_id s).div_const 3)
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · convert (hd1.const_mul 6).const_add 4 using 1 <;> simp [rightCorner, rightVelocity]; ring
  · convert (hd0.const_mul 6).const_add 1 using 1 <;> simp [rightCorner, rightVelocity]; ring
  · exact hasDerivAt_const s 0

theorem acrossCorner_hasDerivAt (s : ℝ) :
    HasDerivAt acrossCorner (acrossVelocity s) s := by
  have hh := terminalBend_hasDerivAt (s / 4)
  have hd0 := (hasDerivAt_pi.mp hh 0).comp s ((hasDerivAt_id s).div_const 4)
  have hd1 := (hasDerivAt_pi.mp hh 1).comp s ((hasDerivAt_id s).div_const 4)
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · convert (hd0.const_mul 8).const_sub 4 using 1 <;>
      simp [acrossCorner, acrossVelocity]; ring
  · convert (hd1.const_mul 8).const_add 7 using 1 <;> simp [acrossCorner, acrossVelocity]; ring
  · exact hasDerivAt_const s 0

theorem leftCorner_hasDerivAt (s : ℝ) :
    HasDerivAt leftCorner (leftVelocity s) s := by
  have hh := terminalBend_hasDerivAt (s / 3)
  have hd0 := (hasDerivAt_pi.mp hh 0).comp s ((hasDerivAt_id s).div_const 3)
  have hd1 := (hasDerivAt_pi.mp hh 1).comp s ((hasDerivAt_id s).div_const 3)
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · convert (hd1.const_mul 6).const_sub (-4) using 1 <;>
      simp [leftCorner, leftVelocity]; ring
  · convert (hd0.const_mul 6).const_sub 7 using 1 <;>
      simp [leftCorner, leftVelocity]; ring
  · exact hasDerivAt_const s 0

theorem rightVelocity_left_collar {s : ℝ} (hs : s ≤ 0) :
    rightVelocity s = ![0, 2, 0] := by
  rw [rightVelocity, bendVelocity_left_collar (by linarith : s / 3 ≤ 0)]
  norm_num

theorem rightVelocity_right_collar {s : ℝ} (hs : 3 ≤ s) :
    rightVelocity s = ![-2, 0, 0] := by
  rw [rightVelocity, bendVelocity_right_collar (by linarith : 1 ≤ s / 3)]
  norm_num

theorem acrossVelocity_left_collar {s : ℝ} (hs : s ≤ 0) :
    acrossVelocity s = ![-2, 0, 0] := by
  rw [acrossVelocity, bendVelocity_left_collar (by linarith : s / 4 ≤ 0)]
  norm_num

theorem acrossVelocity_right_collar {s : ℝ} (hs : 4 ≤ s) :
    acrossVelocity s = ![0, -2, 0] := by
  rw [acrossVelocity, bendVelocity_right_collar (by linarith : 1 ≤ s / 4)]
  norm_num

theorem leftVelocity_left_collar {s : ℝ} (hs : s ≤ 0) :
    leftVelocity s = ![0, -2, 0] := by
  rw [leftVelocity, bendVelocity_left_collar (by linarith : s / 3 ≤ 0)]
  norm_num

theorem leftVelocity_right_collar {s : ℝ} (hs : 3 ≤ s) :
    leftVelocity s = ![2, 0, 0] := by
  rw [leftVelocity, bendVelocity_right_collar (by linarith : 1 ≤ s / 3)]
  norm_num

/-- Actual derivative of the global telescoping sum. -/
def topVelocity (s : ℝ) : R3 :=
  rightVelocity s + acrossVelocity (s - 3) + leftVelocity (s - 7) -
    ![-2, 0, 0] - ![0, -2, 0]

def bottomVelocity (s : ℝ) : R3 :=
  ![-topVelocity (10 - s) 0, topVelocity (10 - s) 1, -topVelocity (10 - s) 2]

theorem topCap_hasDerivAt (s : ℝ) : HasDerivAt topCap (topVelocity s) s := by
  have h2 : HasDerivAt (fun r => acrossCorner (r - 3)) (acrossVelocity (s - 3)) s := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [Function.comp_def, mul_one] using!
      (hasDerivAt_pi.mp (acrossCorner_hasDerivAt (s - 3)) j).comp s
        ((hasDerivAt_id s).sub_const 3)
  have h3 : HasDerivAt (fun r => leftCorner (r - 7)) (leftVelocity (s - 7)) s := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [Function.comp_def, mul_one] using!
      (hasDerivAt_pi.mp (leftCorner_hasDerivAt (s - 7)) j).comp s
        ((hasDerivAt_id s).sub_const 7)
  have hL1 : HasDerivAt firstSeamLine ![-2, 0, 0] s := by
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases j
    · convert ((hasDerivAt_id s).const_mul 2).const_sub 10 using 1 <;> simp [firstSeamLine]
    · exact hasDerivAt_const s 7
    · exact hasDerivAt_const s 0
  have hL2 : HasDerivAt secondSeamLine ![0, -2, 0] s := by
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases j
    · exact hasDerivAt_const s (-4)
    · convert ((hasDerivAt_id s).const_mul 2).const_sub 21 using 1 <;> simp [secondSeamLine]
    · exact hasDerivAt_const s 0
  exact ((rightCorner_hasDerivAt s).add h2).add h3 |>.sub hL1 |>.sub hL2

theorem bottomCap_hasDerivAt (s : ℝ) : HasDerivAt bottomCap (bottomVelocity s) s := by
  have hh := topCap_hasDerivAt (10 - s)
  have hg := (hasDerivAt_id s).const_sub 10
  have hx := (hasDerivAt_pi.mp hh 0).comp s hg
  have hy := (hasDerivAt_pi.mp hh 1).comp s hg
  have hz := (hasDerivAt_pi.mp hh 2).comp s hg
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · convert hx using 1 <;> simp [bottomCap, flipY, bottomVelocity, Function.comp_def]
  · convert hy.neg using 1 <;> simp [bottomCap, flipY, bottomVelocity, Function.comp_def]
    funext x
    simp only [Pi.neg_apply]
  · convert hz using 1 <;> simp [bottomCap, flipY, bottomVelocity, Function.comp_def]

theorem topVelocity_eq_right {s : ℝ} (hs : s ≤ 3) :
    topVelocity s = rightVelocity s := by
  rw [topVelocity, acrossVelocity_left_collar (by linarith : s - 3 ≤ 0),
    leftVelocity_left_collar (by linarith : s - 7 ≤ 0)]
  ext j
  fin_cases j <;> simp [rightVelocity, bendVelocity]

theorem topVelocity_eq_across {s : ℝ} (hs : 3 ≤ s) (ht : s ≤ 7) :
    topVelocity s = acrossVelocity (s - 3) := by
  rw [topVelocity, rightVelocity_right_collar hs,
    leftVelocity_left_collar (by linarith : s - 7 ≤ 0)]
  ext j
  fin_cases j <;> simp [acrossVelocity, bendVelocity]

theorem topVelocity_eq_left {s : ℝ} (hs : 7 ≤ s) :
    topVelocity s = leftVelocity (s - 7) := by
  rw [topVelocity, rightVelocity_right_collar (by linarith : 3 ≤ s),
    acrossVelocity_right_collar (by linarith : 4 ≤ s - 3)]
  ext j
  fin_cases j <;> simp [leftVelocity, bendVelocity]

theorem topCap_fderiv_injective (s : ℝ) : Injective (fderiv ℝ topCap s) := by
  by_cases hs : s ≤ 3
  · have hd := topCap_hasDerivAt s
    rw [topVelocity_eq_right hs] at hd
    rw [hd.hasFDerivAt.fderiv, ← (rightCorner_hasDerivAt s).hasFDerivAt.fderiv]
    exact fderiv_injective_of_smooth_leftInverse _ _ rightCorner_smooth
      rightCornerClock_smooth rightCornerClock_rightCorner s
  · by_cases ht : s ≤ 7
    · have hd := topCap_hasDerivAt s
      rw [topVelocity_eq_across (by linarith : 3 ≤ s) ht] at hd
      rw [hd.hasFDerivAt.fderiv, ← (acrossCorner_hasDerivAt (s - 3)).hasFDerivAt.fderiv]
      exact fderiv_injective_of_smooth_leftInverse _ _ acrossCorner_smooth
        acrossCornerClock_smooth acrossCornerClock_acrossCorner (s - 3)
    · have hd := topCap_hasDerivAt s
      rw [topVelocity_eq_left (by linarith : 7 ≤ s)] at hd
      rw [hd.hasFDerivAt.fderiv, ← (leftCorner_hasDerivAt (s - 7)).hasFDerivAt.fderiv]
      exact fderiv_injective_of_smooth_leftInverse _ _ leftCorner_smooth
        leftCornerClock_smooth leftCornerClock_leftCorner (s - 7)

theorem topCap_isImmersion :
    Manifold.IsImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, R3) ∞ topCap := by
  apply TauCeti.isImmersion_iff_forall_isImmersionAt.mpr
  intro s
  exact KnotHolonomy.Unknotting.DiagramEquivalence.isImmersionAt_of_injective_fderiv
    topCap_smooth s (topCap_fderiv_injective s)

theorem bottomCap_fderiv_injective (s : ℝ) : Injective (fderiv ℝ bottomCap s) := by
  intro u v h
  rw [(bottomCap_hasDerivAt s).hasFDerivAt.fderiv] at h
  apply topCap_fderiv_injective (10 - s)
  rw [(topCap_hasDerivAt (10 - s)).hasFDerivAt.fderiv]
  ext j
  fin_cases j
  · have hx := congrFun h 0
    simpa [ContinuousLinearMap.toSpanSingleton_apply, bottomVelocity] using hx
  · have hy := congrFun h 1
    simpa [ContinuousLinearMap.toSpanSingleton_apply, bottomVelocity] using hy
  · have hz := congrFun h 2
    simpa [ContinuousLinearMap.toSpanSingleton_apply, bottomVelocity] using hz

theorem bottomCap_isImmersion :
    Manifold.IsImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, R3) ∞ bottomCap := by
  apply TauCeti.isImmersion_iff_forall_isImmersionAt.mpr
  intro s
  exact KnotHolonomy.Unknotting.DiagramEquivalence.isImmersionAt_of_injective_fderiv
    bottomCap_smooth s (bottomCap_fderiv_injective s)

@[simp] theorem topVelocity_zero : topVelocity 0 = ![0, 2, 0] := by
  rw [topVelocity_eq_right (by norm_num : (0 : ℝ) ≤ 3),
    rightVelocity_left_collar (by norm_num : (0 : ℝ) ≤ 0)]

@[simp] theorem topVelocity_ten : topVelocity 10 = ![2, 0, 0] := by
  rw [topVelocity_eq_left (by norm_num : (7 : ℝ) ≤ 10),
    leftVelocity_right_collar (by norm_num : (3 : ℝ) ≤ 10 - 7)]

@[simp] theorem bottomVelocity_zero : bottomVelocity 0 = ![-2, 0, 0] := by
  simp [bottomVelocity]

@[simp] theorem bottomVelocity_ten : bottomVelocity 10 = ![0, 2, 0] := by
  simp [bottomVelocity]

theorem topCap_hasDerivAt_zero : HasDerivAt topCap ![0, 2, 0] 0 := by
  simpa using topCap_hasDerivAt 0

theorem topCap_hasDerivAt_ten : HasDerivAt topCap ![2, 0, 0] 10 := by
  simpa using topCap_hasDerivAt 10

theorem bottomCap_hasDerivAt_zero : HasDerivAt bottomCap ![-2, 0, 0] 0 := by
  simpa using bottomCap_hasDerivAt 0

theorem bottomCap_hasDerivAt_ten : HasDerivAt bottomCap ![0, 2, 0] 10 := by
  simpa using bottomCap_hasDerivAt 10

theorem topCap_rightBox_collar_match {n : ℕ} (w : Word n)
    {s : ℝ} (hs : s ≤ 0) (hc : (n : ℝ) ≤ sourceClock n (1 + s)) :
    topCap s = rightBox w (endLabel n 1) (1 + s) := by
  rw [topCap_left_collar hs, rightBox,
    normalizedMap_right_collar w (endLabel n 1) hc, endLabel_involutive n 1]
  ext j
  fin_cases j <;> simp [rightPlacement, strandSign] <;> ring

theorem topCap_leftBox_collar_match {n : ℕ} (w : Word n)
    {r : ℝ} (hr : 0 ≤ r) (hc : sourceClock n r ≤ 0) :
    topCap (10 + r) = leftBox w 0 r := by
  rw [topCap_right_collar (by linarith : 10 ≤ 10 + r), leftBox,
    normalizedMap_left_collar w 0 hc]
  ext j
  fin_cases j <;> simp [leftPlacement, strandSign]; ring

theorem bottomCap_leftBox_collar_match {n : ℕ} (w : Word n)
    {s : ℝ} (hs : s ≤ 0) (hc : sourceClock n (-s) ≤ 0) :
    bottomCap s = leftBox w 1 (-s) := by
  rw [bottomCap_left_collar hs, leftBox, normalizedMap_left_collar w 1 hc]
  ext j
  fin_cases j <;> simp [leftPlacement, strandSign]; ring

theorem bottomCap_rightBox_collar_match {n : ℕ} (w : Word n)
    {r : ℝ} (hr : 0 ≤ r) (hc : sourceClock n r ≤ 0) :
    bottomCap (10 + r) = rightBox w 1 r := by
  rw [bottomCap_right_collar (by linarith : 10 ≤ 10 + r), rightBox,
    normalizedMap_left_collar w 1 hc]
  ext j
  fin_cases j <;> simp [rightPlacement, strandSign] <;> ring

end KnotHolonomy.Family.TwoBoxNumeratorCaps
