import KnotHolonomy.Family.SmoothTwistBox
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
import Mathlib.Topology.Order.Compact

/-!
# Compact actual ambient rotation canceling a zero-total-phase twist tangle

The rotation is a genuine identity-based smooth ambient diffeotopy of real
three-space, with an explicit smooth inverse and one compact support box.
The radial cutoff depends on the squared radius, which the rotation preserves.
The canceled phase is exactly zero on both axial exterior collars.

The action on the actual open canceled strands is proved pointwise. This file
does not supply a closed-knot attachment, a C-family identification, or U<=m.
-/

noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Family.TwistCancellationMotion
open SmoothTwistBox

/-- Squared distance to the first coordinate axis. -/
def radiusSquared (p : Space) : ℝ := p 1 ^ 2 + p 2 ^ 2

/-- Equal to one at squared radius <=1, and zero at squared radius >=4.
Using the squared radius avoids a norm singularity at the axis. -/
def radialCutoff (r : ℝ) : ℝ := 1 - Real.smoothTransition ((r - 1) / 3)

theorem radialCutoff_smooth : ContDiff ℝ ∞ radialCutoff := by
  unfold radialCutoff
  fun_prop

theorem radialCutoff_one {r : ℝ} (hr : r ≤ 1) : radialCutoff r = 1 := by
  rw [radialCutoff, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem radialCutoff_zero {r : ℝ} (hr : 4 ≤ r) : radialCutoff r = 0 := by
  rw [radialCutoff, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- An ordinary coordinate rotation, with no topology hidden in its data. -/
def rotate (θ : ℝ) (p : Space) : Space :=
  ![p 0, p 1 * Real.cos θ - p 2 * Real.sin θ,
    p 1 * Real.sin θ + p 2 * Real.cos θ]

@[simp] theorem rotate_axial (θ : ℝ) (p : Space) : rotate θ p 0 = p 0 := rfl

@[simp] theorem rotate_zero (p : Space) : rotate 0 p = p := by
  ext i
  fin_cases i <;> simp [rotate]

/-- The radius is invariant even when the eventual angle depends on radius. -/
theorem radiusSquared_rotate (θ : ℝ) (p : Space) :
    radiusSquared (rotate θ p) = radiusSquared p := by
  dsimp [radiusSquared, rotate]
  calc
    _ = (p 1 ^ 2 + p 2 ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = p 1 ^ 2 + p 2 ^ 2 := by rw [Real.cos_sq_add_sin_sq]; ring

/-- Negating the angle is the actual inverse rotation. -/
theorem rotate_neg_rotate (θ : ℝ) (p : Space) : rotate (-θ) (rotate θ p) = p := by
  ext i
  fin_cases i
  · rfl
  · change (p 1 * Real.cos θ - p 2 * Real.sin θ) * Real.cos (-θ) -
      (p 1 * Real.sin θ + p 2 * Real.cos θ) * Real.sin (-θ) = p 1
    rw [Real.cos_neg, Real.sin_neg]
    calc
      _ = p 1 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = p 1 := by rw [Real.cos_sq_add_sin_sq]; ring
  · change (p 1 * Real.cos θ - p 2 * Real.sin θ) * Real.sin (-θ) +
      (p 1 * Real.sin θ + p 2 * Real.cos θ) * Real.cos (-θ) = p 2
    rw [Real.cos_neg, Real.sin_neg]
    calc
      _ = p 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = p 2 := by rw [Real.cos_sq_add_sin_sq]; ring

theorem rotate_joint_smooth : ContDiff ℝ ∞ (fun q : ℝ × Space => rotate q.1 q.2) := by
  have h₁ : ContDiff ℝ ∞ (fun q : ℝ × Space => q.2 1) := by fun_prop
  have h₂ : ContDiff ℝ ∞ (fun q : ℝ × Space => q.2 2) := by fun_prop
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun q : ℝ × Space => q.2 0)
    fun_prop
  · exact (h₁.mul (Real.contDiff_cos.comp contDiff_fst)).sub
      (h₂.mul (Real.contDiff_sin.comp contDiff_fst))
  · exact (h₁.mul (Real.contDiff_sin.comp contDiff_fst)).add
      (h₂.mul (Real.contDiff_cos.comp contDiff_fst))

/-- The compact rotation angle for the actual canceled phase. -/
def angle (m : ℕ) (t : ℝ) (p : Space) : ℝ :=
  -Real.smoothTransition t * cancelledPhase m (p 0) * radialCutoff (radiusSquared p)

theorem angle_joint_smooth (m : ℕ) :
    ContDiff ℝ ∞ (fun q : ℝ × Space => angle m q.1 q.2) := by
  have h₀ : ContDiff ℝ ∞ (fun q : ℝ × Space => q.2 0) := by fun_prop
  have hr : ContDiff ℝ ∞ (fun q : ℝ × Space => radiusSquared q.2) := by
    unfold radiusSquared
    fun_prop
  exact (((Real.smoothTransition.contDiff.comp contDiff_fst).neg).mul
    ((pairPhase_smooth m (-1) 1).comp h₀)).mul (radialCutoff_smooth.comp hr)

/-- Radius and axial invariance retain the same angle after any rotation. -/
theorem angle_rotate (m : ℕ) (t θ : ℝ) (p : Space) :
    angle m t (rotate θ p) = angle m t p := by
  simp only [angle, rotate_axial, radiusSquared_rotate]

/-- Forward ambient map at any real time. -/
def forward (m : ℕ) (t : ℝ) (p : Space) : Space := rotate (angle m t p) p

/-- Explicit actual inverse ambient map at the same time. -/
def inverse (m : ℕ) (t : ℝ) (p : Space) : Space := rotate (-angle m t p) p

theorem inverse_forward (m : ℕ) (t : ℝ) (p : Space) :
    inverse m t (forward m t p) = p := by
  simp only [inverse, forward, angle_rotate]
  exact rotate_neg_rotate _ _

theorem forward_inverse (m : ℕ) (t : ℝ) (p : Space) :
    forward m t (inverse m t p) = p := by
  simp only [inverse, forward, angle_rotate]
  simpa only [neg_neg] using rotate_neg_rotate (-angle m t p) p

theorem forward_joint_smooth (m : ℕ) :
    ContDiff ℝ ∞ (fun q : ℝ × Space => forward m q.1 q.2) :=
  rotate_joint_smooth.comp ((angle_joint_smooth m).prodMk contDiff_snd)

theorem inverse_joint_smooth (m : ℕ) :
    ContDiff ℝ ∞ (fun q : ℝ × Space => inverse m q.1 q.2) :=
  rotate_joint_smooth.comp ((angle_joint_smooth m).neg.prodMk contDiff_snd)

@[simp] theorem forward_zero (m : ℕ) (p : Space) : forward m 0 p = p := by
  simp [forward, angle]

private theorem realTime_smooth :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, Space)) 𝓘(ℝ, ℝ × Space) ∞
      (fun q : unitInterval × Space => ((q.1 : ℝ), q.2)) :=
  ((contMDiff_subtypeVal_Icc (x := 0) (y := 1)).comp contMDiff_fst).prodMk_space contMDiff_snd

/-- The jointly smooth total diffeomorphism on the real unit time interval.
Its inverse is explicit, and both maps preserve the time coordinate. -/
def totalDiffeomorph (m : ℕ) :
    (unitInterval × Space) ≃ₘ⟮(𝓡∂ 1).prod 𝓘(ℝ, Space),
      (𝓡∂ 1).prod 𝓘(ℝ, Space)⟯ unitInterval × Space where
  toFun q := (q.1, forward m (q.1 : ℝ) q.2)
  invFun q := (q.1, inverse m (q.1 : ℝ) q.2)
  left_inv q := by
    exact Prod.ext rfl (inverse_forward m (q.1 : ℝ) q.2)
  right_inv q := by
    exact Prod.ext rfl (forward_inverse m (q.1 : ℝ) q.2)
  contMDiff_toFun := contMDiff_fst.prodMk
    ((forward_joint_smooth m).contMDiff.comp realTime_smooth)
  contMDiff_invFun := contMDiff_fst.prodMk
    ((inverse_joint_smooth m).contMDiff.comp realTime_smooth)

/-- A genuine smooth ambient diffeotopy of actual three-space. -/
def motion (m : ℕ) : TauCeti.Diffeotopy 𝓘(ℝ, Space) ∞ Space where
  toDiffeomorph := totalDiffeomorph m
  fst_apply _ := rfl
  snd_apply_zero' p := forward_zero m p

@[simp] theorem motion_apply (m : ℕ) (t : unitInterval) (p : Space) :
    motion m (t, p) = forward m (t : ℝ) p := rfl

/-- One closed finite box contains the support at every time. -/
def supportBox (m : ℕ) : Set Space :=
  Icc ![0, -2, -2] ![2 * (m : ℝ), 2, 2]

theorem supportBox_isCompact (m : ℕ) : IsCompact (supportBox m) := isCompact_Icc

private theorem cancelledPhase_zero_collar (m : ℕ) {s : ℝ}
    (hs : s ≤ 0 ∨ 2 * (m : ℝ) ≤ s) : cancelledPhase m s = 0 := by
  rcases hs with hs | hs
  · exact pairPhase_left_collar m (-1) 1 hs
  · rw [cancelledPhase, pairPhase_right_collar m (-1) 1 hs]
    ring

/-- Outside the compact box the actual angle vanishes for all real times. -/
theorem angle_zero_off_support (m : ℕ) (t : ℝ) (p : Space)
    (hp : p ∉ supportBox m) : angle m t p = 0 := by
  by_cases hx : p 0 ∈ Icc 0 (2 * (m : ℝ))
  · have hr : 4 ≤ radiusSquared p := by
      by_contra hn
      have hlt : p 1 ^ 2 + p 2 ^ 2 < 4 := not_le.mp hn
      apply hp
      constructor
      · intro i
        fin_cases i
        · exact hx.1
        · change -2 ≤ p 1
          have hsq := sq_nonneg (p 2); nlinarith
        · change -2 ≤ p 2
          have hsq := sq_nonneg (p 1); nlinarith
      · intro i
        fin_cases i
        · exact hx.2
        · change p 1 ≤ 2
          have hsq := sq_nonneg (p 2); nlinarith
        · change p 2 ≤ 2
          have hsq := sq_nonneg (p 1); nlinarith
    simp [angle, radialCutoff_zero hr]
  · have hz : cancelledPhase m (p 0) = 0 := by
      apply cancelledPhase_zero_collar
      simp only [mem_Icc, not_and_or, not_le] at hx
      exact hx.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le)
    simp [angle, hz]

/-- The ambient diffeotopy is uniformly compactly supported. -/
theorem motion_fixed_off_support (m : ℕ) (t : unitInterval) (p : Space)
    (hp : p ∉ supportBox m) : motion m (t, p) = p := by
  rw [motion_apply, forward, angle_zero_off_support m (t : ℝ) p hp, rotate_zero]

/-- Constant-angle rotation adds to the actual strand phase. -/
theorem rotate_strand (φ : ℝ → ℝ) (θ : ℝ) (i : Fin 2) (s : ℝ) :
    rotate θ (strand φ i s) = strand (fun u => φ u + θ) i s := by
  ext j
  fin_cases j
  · rfl
  · change (strandSign i * Real.cos (φ s)) * Real.cos θ -
        (strandSign i * Real.sin (φ s)) * Real.sin θ =
      strandSign i * Real.cos (φ s + θ)
    rw [Real.cos_add]
    ring
  · change (strandSign i * Real.cos (φ s)) * Real.sin θ +
        (strandSign i * Real.sin (φ s)) * Real.cos θ =
      strandSign i * Real.sin (φ s + θ)
    rw [Real.sin_add]
    ring

/-- The ambient rotation realizes the exact phase-shrinking action on every
point of both actual open canceled strands. -/
theorem forward_strand (m : ℕ) (t : ℝ) (i : Fin 2) (s : ℝ) :
    forward m t (strand (cancelledPhase m) i s) =
      cancelledMovie m (Real.smoothTransition t) i s := by
  have hr : radiusSquared (strand (cancelledPhase m) i s) = 1 := strand_radius _ _ _
  have ha : angle m t (strand (cancelledPhase m) i s) =
      -Real.smoothTransition t * cancelledPhase m s := by
    simp only [angle, strand_axial, hr, radialCutoff_one (by norm_num : (1 : ℝ) ≤ 1), mul_one]
  rw [forward, ha, rotate_strand]
  unfold cancelledMovie
  have he : cancelledPhase m s + -Real.smoothTransition t * cancelledPhase m s =
      (1 - Real.smoothTransition t) * cancelledPhase m s := by ring
  simp only [strand, he]

/-- Its genuine final ambient diffeomorphism sends the entire canceled
tangle to the two straight strands, with source labels unchanged. -/
theorem motion_final_strand (m : ℕ) (i : Fin 2) (s : ℝ) :
    (motion m).final (strand (cancelledPhase m) i s) = ![s, strandSign i, 0] := by
  rw [TauCeti.Diffeotopy.final_apply, motion_apply, forward_strand]
  simp

end KnotHolonomy.Family.TwistCancellationMotion


