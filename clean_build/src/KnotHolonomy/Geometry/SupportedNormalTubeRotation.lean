import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
import KnotHolonomy.Geometry.SmoothPlaneAngleLift
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Compactness.Compact

/-!
# Actual compactly supported normal tube rotations

The literal raw Pi ambient coordinates are (y,r,w). Transverse radius squared
is r^2+w^2. Actual radius preservation gives the opposite-time inverse.
Global scalar smoothness and support are genuine caller inputs.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace KnotHolonomy.Geometry.SupportedNormalTubeRotation
open KnotHolonomy.Dots.SharedGeometry

abbrev Space : Type := Fin 3 → ℝ

def coordinate (i : Fin 3) : Space →L[ℝ] ℝ := ContinuousLinearMap.proj i

@[simp] theorem coordinate_apply (i : Fin 3) (p : Space) : coordinate i p = p i := rfl

def axis (y : ℝ) : Space := ![y, 0, 0]

def radiusSq (p : Space) : ℝ := (p 1) ^ 2 + (p 2) ^ 2

def angle (A ψ : ℝ → ℝ) (t : ℝ) (p : Space) : ℝ := -t * A (p 0) * ψ (radiusSq p)

/-- Literal rotation in the actual two normal coordinates. -/
def rotate (A ψ : ℝ → ℝ) (t : ℝ) (p : Space) : Space :=
  ![p 0, Real.cos (angle A ψ t p) * p 1 - Real.sin (angle A ψ t p) * p 2,
    Real.sin (angle A ψ t p) * p 1 + Real.cos (angle A ψ t p) * p 2]

@[simp] theorem rotate_y (A ψ : ℝ → ℝ) (t : ℝ) (p : Space) : rotate A ψ t p 0 = p 0 := rfl
@[simp] theorem rotate_r (A ψ : ℝ → ℝ) (t : ℝ) (p : Space) : rotate A ψ t p 1 =
    Real.cos (angle A ψ t p) * p 1 - Real.sin (angle A ψ t p) * p 2 := rfl
@[simp] theorem rotate_w (A ψ : ℝ → ℝ) (t : ℝ) (p : Space) : rotate A ψ t p 2 =
    Real.sin (angle A ψ t p) * p 1 + Real.cos (angle A ψ t p) * p 2 := rfl

theorem radiusSq_nonneg (p : Space) : 0 ≤ radiusSq p := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem radiusSq_smooth : ContDiff ℝ ∞ radiusSq :=
  ((coordinate 1).contDiff.pow 2).add ((coordinate 2).contDiff.pow 2)

@[simp] theorem rotate_radiusSq (A ψ : ℝ → ℝ) (t : ℝ) (p : Space) :
    radiusSq (rotate A ψ t p) = radiusSq p := by
  simp only [radiusSq, rotate_r, rotate_w]
  linear_combination ((p 1) ^ 2 + (p 2) ^ 2) * Real.cos_sq_add_sin_sq (angle A ψ t p)

@[simp] theorem angle_on_rotate (A ψ : ℝ → ℝ) (t u : ℝ) (p : Space) :
    angle A ψ u (rotate A ψ t p) = angle A ψ u p := by
  simp only [angle, rotate_y, rotate_radiusSq]

@[simp] theorem rotate_inverse (A ψ : ℝ → ℝ) (t : ℝ) (p : Space) :
    rotate A ψ (-t) (rotate A ψ t p) = p := by
  have ha : angle A ψ (-t) p = -angle A ψ t p := by simp [angle]
  ext i
  fin_cases i
  · simp
  · change rotate A ψ (-t) (rotate A ψ t p) 1 = p 1
    simp only [rotate_r, rotate_w, angle_on_rotate, ha, Real.cos_neg, Real.sin_neg]
    linear_combination (p 1) * Real.cos_sq_add_sin_sq (angle A ψ t p)
  · change rotate A ψ (-t) (rotate A ψ t p) 2 = p 2
    simp only [rotate_w, rotate_r, angle_on_rotate, ha, Real.cos_neg, Real.sin_neg]
    linear_combination (p 2) * Real.cos_sq_add_sin_sq (angle A ψ t p)

@[simp] theorem rotate_zero (A ψ : ℝ → ℝ) (p : Space) : rotate A ψ 0 p = p := by
  ext i
  fin_cases i <;> simp [rotate, angle]

@[simp] theorem rotate_axis (A ψ : ℝ → ℝ) (t y : ℝ) : rotate A ψ t (axis y) = axis y := by
  ext i
  fin_cases i <;> simp [rotate, axis]

theorem rotate_eq_self_of_angle_zero (A ψ : ℝ → ℝ) (t : ℝ) (p : Space)
    (ha : angle A ψ t p = 0) : rotate A ψ t p = p := by
  ext i
  fin_cases i <;> simp [rotate, ha]

theorem angle_joint_smooth (A ψ : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (fun q : ℝ × Space => angle A ψ q.1 q.2) := by
  have hy : ContDiff ℝ ∞ (fun q : ℝ × Space => q.2 0) := (coordinate 0).contDiff.comp contDiff_snd
  have hr : ContDiff ℝ ∞ (fun q : ℝ × Space => radiusSq q.2) := radiusSq_smooth.comp contDiff_snd
  exact (contDiff_fst.neg.mul (hA.comp hy)).mul (hψ.comp hr)

theorem joint_smooth (A ψ : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (fun q : ℝ × Space => rotate A ψ q.1 q.2) := by
  have ha := angle_joint_smooth A ψ hA hψ
  have hc := ha.cos
  have hs := ha.sin
  have h0 : ContDiff ℝ ∞ (fun q : ℝ × Space => q.2 0) := (coordinate 0).contDiff.comp contDiff_snd
  have h1 : ContDiff ℝ ∞ (fun q : ℝ × Space => q.2 1) := (coordinate 1).contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ (fun q : ℝ × Space => q.2 2) := (coordinate 2).contDiff.comp contDiff_snd
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact h0
  · exact (hc.mul h1).sub (hs.mul h2)
  · exact (hs.mul h1).add (hc.mul h2)

theorem joint_inverse_smooth (A ψ : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (fun q : ℝ × Space => rotate A ψ (-q.1) q.2) :=
  (joint_smooth A ψ hA hψ).comp (contDiff_fst.neg.prodMk contDiff_snd)

theorem slice_smooth (A ψ : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (hψ : ContDiff ℝ ∞ ψ) (t : ℝ) :
    ContDiff ℝ ∞ (rotate A ψ t) :=
  (joint_smooth A ψ hA hψ).comp (contDiff_const.prodMk contDiff_id)

/-- An actual global ambient diffeomorphism for every real time. -/
def diffeomorph (A ψ : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (hψ : ContDiff ℝ ∞ ψ) (t : ℝ) :
    Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space where
  toEquiv :=
    { toFun := rotate A ψ t
      invFun := rotate A ψ (-t)
      left_inv := rotate_inverse A ψ t
      right_inv := by intro p; simpa only [neg_neg] using rotate_inverse A ψ (-t) p }
  contMDiff_toFun := (slice_smooth A ψ hA hψ t).contMDiff
  contMDiff_invFun := (slice_smooth A ψ hA hψ (-t)).contMDiff

@[simp] theorem diffeomorph_apply (A ψ : ℝ → ℝ) (hA : ContDiff ℝ ∞ A)
    (hψ : ContDiff ℝ ∞ ψ) (t : ℝ) (p : Space) : diffeomorph A ψ hA hψ t p = rotate A ψ t p := rfl

/-- Actual native unit-interval total map. -/
def totalMap (A ψ : ℝ → ℝ) (q : unitInterval × Space) : unitInterval × Space :=
  (q.1, rotate A ψ (q.1 : ℝ) q.2)

def totalInverse (A ψ : ℝ → ℝ) (q : unitInterval × Space) : unitInterval × Space :=
  (q.1, rotate A ψ (-(q.1 : ℝ)) q.2)

theorem totalMap_smooth (A ψ : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (hψ : ContDiff ℝ ∞ ψ) :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, Space)) ((𝓡∂ 1).prod 𝓘(ℝ, Space)) ∞ (totalMap A ψ) := by
  have ht : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, Space)) 𝓘(ℝ, ℝ) ∞
      (fun q : unitInterval × Space => (q.1 : ℝ)) := contMDiff_subtypeVal_Icc.comp contMDiff_fst
  have hp : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, Space)) 𝓘(ℝ, ℝ × Space) ∞
      (fun q : unitInterval × Space => ((q.1 : ℝ), q.2)) := ht.prodMk_space contMDiff_snd
  exact contMDiff_fst.prodMk ((joint_smooth A ψ hA hψ).contMDiff.comp hp)

theorem totalInverse_smooth (A ψ : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (hψ : ContDiff ℝ ∞ ψ) :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, Space)) ((𝓡∂ 1).prod 𝓘(ℝ, Space)) ∞ (totalInverse A ψ) := by
  have ht : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, Space)) 𝓘(ℝ, ℝ) ∞
      (fun q : unitInterval × Space => (q.1 : ℝ)) := contMDiff_subtypeVal_Icc.comp contMDiff_fst
  have hp : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, Space)) 𝓘(ℝ, ℝ × Space) ∞
      (fun q : unitInterval × Space => ((q.1 : ℝ), q.2)) := ht.prodMk_space contMDiff_snd
  exact contMDiff_fst.prodMk ((joint_inverse_smooth A ψ hA hψ).contMDiff.comp hp)

/-- A genuine native ambient diffeotopy with the literal all-real-time inverse formula. -/
def supported_diffeotopy (A ψ : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (hψ : ContDiff ℝ ∞ ψ) :
    TauCeti.Diffeotopy 𝓘(ℝ, Space) ∞ Space where
  toDiffeomorph :=
    { toEquiv :=
        { toFun := totalMap A ψ
          invFun := totalInverse A ψ
          left_inv := by
            intro q
            apply Prod.ext
            · rfl
            · exact rotate_inverse A ψ (q.1 : ℝ) q.2
          right_inv := by
            intro q
            apply Prod.ext
            · rfl
            · change rotate A ψ (q.1 : ℝ) (rotate A ψ (-(q.1 : ℝ)) q.2) = q.2
              simpa only [neg_neg] using rotate_inverse A ψ (-(q.1 : ℝ)) q.2 }
      contMDiff_toFun := totalMap_smooth A ψ hA hψ
      contMDiff_invFun := totalInverse_smooth A ψ hA hψ }
  fst_apply _ := rfl
  snd_apply_zero' p := rotate_zero A ψ p

@[simp] theorem supported_diffeotopy_apply (A ψ : ℝ → ℝ) (hA : ContDiff ℝ ∞ A)
    (hψ : ContDiff ℝ ∞ ψ) (q : unitInterval × Space) :
    supported_diffeotopy A ψ hA hψ q = rotate A ψ (q.1 : ℝ) q.2 := rfl

/-- The actual closed round cylinder, expressed in the raw ambient coordinates. -/
def cylinder (A : ℝ → ℝ) (ρ : ℝ) : Set Space :=
  {p | p 0 ∈ tsupport A ∧ radiusSq p ≤ ρ ^ 2}

theorem cylinder_isClosed (A : ℝ → ℝ) (ρ : ℝ) : IsClosed (cylinder A ρ) :=
  ((isClosed_tsupport A).preimage (coordinate 0).continuous).inter
    (isClosed_le radiusSq_smooth.continuous continuous_const)

theorem cylinder_isCompact (A : ℝ → ℝ) (hAc : HasCompactSupport A) (ρ : ℝ) (hρ : 0 < ρ) :
    IsCompact (cylinder A ρ) := by
  let B : Fin 3 → Set ℝ := fun i => if i = 0 then tsupport A else Icc (-ρ) ρ
  have hB : IsCompact {p : Space | ∀ i, p i ∈ B i} := by
    apply isCompact_pi_infinite
    intro i
    by_cases hi : i = 0
    · simpa [B, hi] using hAc.isCompact
    · simpa [B, hi] using (isCompact_Icc : IsCompact (Icc (-ρ) ρ))
  apply hB.of_isClosed_subset (cylinder_isClosed A ρ)
  intro p hp i
  fin_cases i
  · exact hp.1
  · change p 1 ∈ Icc (-ρ) ρ
    have hh := hp.2
    dsimp [radiusSq] at hh
    constructor <;> nlinarith [sq_nonneg (p 2)]
  · change p 2 ∈ Icc (-ρ) ρ
    have hh := hp.2
    dsimp [radiusSq] at hh
    constructor <;> nlinarith [sq_nonneg (p 1)]

/-- Identity outside the actual cylinder is uniform over all real times. -/
theorem rotate_eq_self_off_cylinder (A ψ : ℝ → ℝ) (ρ : ℝ)
    (hcut : ∀ s, 0 ≤ s → ρ ^ 2 ≤ s → ψ s = 0) (t : ℝ) (p : Space)
    (hp : p ∉ cylinder A ρ) : rotate A ψ t p = p := by
  apply rotate_eq_self_of_angle_zero
  by_cases hy : p 0 ∈ tsupport A
  · have hr : ρ ^ 2 ≤ radiusSq p := le_of_lt (lt_of_not_ge (fun h => hp ⟨hy, h⟩))
    simp [angle, hcut (radiusSq p) (radiusSq_nonneg p) hr]
  · have hAzero : A (p 0) = 0 := by
      by_contra h
      exact hy (subset_tsupport A h)
    simp [angle, hAzero]

@[simp] theorem rotate_mem_cylinder_iff (A ψ : ℝ → ℝ) (ρ t : ℝ) (p : Space) :
    rotate A ψ t p ∈ cylinder A ρ ↔ p ∈ cylinder A ρ := by
  simp only [cylinder, mem_ofPred_eq, rotate_y, rotate_radiusSq]

theorem displacement_tsupport_subset (A ψ : ℝ → ℝ) (ρ : ℝ)
    (hcut : ∀ s, 0 ≤ s → ρ ^ 2 ≤ s → ψ s = 0) (t : ℝ) :
    tsupport (fun p : Space => rotate A ψ t p - p) ⊆ cylinder A ρ := by
  apply closure_minimal _ (cylinder_isClosed A ρ)
  intro p hp
  by_contra hc
  have he := rotate_eq_self_off_cylinder A ψ ρ hcut t p hc
  exact hp (sub_eq_zero.mpr he)

theorem displacement_hasCompactSupport (A ψ : ℝ → ℝ) (hAc : HasCompactSupport A)
    (ρ : ℝ) (hρ : 0 < ρ) (hcut : ∀ s, 0 ≤ s → ρ ^ 2 ≤ s → ψ s = 0) (t : ℝ) :
    HasCompactSupport (fun p : Space => rotate A ψ t p - p) :=
  (cylinder_isCompact A hAc ρ hρ).of_isClosed_subset (isClosed_tsupport _)
    (displacement_tsupport_subset A ψ ρ hcut t)



def axisAngle (A ψ : ℝ → ℝ) (t y : ℝ) : ℝ := -t * A y * ψ 0

@[simp] theorem angle_axis (A ψ : ℝ → ℝ) (t y : ℝ) :
    angle A ψ t (axis y) = axisAngle A ψ t y := by
  simp [angle, axis, radiusSq, axisAngle]

/-- The actual block diagonal derivative, in literal Pi source/target coordinates. -/
def axisDerivative (A ψ : ℝ → ℝ) (t y : ℝ) : Space →L[ℝ] Space :=
  ContinuousLinearMap.pi ![coordinate 0,
    Real.cos (axisAngle A ψ t y) • coordinate 1 - Real.sin (axisAngle A ψ t y) • coordinate 2,
    Real.sin (axisAngle A ψ t y) • coordinate 1 + Real.cos (axisAngle A ψ t y) • coordinate 2]

@[simp] theorem axisDerivative_apply (A ψ : ℝ → ℝ) (t y : ℝ) (v : Space) :
    axisDerivative A ψ t y v = ![v 0,
      Real.cos (axisAngle A ψ t y) * v 1 - Real.sin (axisAngle A ψ t y) * v 2,
      Real.sin (axisAngle A ψ t y) * v 1 + Real.cos (axisAngle A ψ t y) * v 2] := by
  ext i
  fin_cases i <;> simp [axisDerivative]

/-- The actual product rule cancels every angular derivative term on the normal axis. -/
theorem rotate_hasFDerivAt_axis (A ψ : ℝ → ℝ) (hA : ContDiff ℝ ∞ A)
    (hψ : ContDiff ℝ ∞ ψ) (t y : ℝ) :
    HasFDerivAt (rotate A ψ t) (axisDerivative A ψ t y) (axis y) := by
  have ha : ContDiff ℝ ∞ (angle A ψ t) :=
    (angle_joint_smooth A ψ hA hψ).comp (contDiff_const.prodMk contDiff_id)
  have had := (ha.differentiable (by simp) (axis y)).hasFDerivAt
  have hc := (Real.hasDerivAt_cos (angle A ψ t (axis y))).comp_hasFDerivAt (axis y) had
  have hs := (Real.hasDerivAt_sin (angle A ψ t (axis y))).comp_hasFDerivAt (axis y) had
  have h0 := (coordinate 0).hasFDerivAt (x := axis y)
  have h1 := (coordinate 1).hasFDerivAt (x := axis y)
  have h2 := (coordinate 2).hasFDerivAt (x := axis y)
  apply hasFDerivAt_pi''
  intro i
  fin_cases i
  · convert! h0 using 1
  · convert! (hc.mul h1).sub (hs.mul h2) using 1
    ext v
    simp [axisDerivative, axis, angle, radiusSq, axisAngle]
  · convert! (hs.mul h1).add (hc.mul h2) using 1
    ext v
    simp [axisDerivative, axis, angle, radiusSq, axisAngle]

theorem axis_fderiv (A ψ : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (hψ : ContDiff ℝ ∞ ψ) (t y : ℝ) :
    fderiv ℝ (rotate A ψ t) (axis y) = axisDerivative A ψ t y :=
  (rotate_hasFDerivAt_axis A ψ hA hψ t y).fderiv

/-- The actual Euclidean normal pair, distinct from the raw ambient Pi norm. -/
def normalProjection : Space →L[ℝ] E2 :=
  (coordinate 1).smulRight (basis2 0) + (coordinate 2).smulRight (basis2 1)

@[simp] theorem normalProjection_zero_coordinate (v : Space) : normalProjection v 0 = v 1 := by
  simp [normalProjection, basis2]

@[simp] theorem normalProjection_one_coordinate (v : Space) : normalProjection v 1 = v 2 := by
  simp [normalProjection, basis2]

theorem normalProjection_norm_sq (v : Space) : ‖normalProjection v‖ ^ 2 = radiusSq v := by
  rw [DiskMobius.norm_sq_coordinates]
  simp [radiusSq]

/-- The computed actual ambient derivative rotates precisely the Euclidean normal pair. -/
theorem axis_fderiv_normal_pair (A ψ : ℝ → ℝ) (hA : ContDiff ℝ ∞ A)
    (hψ : ContDiff ℝ ∞ ψ) (t y : ℝ) (v : Space) :
    normalProjection (fderiv ℝ (rotate A ψ t) (axis y) v) =
      DiskMobius.rotation (Circle.exp (axisAngle A ψ t y)) (normalProjection v) := by
  rw [axis_fderiv A ψ hA hψ t y, axisDerivative_apply]
  ext i
  fin_cases i
  · change normalProjection _ 0 = DiskMobius.rotation _ _ 0
    simp
  · change normalProjection _ 1 = DiskMobius.rotation _ _ 1
    simp

/-- Global differential injectivity follows from the actual smooth literal inverse. -/
theorem rotate_fderiv_injective (A ψ : ℝ → ℝ) (hA : ContDiff ℝ ∞ A)
    (hψ : ContDiff ℝ ∞ ψ) (t : ℝ) (p : Space) :
    Injective (fderiv ℝ (rotate A ψ t) p) := by
  have hf := (slice_smooth A ψ hA hψ t).differentiable (by simp)
  have hi := (slice_smooth A ψ hA hψ (-t)).differentiable (by simp)
  have heq : rotate A ψ (-t) ∘ rotate A ψ t = id := by funext x; exact rotate_inverse A ψ t x
  have hd := fderiv_comp p (hi _) (hf p)
  rw [heq, fderiv_id] at hd
  intro v w hvw
  have h := congrArg (fderiv ℝ (rotate A ψ (-t)) (rotate A ψ t p)) hvw
  have hv := congrArg (fun L : Space →L[ℝ] Space => L v) hd
  have hw := congrArg (fun L : Space →L[ℝ] Space => L w) hd
  exact hv.trans (h.trans hw.symm)

/-- The genuine native motion is supported in the proved actual compact cylinder. -/
theorem supported_diffeotopy_off_cylinder (A ψ : ℝ → ℝ) (hA : ContDiff ℝ ∞ A)
    (hψ : ContDiff ℝ ∞ ψ) (ρ : ℝ)
    (hcut : ∀ s, 0 ≤ s → ρ ^ 2 ≤ s → ψ s = 0) (q : unitInterval × Space)
    (hq : q.2 ∉ cylinder A ρ) : supported_diffeotopy A ψ hA hψ q = q.2 :=
  rotate_eq_self_off_cylinder A ψ ρ hcut (q.1 : ℝ) q.2 hq

theorem exists_uniform_compact_support (A ψ : ℝ → ℝ) (hA : ContDiff ℝ ∞ A)
    (hψ : ContDiff ℝ ∞ ψ) (hAc : HasCompactSupport A) (ρ : ℝ) (hρ : 0 < ρ)
    (hcut : ∀ s, 0 ≤ s → ρ ^ 2 ≤ s → ψ s = 0) :
    ∃ K : Set Space, IsCompact K ∧ ∀ q : unitInterval × Space,
      q.2 ∉ K → supported_diffeotopy A ψ hA hψ q = q.2 :=
  ⟨cylinder A ρ, cylinder_isCompact A hAc ρ hρ,
    supported_diffeotopy_off_cylinder A ψ hA hψ ρ hcut⟩

end KnotHolonomy.Geometry.SupportedNormalTubeRotation




