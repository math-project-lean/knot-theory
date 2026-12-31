import KnotHolonomy.Family.DoubleTwistSeifertGlobalPortSources
import KnotHolonomy.Geometry.SupportedNormalTubeRotation

/-!
# Actual supported rotation of each full global disk port

A literal axial cutoff equals one on a larger closed padded core containing
all of the original cap. Its product with the actual angle is globally smooth
by zero germs outside its compact support, without global angle smoothness.
The actual tube rotation is conjugated by the literal Q coordinates.
The support radius is a genuine positive parameter; no far-image avoidance,
whole-boundary fixation, graph strip, shear or band conclusion is inferred.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace KnotHolonomy.Family.DoubleTwistSeifertGlobalPortRotation
open SmoothTwistBox DoubleTwistSeifertGlobalPortSources DoubleTwistSeifertGlobalFilling DoubleTwistSeifertGlobalBridgeCut
open KnotHolonomy.Geometry KnotHolonomy.Dots.SharedGeometry

/-- Larger than the entire original closed cap by genuine source padding. -/
def coreLower (m : ℕ) (hm : 0 < m) (a : Fin 4) : ℝ := -(3 * portRadius m hm a / 2) - paddingRadius m hm a / 2

def coreUpper (m : ℕ) (hm : 0 < m) (a : Fin 4) : ℝ := 3 * portRadius m hm a / 2 + paddingRadius m hm a / 2

def coreInterval (m : ℕ) (hm : 0 < m) (a : Fin 4) : Set ℝ := Icc (coreLower m hm a) (coreUpper m hm a)

def coreNeighborhood (m : ℕ) (hm : 0 < m) (a : Fin 4) : Set ℝ := Ioo (coreLower m hm a) (coreUpper m hm a)

def supportLower (m : ℕ) (hm : 0 < m) (a : Fin 4) : ℝ := -(3 * portRadius m hm a / 2) - 3 * paddingRadius m hm a / 4

def supportUpper (m : ℕ) (hm : 0 < m) (a : Fin 4) : ℝ := 3 * portRadius m hm a / 2 + 3 * paddingRadius m hm a / 4

def supportInterval (m : ℕ) (hm : 0 < m) (a : Fin 4) : Set ℝ := Icc (supportLower m hm a) (supportUpper m hm a)

/-- Product of two literal infinite-flat transition functions. -/
def axialCutoff (m : ℕ) (hm : 0 < m) (a : Fin 4) (y : ℝ) : ℝ :=
  Real.smoothTransition ((y - supportLower m hm a) / (paddingRadius m hm a / 4)) *
    Real.smoothTransition ((supportUpper m hm a - y) / (paddingRadius m hm a / 4))

theorem fullInterval_subset_coreNeighborhood (m : ℕ) (hm : 0 < m) (a : Fin 4) : portInterval m hm a ⊆ coreNeighborhood m hm a := by
  intro y hy
  have hd := paddingRadius_pos m hm a
  constructor <;> dsimp [coreLower, coreUpper] <;> linarith [hy.1, hy.2]

theorem coreInterval_subset_J (m : ℕ) (hm : 0 < m) (a : Fin 4) : coreInterval m hm a ⊆ portNeighborhood m hm a := by
  intro y hy
  have hd := paddingRadius_pos m hm a
  dsimp [coreInterval, coreLower, coreUpper] at hy
  constructor <;> dsimp [portLower, portUpper] <;> linarith [hy.1, hy.2]

theorem supportInterval_subset_J (m : ℕ) (hm : 0 < m) (a : Fin 4) : supportInterval m hm a ⊆ portNeighborhood m hm a := by
  intro y hy
  have hd := paddingRadius_pos m hm a
  dsimp [supportInterval, supportLower, supportUpper] at hy
  constructor <;> dsimp [portLower, portUpper] <;> linarith [hy.1, hy.2]

theorem axialCutoff_smooth (m : ℕ) (hm : 0 < m) (a : Fin 4) : ContDiff ℝ ∞ (axialCutoff m hm a) := by
  unfold axialCutoff
  fun_prop

theorem axialCutoff_one (m : ℕ) (hm : 0 < m) (a : Fin 4) (y : ℝ) (hy : y ∈ coreInterval m hm a) : axialCutoff m hm a y = 1 := by
  have hd : 0 < paddingRadius m hm a / 4 := by have h := paddingRadius_pos m hm a; positivity
  have hl : 1 ≤ (y - supportLower m hm a) / (paddingRadius m hm a / 4) := by
    apply (le_div_iff₀ hd).mpr
    dsimp [supportLower, coreInterval, coreLower, coreUpper] at *
    linarith [hy.1]
  have hr : 1 ≤ (supportUpper m hm a - y) / (paddingRadius m hm a / 4) := by
    apply (le_div_iff₀ hd).mpr
    dsimp [supportUpper, coreInterval, coreLower, coreUpper] at *
    linarith [hy.2]
  simp only [axialCutoff, Real.smoothTransition.one_of_one_le hl, Real.smoothTransition.one_of_one_le hr, mul_one]

theorem axialCutoff_zero_left (m : ℕ) (hm : 0 < m) (a : Fin 4) (y : ℝ) (hy : y ≤ supportLower m hm a) : axialCutoff m hm a y = 0 := by
  have hd : 0 ≤ paddingRadius m hm a / 4 := le_of_lt (div_pos (paddingRadius_pos m hm a) (by norm_num))
  rw [axialCutoff, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) hd), zero_mul]

theorem axialCutoff_zero_right (m : ℕ) (hm : 0 < m) (a : Fin 4) (y : ℝ) (hy : supportUpper m hm a ≤ y) : axialCutoff m hm a y = 0 := by
  have hd : 0 ≤ paddingRadius m hm a / 4 := le_of_lt (div_pos (paddingRadius_pos m hm a) (by norm_num))
  rw [axialCutoff, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) hd), mul_zero]

theorem axialCutoff_tsupport_subset_interval (m : ℕ) (hm : 0 < m) (a : Fin 4) : tsupport (axialCutoff m hm a) ⊆ supportInterval m hm a := by
  apply closure_minimal _ isClosed_Icc
  intro y hy
  constructor
  · by_contra h
    exact hy (axialCutoff_zero_left m hm a y (le_of_lt (lt_of_not_ge h)))
  · by_contra h
    exact hy (axialCutoff_zero_right m hm a y (le_of_lt (lt_of_not_ge h)))

theorem axialCutoff_tsupport_subset_J (m : ℕ) (hm : 0 < m) (a : Fin 4) : tsupport (axialCutoff m hm a) ⊆ portNeighborhood m hm a :=
  (axialCutoff_tsupport_subset_interval m hm a).trans (supportInterval_subset_J m hm a)

theorem axialCutoff_hasCompactSupport (m : ℕ) (hm : 0 < m) (a : Fin 4) : HasCompactSupport (axialCutoff m hm a) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (axialCutoff_tsupport_subset_interval m hm a)

/-- This product is the zero extension of its J-smooth factor, proved below. -/
def cutoffAngle (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (y : ℝ) : ℝ :=
  axialCutoff m hm a y * normalAngle m hm a side y

theorem cutoffAngle_eq_normalAngle (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (y : ℝ) (hy : y ∈ coreInterval m hm a) :
    cutoffAngle m hm a side y = normalAngle m hm a side y := by rw [cutoffAngle, axialCutoff_one m hm a y hy, one_mul]

theorem cutoffAngle_zero_off_J (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (y : ℝ) (hy : y ∉ portNeighborhood m hm a) : cutoffAngle m hm a side y = 0 := by
  have hχ : axialCutoff m hm a y = 0 := by
    by_contra h
    exact hy (axialCutoff_tsupport_subset_J m hm a (subset_tsupport _ h))
  simp [cutoffAngle, hχ]

/-- Only local smoothness of theta on J is used; off support there is a zero germ. -/
theorem cutoffAngle_smooth (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) : ContDiff ℝ ∞ (cutoffAngle m hm a side) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ portNeighborhood m hm a
  · exact (axialCutoff_smooth m hm a).contDiffAt.mul
      ((normalAngle_smooth m hm a side).contDiffAt ((portNeighborhood_isOpen m hm a).mem_nhds hy))
  · have ho : y ∉ tsupport (axialCutoff m hm a) := fun h => hy (axialCutoff_tsupport_subset_J m hm a h)
    have hz : cutoffAngle m hm a side =ᶠ[𝓝 y] (fun _ => 0) := by
      filter_upwards [(isClosed_tsupport (axialCutoff m hm a)).isOpen_compl.mem_nhds ho] with w hw
      have hχ : axialCutoff m hm a w = 0 := by
        by_contra h
        exact hw (subset_tsupport _ h)
      simp [cutoffAngle, hχ]
    exact contDiffAt_const.congr_of_eventuallyEq hz

theorem cutoffAngle_tsupport_subset_J (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) : tsupport (cutoffAngle m hm a side) ⊆ portNeighborhood m hm a :=
  tsupport_mul_subset_left.trans (axialCutoff_tsupport_subset_J m hm a)

theorem cutoffAngle_hasCompactSupport (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) : HasCompactSupport (cutoffAngle m hm a side) :=
  (axialCutoff_hasCompactSupport m hm a).mul_right

/-- Literal radial squared-distance cutoff for each actual positive radius. -/
def radialCutoff (ρ : ℝ) (s : ℝ) : ℝ := 1 - Real.smoothTransition ((s - ρ ^ 2 / 4) / (3 * ρ ^ 2 / 4))

theorem radialCutoff_smooth (ρ : ℝ) : ContDiff ℝ ∞ (radialCutoff ρ) := by unfold radialCutoff; fun_prop

theorem radialCutoff_one (ρ : ℝ) (hρ : 0 < ρ) (s : ℝ) (hs : s ≤ ρ ^ 2 / 4) : radialCutoff ρ s = 1 := by
  rw [radialCutoff, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (by positivity)), sub_zero]

theorem radialCutoff_zero (ρ : ℝ) (hρ : 0 < ρ) (s : ℝ) (hs : ρ ^ 2 ≤ s) : radialCutoff ρ s = 0 := by
  have hd : 0 < 3 * ρ ^ 2 / 4 := by positivity
  have hh : 1 ≤ (s - ρ ^ 2 / 4) / (3 * ρ ^ 2 / 4) := (le_div_iff₀ hd).mpr (by linarith)
  rw [radialCutoff, Real.smoothTransition.one_of_one_le hh, sub_self]

@[simp] theorem radialCutoff_at_zero (ρ : ℝ) (hρ : 0 < ρ) : radialCutoff ρ 0 = 1 := radialCutoff_one ρ hρ 0 (by positivity)

theorem radialCutoff_one_near_zero (ρ : ℝ) (hρ : 0 < ρ) : radialCutoff ρ =ᶠ[𝓝 0] (fun _ => 1) := by
  filter_upwards [Iio_mem_nhds (by positivity : (0 : ℝ) < ρ ^ 2 / 4)] with s hs
  exact radialCutoff_one ρ hρ s hs.le

/-- Actual global coordinates Q, packaged only from proved literal inverse maps. -/
def frameDiffeomorph (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space where
  toEquiv :=
    { toFun := frame m hm a side
      invFun := frameInverse m hm a side
      left_inv := frameInverse_frame m hm a side
      right_inv := frame_frameInverse m hm a side }
  contMDiff_toFun := (frame_smooth m hm a side).contMDiff
  contMDiff_invFun := (frameInverse_smooth m hm a side).contMDiff

@[simp] theorem frameDiffeomorph_apply (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (p : Space) :
    frameDiffeomorph m hm a side p = frame m hm a side p := rfl

@[simp] theorem frameDiffeomorph_symm_apply (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (p : Space) :
    (frameDiffeomorph m hm a side).symm p = frameInverse m hm a side p := rfl

/-- Literal Q-conjugation at every real time. -/
def forward (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ t : ℝ) (p : Space) : Space :=
  frame m hm a side (SupportedNormalTubeRotation.rotate (cutoffAngle m hm a side) (radialCutoff ρ) t (frameInverse m hm a side p))

@[simp] theorem forward_inverse (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ t : ℝ) (p : Space) :
    forward m hm a side ρ (-t) (forward m hm a side ρ t p) = p := by
  rw [forward, forward, frameInverse_frame, SupportedNormalTubeRotation.rotate_inverse, frame_frameInverse]

@[simp] theorem forward_zero (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ : ℝ) (p : Space) : forward m hm a side ρ 0 p = p := by
  rw [forward, SupportedNormalTubeRotation.rotate_zero, frame_frameInverse]

theorem forward_joint_smooth (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ : ℝ) :
    ContDiff ℝ ∞ (fun q : ℝ × Space => forward m hm a side ρ q.1 q.2) :=
  (frame_smooth m hm a side).comp
    ((SupportedNormalTubeRotation.joint_smooth _ _ (cutoffAngle_smooth m hm a side) (radialCutoff_smooth ρ)).comp
      (contDiff_fst.prodMk ((frameInverse_smooth m hm a side).comp contDiff_snd)))

theorem forward_slice_smooth (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ t : ℝ) :
    ContDiff ℝ ∞ (forward m hm a side ρ t) :=
  (frame_smooth m hm a side).comp
    ((SupportedNormalTubeRotation.slice_smooth _ _ (cutoffAngle_smooth m hm a side) (radialCutoff_smooth ρ) t).comp
      (frameInverse_smooth m hm a side))

/-- Actual native ambient diffeomorphisms, including all real times. -/
def sliceDiffeomorph (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ t : ℝ) : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space where
  toEquiv :=
    { toFun := forward m hm a side ρ t
      invFun := forward m hm a side ρ (-t)
      left_inv := forward_inverse m hm a side ρ t
      right_inv := by intro p; simpa only [neg_neg] using forward_inverse m hm a side ρ (-t) p }
  contMDiff_toFun := (forward_slice_smooth m hm a side ρ t).contMDiff
  contMDiff_invFun := (forward_slice_smooth m hm a side ρ (-t)).contMDiff

@[simp] theorem sliceDiffeomorph_apply (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ t : ℝ) (p : Space) :
    sliceDiffeomorph m hm a side ρ t p = forward m hm a side ρ t p := rfl

/-- Native ambient diffeotopy obtained by genuine Q-conjugation. -/
def portMotion (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ : ℝ) : TauCeti.Diffeotopy 𝓘(ℝ, Space) ∞ Space :=
  (SupportedNormalTubeRotation.supported_diffeotopy _ _ (cutoffAngle_smooth m hm a side) (radialCutoff_smooth ρ)).transDiffeomorph
    (frameDiffeomorph m hm a side)

@[simp] theorem portMotion_apply (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ : ℝ) (q : unitInterval × Space) :
    portMotion m hm a side ρ q = forward m hm a side ρ (q.1 : ℝ) q.2 := rfl

/-- Literal physical support, not a presumed avoidance certificate. -/
def physicalSupport (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ : ℝ) : Set Space :=
  frame m hm a side '' SupportedNormalTubeRotation.cylinder (cutoffAngle m hm a side) ρ

theorem physicalSupport_isCompact (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ : ℝ) (hρ : 0 < ρ) : IsCompact (physicalSupport m hm a side ρ) :=
  (SupportedNormalTubeRotation.cylinder_isCompact _ (cutoffAngle_hasCompactSupport m hm a side) ρ hρ).image (frame_smooth m hm a side).continuous

theorem mem_physicalSupport_iff (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ : ℝ) (p : Space) :
    p ∈ physicalSupport m hm a side ρ ↔ frameInverse m hm a side p ∈ SupportedNormalTubeRotation.cylinder (cutoffAngle m hm a side) ρ := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa only [frameInverse_frame] using hq
  · intro hp
    exact ⟨_, hp, frame_frameInverse m hm a side p⟩

theorem physicalSupport_y_mem_J (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ : ℝ) (p : Space) (hp : p ∈ physicalSupport m hm a side ρ) :
    p 1 - portY m hm a ∈ portNeighborhood m hm a :=
  cutoffAngle_tsupport_subset_J m hm a side ((mem_physicalSupport_iff m hm a side ρ p).mp hp).1

/-- Actual pointwise identity outside one compact physical set, for every real time. -/
theorem forward_off_support (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ) (p : Space)
    (hp : p ∉ physicalSupport m hm a side ρ) : forward m hm a side ρ t p = p := by
  have hn : frameInverse m hm a side p ∉ SupportedNormalTubeRotation.cylinder (cutoffAngle m hm a side) ρ :=
    fun h => hp ((mem_physicalSupport_iff m hm a side ρ p).mpr h)
  rw [forward, SupportedNormalTubeRotation.rotate_eq_self_off_cylinder _ _ ρ
    (fun s _ hs => radialCutoff_zero ρ hρ s hs) t _ hn, frame_frameInverse]

theorem forward_displacement_tsupport_subset (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ) :
    tsupport (fun p => forward m hm a side ρ t p - p) ⊆ physicalSupport m hm a side ρ := by
  apply closure_minimal _ (physicalSupport_isCompact m hm a side ρ hρ).isClosed
  intro p hp
  by_contra hn
  exact hp (sub_eq_zero.mpr (forward_off_support m hm a side ρ hρ t p hn))

theorem forward_displacement_hasCompactSupport (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ) :
    HasCompactSupport (fun p => forward m hm a side ρ t p - p) :=
  (physicalSupport_isCompact m hm a side ρ hρ).of_isClosed_subset (isClosed_tsupport _)
    (forward_displacement_tsupport_subset m hm a side ρ hρ t)

@[simp] theorem frame_axis (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (y : ℝ) :
    frame m hm a side (SupportedNormalTubeRotation.axis y) = portGraph m hm a y := by simp [frame, SupportedNormalTubeRotation.axis, portGraph]

@[simp] theorem frameInverse_portGraph (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (y : ℝ) :
    frameInverse m hm a side (portGraph m hm a y) = SupportedNormalTubeRotation.axis y := by rw [← frame_axis m hm a side y, frameInverse_frame]

/-- The complete physical cap axis is fixed at all real times. -/
@[simp] theorem forward_portGraph (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ t y : ℝ) :
    forward m hm a side ρ t (portGraph m hm a y) = portGraph m hm a y := by
  rw [forward, frameInverse_portGraph, SupportedNormalTubeRotation.rotate_axis, frame_axis]

theorem forward_fullCap_boundary (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ t y : ℝ) (hy : y ∈ portInterval m hm a) :
    forward m hm a side ρ t (ambientFilling m hm (circlePoint (portSource m hm a y))) =
      ambientFilling m hm (circlePoint (portSource m hm a y)) := by
  have hB : ambientFilling m hm (circlePoint (portSource m hm a y)) = portGraph m hm a y :=
    (diskFilling_boundary m hm _).trans (portSource_closed_eq m hm a y hy)
  rw [hB, forward_portGraph]

/-- Actual transformed collar in the raw Q coordinates. -/
def rotatedCoordinateCollar (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ t : ℝ) (p : ℝ × ℝ) : Space :=
  SupportedNormalTubeRotation.rotate (cutoffAngle m hm a side) (radialCutoff ρ) t (coordinateSurface m hm a side p)

/-- Actual physical rotated collar, retaining the literal filling. -/
def rotatedPhysicalCollar (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ t : ℝ) (p : ℝ × ℝ) : Space :=
  forward m hm a side ρ t (ambientFilling m hm (sourceCollar m hm a p))

@[simp] theorem rotatedPhysicalCollar_coordinates (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ t : ℝ) (p : ℝ × ℝ) :
    frameInverse m hm a side (rotatedPhysicalCollar m hm a side ρ t p) = rotatedCoordinateCollar m hm a side ρ t p := by
  simp only [rotatedPhysicalCollar, forward, frameInverse_frame, rotatedCoordinateCollar, coordinateSurface]

theorem rotatedCoordinateCollar_smooth_on_domain (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ t : ℝ) :
    ContDiffOn ℝ ∞ (rotatedCoordinateCollar m hm a side ρ t) (coordinateDomain m hm a) :=
  (SupportedNormalTubeRotation.slice_smooth _ _ (cutoffAngle_smooth m hm a side) (radialCutoff_smooth ρ) t).comp_contDiffOn
    (coordinateSurface_smooth_on_domain m hm a side)

/-- Actual physical collar equals Q of the proved coordinate collar. -/
theorem rotatedPhysicalCollar_eq_frame (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ t : ℝ) (p : ℝ × ℝ) :
    rotatedPhysicalCollar m hm a side ρ t p = frame m hm a side (rotatedCoordinateCollar m hm a side ρ t p) := rfl

theorem rotatedPhysicalCollar_smooth_on_domain (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ t : ℝ) :
    ContDiffOn ℝ ∞ (rotatedPhysicalCollar m hm a side ρ t) (coordinateDomain m hm a) :=
  (frame_smooth m hm a side).comp_contDiffOn (rotatedCoordinateCollar_smooth_on_domain m hm a side ρ t)
theorem rotatedCoordinateCollar_fderiv_injective (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ t : ℝ) (p : ℝ × ℝ) (hp : p ∈ collarStrip m hm) :
    Injective (fderiv ℝ (rotatedCoordinateCollar m hm a side ρ t) p) := by
  have hG := ((coordinateSurface_smooth_on_domain m hm a side).contDiffAt ((coordinateDomain_isOpen m hm a).mem_nhds
    (collarStrip_subset_coordinateDomain m hm a hp))).differentiableAt (by simp)
  have hR := (SupportedNormalTubeRotation.slice_smooth _ _ (cutoffAngle_smooth m hm a side) (radialCutoff_smooth ρ) t).differentiable (by simp) (coordinateSurface m hm a side p)
  change Injective (fderiv ℝ (SupportedNormalTubeRotation.rotate _ _ t ∘ coordinateSurface m hm a side) p)
  rw [fderiv_comp p hR hG]
  exact (SupportedNormalTubeRotation.rotate_fderiv_injective _ _ (cutoffAngle_smooth m hm a side) (radialCutoff_smooth ρ) t _).comp
    (coordinateSurface_fderiv_injective m hm a side p hp)

theorem rotatedCoordinateCollar_boundary (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ t y : ℝ) (hy : y ∈ portNeighborhood m hm a) :
    rotatedCoordinateCollar m hm a side ρ t (y, 0) = SupportedNormalTubeRotation.axis y := by
  rw [rotatedCoordinateCollar, coordinateSurface_boundary m hm a side y hy]
  exact SupportedNormalTubeRotation.rotate_axis _ _ t y

/-- Actual chain rule at every boundary point of J. -/
theorem rotatedCoordinateCollar_fderiv_boundary_apply (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ t y : ℝ)
    (hy : y ∈ portNeighborhood m hm a) (v : ℝ × ℝ) :
    fderiv ℝ (rotatedCoordinateCollar m hm a side ρ t) (y, 0) v =
      SupportedNormalTubeRotation.axisDerivative (cutoffAngle m hm a side) (radialCutoff ρ) t y
        (fderiv ℝ (coordinateSurface m hm a side) (y, 0) v) := by
  have hp : (y, (0 : ℝ)) ∈ collarStrip m hm := by change |(0 : ℝ)| < collarMargin m hm; simpa using collarMargin_pos m hm
  have hG := ((coordinateSurface_smooth_on_domain m hm a side).contDiffAt ((coordinateDomain_isOpen m hm a).mem_nhds
    (collarStrip_subset_coordinateDomain m hm a hp))).differentiableAt (by simp)
  have hR := (SupportedNormalTubeRotation.slice_smooth _ _ (cutoffAngle_smooth m hm a side) (radialCutoff_smooth ρ) t).differentiable (by simp) (coordinateSurface m hm a side (y, 0))
  change fderiv ℝ (SupportedNormalTubeRotation.rotate _ _ t ∘ coordinateSurface m hm a side) (y, 0) v = _
  rw [fderiv_comp (y, 0) hR hG]
  change fderiv ℝ (SupportedNormalTubeRotation.rotate _ _ t) (coordinateSurface m hm a side (y, 0)) (fderiv ℝ (coordinateSurface m hm a side) (y, 0) v) = _
  rw [coordinateSurface_boundary m hm a side y hy]
  change fderiv ℝ (SupportedNormalTubeRotation.rotate _ _ t) (SupportedNormalTubeRotation.axis y) _ = _
  rw [SupportedNormalTubeRotation.axis_fderiv _ _ (cutoffAngle_smooth m hm a side) (radialCutoff_smooth ρ) t y]

/-- The actual y-column is unchanged for all times on the entire padded J. -/
theorem rotatedCoordinateCollar_fderiv_y (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ t y : ℝ) (hy : y ∈ portNeighborhood m hm a) :
    fderiv ℝ (rotatedCoordinateCollar m hm a side ρ t) (y, 0) (1, 0) = ![1, 0, 0] := by
  rw [rotatedCoordinateCollar_fderiv_boundary_apply m hm a side ρ t y hy, coordinateSurface_fderiv_y m hm a side y hy,
    SupportedNormalTubeRotation.axisDerivative_apply]
  ext i
  fin_cases i <;> simp

/-- Identification uses the fixed genuine E2 normal plane, never the raw Pi norm. -/
theorem radialColumn_normalProjection (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (y : ℝ) :
    SupportedNormalTubeRotation.normalProjection (radialColumn m hm a side y) = normalPair m hm a side y := by
  ext i
  fin_cases i <;> simp

/-- Actual all-time rotation of the normal derivative throughout the larger core. -/
theorem rotatedCoordinateCollar_fderiv_v_normal (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ : ℝ) (hρ : 0 < ρ) (t y : ℝ)
    (hy : y ∈ coreInterval m hm a) :
    SupportedNormalTubeRotation.normalProjection (fderiv ℝ (rotatedCoordinateCollar m hm a side ρ t) (y, 0) (0, 1)) =
      DiskMobius.rotation (Circle.exp (-t * normalAngle m hm a side y)) (normalPair m hm a side y) := by
  have hJ := coreInterval_subset_J m hm a hy
  rw [rotatedCoordinateCollar_fderiv_boundary_apply m hm a side ρ t y hJ]
  change SupportedNormalTubeRotation.normalProjection (SupportedNormalTubeRotation.axisDerivative _ _ t y (radialColumn m hm a side y)) = _
  rw [← SupportedNormalTubeRotation.axis_fderiv _ _ (cutoffAngle_smooth m hm a side) (radialCutoff_smooth ρ) t y,
    SupportedNormalTubeRotation.axis_fderiv_normal_pair _ _ (cutoffAngle_smooth m hm a side) (radialCutoff_smooth ρ) t y (radialColumn m hm a side y), radialColumn_normalProjection]
  simp only [SupportedNormalTubeRotation.axisAngle, cutoffAngle_eq_normalAngle m hm a side y hy, radialCutoff_at_zero ρ hρ, mul_one]

/-- At final time the actual normal derivative is positive in the r coordinate. -/
theorem rotatedCoordinateCollar_fderiv_v_final_normal (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ : ℝ) (hρ : 0 < ρ) (y : ℝ)
    (hy : y ∈ coreInterval m hm a) :
    SupportedNormalTubeRotation.normalProjection (fderiv ℝ (rotatedCoordinateCollar m hm a side ρ 1) (y, 0) (0, 1)) =
      ‖normalPair m hm a side y‖ • basis2 0 := by
  rw [rotatedCoordinateCollar_fderiv_v_normal m hm a side ρ hρ 1 y hy]
  simp only [neg_mul, one_mul]
  rw [normalAngle_rotates_pair m hm a side y (coreInterval_subset_J m hm a hy),
    ← DiskMobius.norm_sq_coordinates, Real.sqrt_sq (norm_nonneg _)]

/-- Literal raw column: kappa remains axial, while actual E2 norm supplies r. -/
theorem rotatedCoordinateCollar_fderiv_v_final (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ : ℝ) (hρ : 0 < ρ) (y : ℝ)
    (hy : y ∈ coreInterval m hm a) :
    fderiv ℝ (rotatedCoordinateCollar m hm a side ρ 1) (y, 0) (0, 1) = ![radialColumn m hm a side y 0, ‖normalPair m hm a side y‖, 0] := by
  have hN := rotatedCoordinateCollar_fderiv_v_final_normal m hm a side ρ hρ y hy
  ext i
  fin_cases i
  · rw [rotatedCoordinateCollar_fderiv_boundary_apply m hm a side ρ 1 y (coreInterval_subset_J m hm a hy), SupportedNormalTubeRotation.axisDerivative_apply]
    rfl
  · have h := congrArg (fun p : E2 => p 0) hN
    simpa [basis2] using h
  · have h := congrArg (fun p : E2 => p 1) hN
    simpa [basis2] using h

theorem rotatedCoordinateCollar_final_r_pos (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ : ℝ) (hρ : 0 < ρ) (y : ℝ)
    (hy : y ∈ coreInterval m hm a) : 0 < fderiv ℝ (rotatedCoordinateCollar m hm a side ρ 1) (y, 0) (0, 1) 1 := by
  rw [rotatedCoordinateCollar_fderiv_v_final m hm a side ρ hρ y hy]
  exact norm_pos_iff.mpr (normalPair_ne_zero m hm a side y (coreInterval_subset_J m hm a hy))

theorem fullCap_final_columns (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (ρ : ℝ) (hρ : 0 < ρ) (y : ℝ)
    (hy : y ∈ portInterval m hm a) :
    fderiv ℝ (rotatedCoordinateCollar m hm a side ρ 1) (y, 0) (1, 0) = ![1, 0, 0] ∧
    fderiv ℝ (rotatedCoordinateCollar m hm a side ρ 1) (y, 0) (0, 1) = ![radialColumn m hm a side y 0, ‖normalPair m hm a side y‖, 0] ∧
    0 < fderiv ℝ (rotatedCoordinateCollar m hm a side ρ 1) (y, 0) (0, 1) 1 := by
  have hc : y ∈ coreInterval m hm a :=
    ⟨(fullInterval_subset_coreNeighborhood m hm a hy).1.le, (fullInterval_subset_coreNeighborhood m hm a hy).2.le⟩
  exact ⟨rotatedCoordinateCollar_fderiv_y m hm a side ρ 1 y (coreInterval_subset_J m hm a hc),
    rotatedCoordinateCollar_fderiv_v_final m hm a side ρ hρ y hc, rotatedCoordinateCollar_final_r_pos m hm a side ρ hρ y hc⟩

end KnotHolonomy.Family.DoubleTwistSeifertGlobalPortRotation