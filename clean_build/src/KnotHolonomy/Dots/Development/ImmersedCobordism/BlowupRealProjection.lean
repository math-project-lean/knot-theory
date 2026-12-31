import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupExceptionalSphere

/-! # Actual Euclidean blowdown, inverse and compact radius cuts -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

/-- The physical E4 blowdown, retaining the standard ordered real coordinates. -/
def realBlowdown (x : LocalBlowup) : E4 := complexFour (localBlowdown x)

def realBlowdownInverse (v : E4) : LocalBlowup := localBlowdownInverse (complexCoordinates v)

theorem realBlowdown_smooth : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, E4) ∞ realBlowdown :=
  complexFour.contDiff.contMDiff.comp localBlowdown_smooth

theorem realBlowdown_isProperMap : IsProperMap realBlowdown :=
  complexFour.toHomeomorph.isProperMap.comp localBlowdown_isProperMap

theorem realBlowdown_inverse (v : E4) (hv : v ≠ 0) : realBlowdown (realBlowdownInverse v) = v := by
  have hc : complexCoordinates v ≠ 0 := fun h => hv (complexCoordinates.injective (h.trans (map_zero _).symm))
  change complexFour (localBlowdown (localBlowdownInverse (complexCoordinates v))) = v
  rw [localBlowdown_inverse _ hc, complexFour_complexCoordinates]

theorem realBlowdownInverse_blowdown (x : LocalBlowup) (hx : realBlowdown x ≠ 0) :
    realBlowdownInverse (realBlowdown x) = x := by
  have hc : localBlowdown x ≠ 0 := by intro h; apply hx; simp [realBlowdown, h]
  change localBlowdownInverse (complexCoordinates (complexFour (localBlowdown x))) = x
  rw [complexCoordinates_complexFour, localBlowdownInverse_blowdown x hc]

theorem realBlowdownInverse_smoothOn :
    ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ, ℂ × ℂ) ∞ realBlowdownInverse {v : E4 | v ≠ 0} := by
  apply localBlowdownInverse_smoothOn.comp complexCoordinates.contDiff.contMDiff.contMDiffOn
  intro v hv
  exact fun h => hv (complexCoordinates.injective (h.trans (map_zero _).symm))

/-- Genuine local homeomorphism off the exceptional sphere, in physical E4 coordinates. -/
def realBlowdownOpenPartialHomeomorph : OpenPartialHomeomorph LocalBlowup E4 where
  toFun := realBlowdown
  invFun := realBlowdownInverse
  source := {x | realBlowdown x ≠ 0}
  target := {v | v ≠ 0}
  map_source' _ hx := hx
  map_target' v hv := by
    change realBlowdown (realBlowdownInverse v) ≠ 0
    rw [realBlowdown_inverse v hv]
    exact hv
  left_inv' x hx := realBlowdownInverse_blowdown x hx
  right_inv' v hv := realBlowdown_inverse v hv
  open_source := isOpen_ne.preimage realBlowdown_smooth.continuous
  open_target := isOpen_ne
  continuousOn_toFun := realBlowdown_smooth.continuous.continuousOn
  continuousOn_invFun := realBlowdownInverse_smoothOn.continuousOn

/-- Compact physical radius cut; the C×C max norm never replaces the E4 radius. -/
def localBlowupClosedBall (r : ℝ) : Set LocalBlowup := realBlowdown ⁻¹' Metric.closedBall (0 : E4) r

theorem localBlowupClosedBall_isCompact (r : ℝ) : IsCompact (localBlowupClosedBall r) :=
  realBlowdown_isProperMap.isCompact_preimage (isCompact_closedBall (0 : E4) r)

theorem realBlowdown_norm_sq (x : LocalBlowup) :
    ‖realBlowdown x‖ ^ 2 = Complex.normSq (localBlowdown x).1 + Complex.normSq (localBlowdown x).2 :=
  complexFour_norm_sq (localBlowdown x)

theorem complexFour_first_axis (u : ℂ) : complexFour (u, 0) = sourcePlane (Complex.orthonormalBasisOneI.repr u) := by
  apply complexCoordinates.injective
  rw [complexCoordinates_complexFour, complexCoordinates_sourcePlane]
  simp

theorem complexFour_second_axis (u : ℂ) : complexFour (0, u) = secondPlane (Complex.orthonormalBasisOneI.repr u) := by
  apply complexCoordinates.injective
  rw [complexCoordinates_complexFour, complexCoordinates_secondPlane]
  simp

@[simp] theorem realBlowdown_firstAxisLift (u : ℂ) :
    realBlowdown (firstAxisLift u) = sourcePlane (Complex.orthonormalBasisOneI.repr u) := by
  rw [realBlowdown, localBlowdown_firstAxisLift, complexFour_first_axis]

@[simp] theorem realBlowdown_secondAxisLift (u : ℂ) :
    realBlowdown (secondAxisLift u) = secondPlane (Complex.orthonormalBasisOneI.repr u) := by
  rw [realBlowdown, localBlowdown_secondAxisLift, complexFour_second_axis]

end KnotHolonomy.Dots.Development.ImmersedCobordism
