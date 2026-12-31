import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeGramRegularity

/-! The square-root metric determinant is independent of the arbitrary
round-frame chart anchor. This follows from the actual orthogonal frame
transition and the determinant transformation law. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff Matrix

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

/-- Actual tensor change between the previously proved round frames. -/
theorem patchedConeRoundBilin_transition (K : Representative) (nu : ℝ)
    (z₀ z₁ : Circle) (p : Complement K) :
    patchedConeRoundBilin K nu z₁ p = (patchedConeRoundBilin K nu z₀ p).comp
      (complementRoundFrameTransition K z₀ z₁ p).toLinearEquiv.toLinearMap
      (complementRoundFrameTransition K z₀ z₁ p).toLinearEquiv.toLinearMap := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  change patchedConeInner K nu p (complementEuclideanRoundFrame K z₁ p u)
    (complementEuclideanRoundFrame K z₁ p v) =
    patchedConeInner K nu p
      (complementEuclideanRoundFrame K z₀ p (complementRoundFrameTransition K z₀ z₁ p u))
      (complementEuclideanRoundFrame K z₀ p (complementRoundFrameTransition K z₀ z₁ p v))
  rw [complementRoundFrameTransition_apply, complementRoundFrameTransition_apply]

/-- Metric determinant independence needs no positivity assumption: the actual
frame-change determinant has square one. -/
theorem patchedConeGram_det_anchor_independent (K : Representative) (nu : ℝ)
    (z₀ z₁ : Circle) (p : Complement K) :
    (patchedConeGram K nu z₀ p).det = (patchedConeGram K nu z₁ p).det := by
  let e := complementRoundFrameTransition K z₀ z₁ p
  let U := LinearMap.toMatrix roundSourceBasis.toBasis roundSourceBasis.toBasis e.toLinearEquiv.toLinearMap
  have hunit : U ∈ Matrix.unitaryGroup (Fin 3) ℝ :=
    e.toMatrix_mem_unitaryGroup roundSourceBasis roundSourceBasis
  have hdet : U.det * U.det = 1 := by
    have h := (Matrix.det_of_mem_unitary hunit).2
    simpa only [star_trivial] using h
  have hm : patchedConeGram K nu z₁ p = Uᵀ * patchedConeGram K nu z₀ p * U := by
    rw [patchedConeGram, patchedConeRoundBilin_transition K nu z₀ z₁ p,
      LinearMap.BilinForm.toMatrix_comp roundSourceBasis.toBasis roundSourceBasis.toBasis]
    rfl
  rw [hm, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  calc
    _ = (U.det * U.det) * (patchedConeGram K nu z₀ p).det := by rw [hdet]; ring
    _ = _ := by ring

/-- The volume density relative to native round measure is genuinely intrinsic. -/
theorem patchedConeVolumeRatio_anchor_independent (K : Representative) (nu : ℝ)
    (z₀ z₁ : Circle) (p : Complement K) :
    patchedConeVolumeRatio K nu z₀ p = patchedConeVolumeRatio K nu z₁ p := by
  rw [patchedConeVolumeRatio, patchedConeVolumeRatio,
    patchedConeGram_det_anchor_independent K nu z₀ z₁ p]

end KnotHolonomy.Dots.Development.SphereIntegration
