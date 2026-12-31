import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeGram

/-! Genuine native covectors expressed in the actual round frame, and the
positive inverse-Gram pairing. Raising/lowering identities are proved using
the same literal matrix inverse, rather than supplied as assumptions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff Matrix

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

/-- Components of an actual continuous native covector in the actual round frame. -/
def patchedConeCovectorCoordinates (K : Representative) (z₀ : Circle) (p : Complement K)
    (a : TangentSpace (𝓡 3) p →L[ℝ] ℝ) : Fin 3 → ℝ :=
  fun i => a (complementEuclideanRoundFrame K z₀ p (roundSourceBasis i))

/-- The actual frame spans: no nonzero native covector has zero coordinates. -/
theorem patchedConeCovectorCoordinates_eq_zero_iff (K : Representative) (z₀ : Circle)
    (p : Complement K) (a : TangentSpace (𝓡 3) p →L[ℝ] ℝ) :
    patchedConeCovectorCoordinates K z₀ p a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hl : a.toLinearMap.comp (complementEuclideanRoundFrame K z₀ p).toLinearMap = 0 := by
      apply roundSourceBasis.toBasis.ext
      intro i
      exact congrFun h i
    ext u
    have hv := LinearMap.congr_fun hl ((complementEuclideanRoundFrame K z₀ p).symm u)
    simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, LinearMap.zero_apply,
      zero_apply] using hv
  · rintro rfl
    funext i
    rfl

/-- Inverse-Gram pairing on genuine native continuous covectors. -/
def patchedConeCometric (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K)
    (a b : TangentSpace (𝓡 3) p →L[ℝ] ℝ) : ℝ :=
  patchedConeCovectorCoordinates K z₀ p a ⬝ᵥ
    (patchedConeGram K nu z₀ p)⁻¹ *ᵥ patchedConeCovectorCoordinates K z₀ p b

theorem patchedConeCometric_self_pos (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (a : TangentSpace (𝓡 3) p →L[ℝ] ℝ) (ha : a ≠ 0) :
    0 < patchedConeCometric K nu z₀ p a a := by
  have hc : patchedConeCovectorCoordinates K z₀ p a ≠ 0 :=
    mt (patchedConeCovectorCoordinates_eq_zero_iff K z₀ p a).mp ha
  have h := (patchedConeGram_inverse_posDef K hnu z₀ p).dotProduct_mulVec_pos hc
  simpa only [star_trivial, patchedConeCometric] using h

/-- Lowering by the constructed native metric, bundled as an actual continuous covector. -/
def patchedConeFlat (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K)
    (u : TangentSpace (𝓡 3) p) : TangentSpace (𝓡 3) p →L[ℝ] ℝ :=
  ((patchedConeRoundBilin K nu z₀ p ((complementEuclideanRoundFrame K z₀ p).symm u)).toContinuousLinearMap).comp
    (complementEuclideanRoundFrame K z₀ p).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem patchedConeFlat_apply (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K)
    (u v : TangentSpace (𝓡 3) p) :
    patchedConeFlat K nu z₀ p u v = patchedConeInner K nu p u v := by
  change patchedConeInner K nu p
    (complementEuclideanRoundFrame K z₀ p ((complementEuclideanRoundFrame K z₀ p).symm u))
    (complementEuclideanRoundFrame K z₀ p ((complementEuclideanRoundFrame K z₀ p).symm v)) = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Raising by the actual matrix inverse in the actual frame. -/
def patchedConeSharp (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K)
    (a : TangentSpace (𝓡 3) p →L[ℝ] ℝ) : TangentSpace (𝓡 3) p :=
  complementEuclideanRoundFrame K z₀ p (roundSourceBasis.toBasis.equivFun.symm
    ((patchedConeGram K nu z₀ p)⁻¹ *ᵥ patchedConeCovectorCoordinates K z₀ p a))

end KnotHolonomy.Dots.Development.SphereIntegration
