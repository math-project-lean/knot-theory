import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCotangent

/-! Actual inverse cotangent metric identities for the native patched cone
pairing, proved through its genuine positive Gram matrix. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff Matrix

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

theorem patchedConeCovectorCoordinates_injective (K : Representative) (z₀ : Circle)
    (p : Complement K) : Injective (patchedConeCovectorCoordinates K z₀ p) := by
  intro a b h
  have hz : patchedConeCovectorCoordinates K z₀ p (a - b) = 0 := by
    ext i
    change a (complementEuclideanRoundFrame K z₀ p (roundSourceBasis i)) -
      b (complementEuclideanRoundFrame K z₀ p (roundSourceBasis i)) = 0
    exact sub_eq_zero.mpr (congrFun h i)
  exact sub_eq_zero.mp ((patchedConeCovectorCoordinates_eq_zero_iff K z₀ p (a - b)).mp hz)

/-- The native lowering map has exactly the actual metric Gram matrix. -/
theorem patchedConeFlat_coordinates (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    patchedConeCovectorCoordinates K z₀ p (patchedConeFlat K nu z₀ p u) =
      patchedConeGram K nu z₀ p *ᵥ
        roundSourceBasis.toBasis.equivFun ((complementEuclideanRoundFrame K z₀ p).symm u) := by
  ext i
  change patchedConeFlat K nu z₀ p u (complementEuclideanRoundFrame K z₀ p (roundSourceBasis i)) = _
  rw [patchedConeFlat_apply, patchedConeInner_symmetric K nu p u]
  calc
    _ = patchedConeRoundBilin K nu z₀ p (roundSourceBasis i)
        ((complementEuclideanRoundFrame K z₀ p).symm u) := by
      simp only [patchedConeRoundBilin_apply, LinearEquiv.apply_symm_apply]
    _ = _ := by
      rw [LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec roundSourceBasis.toBasis]
      have hr : (roundSourceBasis.toBasis.repr (roundSourceBasis i) : Fin 3 → ℝ) = Pi.single i 1 := by
        ext j
        change roundSourceBasis.toBasis.repr (roundSourceBasis.toBasis i) j = (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j
        simp [Pi.single_apply]
      rw [hr, single_one_dotProduct]
      rfl

/-- Actual lowering after raising is the original native covector. -/
theorem patchedConeFlat_sharp (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (a : TangentSpace (𝓡 3) p →L[ℝ] ℝ) :
    patchedConeFlat K nu z₀ p (patchedConeSharp K nu z₀ p a) = a := by
  apply patchedConeCovectorCoordinates_injective K z₀ p
  rw [patchedConeFlat_coordinates, patchedConeSharp, LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (patchedConeGram_det_pos K hnu z₀ p).ne'),
    Matrix.one_mulVec]

/-- The native pairing really evaluates the raised covector. -/
theorem patchedConeInner_sharp (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (a : TangentSpace (𝓡 3) p →L[ℝ] ℝ)
    (u : TangentSpace (𝓡 3) p) :
    patchedConeInner K nu p (patchedConeSharp K nu z₀ p a) u = a u := by
  rw [← patchedConeFlat_apply K nu z₀, patchedConeFlat_sharp K hnu]

end KnotHolonomy.Dots.Development.SphereIntegration
