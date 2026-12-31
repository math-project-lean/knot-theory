import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeDuality

/-! Intrinsic native raising/lowering duality and independence from the
auxiliary global round-frame anchor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff Matrix

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

theorem patchedConeFlat_injective (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) : Injective (patchedConeFlat K nu z₀ p) := by
  intro u v h
  apply (complementEuclideanRoundFrame K z₀ p).symm.injective
  apply roundSourceBasis.toBasis.equivFun.injective
  apply (patchedConeGram_posDef K hnu z₀ p).mulVec_injective
  simpa only [patchedConeFlat_coordinates] using
    congrArg (patchedConeCovectorCoordinates K z₀ p) h

theorem patchedConeSharp_flat (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    patchedConeSharp K nu z₀ p (patchedConeFlat K nu z₀ p u) = u := by
  apply patchedConeFlat_injective K hnu z₀ p
  exact patchedConeFlat_sharp K hnu z₀ p _

/-- The inverse-Gram pairing is actual native covector evaluation on the
proved raised vector, not merely a positive coefficient pairing. -/
theorem patchedConeCometric_eq_apply_sharp (K : Representative) (nu : ℝ)
    (z₀ : Circle) (p : Complement K) (a b : TangentSpace (𝓡 3) p →L[ℝ] ℝ) :
    patchedConeCometric K nu z₀ p a b = a (patchedConeSharp K nu z₀ p b) := by
  rw [patchedConeSharp, Module.Basis.equivFun_symm_apply, map_sum, map_sum]
  simp only [patchedConeCometric, dotProduct, map_smul, smul_eq_mul,
    patchedConeCovectorCoordinates, OrthonormalBasis.coe_toBasis]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem patchedConeFlat_anchor_independent (K : Representative) (nu : ℝ)
    (z₀ z₁ : Circle) (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    patchedConeFlat K nu z₀ p u = patchedConeFlat K nu z₁ p u := by
  ext v
  rw [patchedConeFlat_apply, patchedConeFlat_apply]

theorem patchedConeSharp_anchor_independent (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ z₁ : Circle) (p : Complement K) (a : TangentSpace (𝓡 3) p →L[ℝ] ℝ) :
    patchedConeSharp K nu z₀ p a = patchedConeSharp K nu z₁ p a := by
  apply patchedConeFlat_injective K hnu z₀ p
  rw [patchedConeFlat_sharp, patchedConeFlat_anchor_independent K nu z₀ z₁,
    patchedConeFlat_sharp]
  all_goals exact hnu

theorem patchedConeCometric_anchor_independent (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ z₁ : Circle) (p : Complement K) (a b : TangentSpace (𝓡 3) p →L[ℝ] ℝ) :
    patchedConeCometric K nu z₀ p a b = patchedConeCometric K nu z₁ p a b := by
  rw [patchedConeCometric_eq_apply_sharp, patchedConeCometric_eq_apply_sharp,
    patchedConeSharp_anchor_independent K hnu z₀ z₁ p b]

end KnotHolonomy.Dots.Development.SphereIntegration
