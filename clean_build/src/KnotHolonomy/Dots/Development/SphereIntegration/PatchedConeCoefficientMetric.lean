import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeIntrinsicCotangent
import KnotHolonomy.Dots.Development.SphereIntegration.GramSchmidtThreeBasis

/-! Exact coefficient realization of the native patched metric through the
already proved actual round frame. Coefficient norms are not identified with
native model tangent norms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Metric Manifold
open scoped Matrix Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

/-- The algebraic Euclidean-basis coordinates give exactly the already proved
actual round-frame linear combination on the original Pi coordinate source. -/
theorem complementRoundFrame_equivFun (K : Representative) (z₀ : Circle)
    (p : Complement K) (x : R3) :
    complementEuclideanRoundFrame K z₀ p (roundSourceBasis.toBasis.equivFun.symm x) =
      complementRoundFrame K z₀ p x := by
  rw [Module.Basis.equivFun_symm_apply, map_sum]
  simp only [OrthonormalBasis.coe_toBasis, map_smul, complementEuclideanRoundFrame_basis]
  have hx : (∑ i : Fin 3, x i • (Pi.single i 1 : R3)) = x := by
    ext j
    simp [Pi.single_apply]
  calc
    _ = complementRoundFrame K z₀ p (∑ i : Fin 3, x i • (Pi.single i 1 : R3)) := by
      rw [map_sum]
      simp only [map_smul]
    _ = _ := congrArg (complementRoundFrame K z₀ p) hx

/-- Actual native Gram pairing on explicit scalar coefficients. -/
def patchedConeCoefficientBilin (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K) :
    LinearMap.BilinForm ℝ R3 := (patchedConeGram K nu z₀ p).toBilin'

theorem patchedConeCoefficientBilin_apply (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) (x y : R3) :
    patchedConeCoefficientBilin K nu z₀ p x y =
      patchedConeInner K nu p (complementRoundFrame K z₀ p x) (complementRoundFrame K z₀ p y) := by
  rw [patchedConeCoefficientBilin, Matrix.toBilin'_apply', patchedConeGram,
    LinearMap.BilinForm.dotProduct_toMatrix_mulVec roundSourceBasis.toBasis,
    patchedConeRoundBilin_apply, complementRoundFrame_equivFun, complementRoundFrame_equivFun]

theorem patchedConeCoefficientBilin_isSymm (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) : (patchedConeCoefficientBilin K nu z₀ p).IsSymm := by
  apply LinearMap.BilinForm.isSymm_def.mpr
  intro x y
  rw [patchedConeCoefficientBilin_apply, patchedConeCoefficientBilin_apply,
    patchedConeInner_symmetric K nu p]

theorem patchedConeCoefficientBilin_posDef (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) :
    (patchedConeCoefficientBilin K nu z₀ p).toQuadraticMap.PosDef := by
  intro x hx
  have h := (patchedConeGram_posDef K hnu z₀ p).dotProduct_mulVec_pos hx
  change 0 < (patchedConeCoefficientBilin K nu z₀ p) x x
  rw [patchedConeCoefficientBilin, Matrix.toBilin'_apply']
  simpa only [star_trivial] using h

end KnotHolonomy.Dots.Development.SphereIntegration
