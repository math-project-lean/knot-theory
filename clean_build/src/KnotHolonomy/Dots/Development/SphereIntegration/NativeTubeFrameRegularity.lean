import KnotHolonomy.Dots.Development.SphereIntegration.TubeSourceFrameRegularity
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeCometric
import KnotHolonomy.Dots.Development.SphereIntegration.ConeSmoothSectionOperations
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-! Genuine smooth local tube fields and the exact transported frame bracket. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotNormalTwoFrame KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.GaugeGeometry

/-- Actual inverse-tube differential is invertible on its proved geometric domain. -/
theorem tubeInverse_mfderiv_isInvertible (K : Representative) {p : Complement K}
    (hp : p ∈ puncturedTube K) :
    (mfderiv (𝓡 3) sourceModel (tubeInverse K) p).IsInvertible :=
  ⟨nativeTubeInverseDerivativeEquiv K hp, rfl⟩

/-- The native field is the literal vector-field pullback; only its punctured-tube germ is used. -/
def nativeTubeConeVectorField (K : Representative) (nu : ℝ) (i : Fin 3) :
    (p : Complement K) → TangentSpace (𝓡 3) p :=
  VectorField.mpullback (𝓡 3) sourceModel (tubeInverse K) (fun x => tubeConeSourceFrame K nu x i)

theorem nativeTubeConeVectorField_param (K : Representative) (nu : ℝ)
    (x : nativeTubeSourceOpen K) (i : Fin 3) :
    nativeTubeConeVectorField K nu i (nativeTubeParam K x) = nativeTubeConeFrame K nu x i := by
  apply (tubeInverse_mfderiv_isInvertible K (nativeTubeParam_mem_puncturedTube K x)).inverse_apply_eq.mpr
  rw [nativeTubeConeFrame_inverse, tubeInverse_nativeTubeParam]

theorem nativeTubeConeVectorField_contMDiffAt (K : Representative) (nu : ℝ)
    {p : Complement K} (hp : p ∈ puncturedTube K) (i : Fin 3) :
    ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, nativeTubeConeVectorField K nu i q⟩ : TangentBundle (𝓡 3) (Complement K))) p :=
  (tubeConeSourceFrame_contMDiffAt K nu (tubeInverse_normal_ne_zero K hp) i).mpullback_vectorField_preimage
    (tubeInverse_contMDiffAt K hp) (tubeInverse_mfderiv_isInvertible K hp) (by simp)

/-- The full source-frame bracket is transported exactly, with no correction term discarded. -/
theorem nativeTubeConeVectorField_bracket (K : Representative) (nu : ℝ)
    {p : Complement K} (hp : p ∈ puncturedTube K) (i j : Fin 3) :
    VectorField.mlieBracket (𝓡 3) (nativeTubeConeVectorField K nu i) (nativeTubeConeVectorField K nu j) p =
      VectorField.mpullback (𝓡 3) sourceModel (tubeInverse K)
        (VectorField.mlieBracket sourceModel (fun x => tubeConeSourceFrame K nu x i)
          (fun x => tubeConeSourceFrame K nu x j)) p := by
  have h := VectorField.mpullback_mlieBracket
    ((tubeConeSourceFrame_contMDiffAt K nu (tubeInverse_normal_ne_zero K hp) i).mdifferentiableAt (by simp))
    ((tubeConeSourceFrame_contMDiffAt K nu (tubeInverse_normal_ne_zero K hp) j).mdifferentiableAt (by simp))
    (tubeInverse_contMDiffAt K hp) (by simp : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω))
  exact h.symm

/-- Genuine native Koszul rows on the moving tube fields, retaining the exact Lie-bracket term. -/
theorem nativeSmoothD1_tubeVectorFields {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : Representative) (nu : ℝ)
    (cov : CovariantDerivative (𝓡 3) V (Bundle.Trivial (Complement K) V))
    (α : ConeSmoothOneForm K V) {p : Complement K} (hp : p ∈ puncturedTube K) (i j : Fin 3) :
    nativeSmoothD1 cov α p (nativeTubeConeVectorField K nu i p) (nativeTubeConeVectorField K nu j p) =
      cov (fun q => α q (nativeTubeConeVectorField K nu j q)) p (nativeTubeConeVectorField K nu i p) -
      cov (fun q => α q (nativeTubeConeVectorField K nu i q)) p (nativeTubeConeVectorField K nu j p) -
      α p (VectorField.mpullback (𝓡 3) sourceModel (tubeInverse K)
        (VectorField.mlieBracket sourceModel (fun x => tubeConeSourceFrame K nu x i)
          (fun x => tubeConeSourceFrame K nu x j)) p) := by
  rw [nativeSmoothD1_apply, nativeCovariantExteriorDerivative_apply _ _ _
    ((nativeTubeConeVectorField_contMDiffAt K nu hp i).mdifferentiableAt (by simp))
    ((nativeTubeConeVectorField_contMDiffAt K nu hp j).mdifferentiableAt (by simp)),
    nativeTubeConeVectorField_bracket K nu hp]

end KnotHolonomy.Dots.Development.SphereIntegration
