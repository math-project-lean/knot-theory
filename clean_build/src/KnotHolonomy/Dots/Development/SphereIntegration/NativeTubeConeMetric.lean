import KnotHolonomy.Dots.Development.SphereIntegration.TubeConeRegularity
import KnotHolonomy.Dots.Development.SphereIntegration.ComplementMetric
import KnotHolonomy.Dots.Development.ReferenceConnection.TubeGeometry

/-! The product-cone pairing pulled to actual complement tangent spaces by
the genuine tube inverse. Its positivity and regularity are derived from the
actual manifold differential. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric Module Manifold Bundle
open scoped InnerProductSpace Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection

/-- Injectivity of the actual inverse-tube derivative on the actual punctured tube. -/
theorem tubeInverse_mfderiv_injective (K : Representative) {p : Complement K}
    (hp : p ∈ puncturedTube K) :
    Injective (mfderiv (𝓡 3) sourceModel (tubeInverse K) p) := by
  have hi := PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 3) sourceModel ∞ (tubularDiffeomorph K).symm hp
  have hchain := mfderiv_comp p (hi.mdifferentiableAt (by simp))
    ((inclusion K).contMDiff.mdifferentiableAt (by simp))
  change mfderiv (𝓡 3) sourceModel (tubeInverse K) p = _ at hchain
  rw [hchain]
  exact (hi.mfderivToContinuousLinearEquiv (by simp)).injective.comp
    ((inclusion K).isImmersion.mfderiv_injective (by simp) p)

/-- True product-cone pairing on literal complement tangents. Totalized inverse
coordinates are only used in notation; geometric claims require tube membership. -/
def nativeTubeConeInner (K : Representative) (nu : ℝ) (p : Complement K)
    (u v : TangentSpace (𝓡 3) p) : ℝ :=
  tubeProductConeTensor K nu (tubeInverse K p)
    (mfderiv (𝓡 3) sourceModel (tubeInverse K) p u)
    (mfderiv (𝓡 3) sourceModel (tubeInverse K) p v)

theorem nativeTubeConeInner_symmetric (K : Representative) (nu : ℝ) (p : Complement K)
    (u v : TangentSpace (𝓡 3) p) : nativeTubeConeInner K nu p u v = nativeTubeConeInner K nu p v u :=
  tubeProductConeTensor_symmetric K nu _ _ _

theorem nativeTubeConeInner_add_left (K : Representative) (nu : ℝ) (p : Complement K)
    (u v w : TangentSpace (𝓡 3) p) :
    nativeTubeConeInner K nu p (u + v) w =
      nativeTubeConeInner K nu p u w + nativeTubeConeInner K nu p v w := by
  simp only [nativeTubeConeInner, map_add, add_apply]

theorem nativeTubeConeInner_smul_left (K : Representative) (nu c : ℝ) (p : Complement K)
    (u v : TangentSpace (𝓡 3) p) :
    nativeTubeConeInner K nu p (c • u) v = c * nativeTubeConeInner K nu p u v := by
  simp only [nativeTubeConeInner, map_smul, smul_apply, smul_eq_mul]

theorem nativeTubeConeInner_self_nonneg (K : Representative) (nu : ℝ) (p : Complement K)
    (u : TangentSpace (𝓡 3) p) : 0 ≤ nativeTubeConeInner K nu p u u :=
  tubeProductConeTensor_self_nonneg K nu _ _

theorem nativeTubeConeInner_self_pos (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    {p : Complement K} (hp : p ∈ puncturedTube K) (u : TangentSpace (𝓡 3) p) (hu : u ≠ 0) :
    0 < nativeTubeConeInner K nu p u u := by
  apply tubeProductConeTensor_self_pos K hnu (tubeInverse_normal_ne_zero K hp)
  intro h
  exact hu ((tubeInverse_mfderiv_injective K hp) (h.trans (map_zero _).symm))

/-- Smoothness of the actual native quadratic form on the punctured tube. -/
theorem nativeTubeConeInner_quadratic_contMDiffOn (K : Representative) (nu : ℝ) :
    ContMDiffOn (𝓡 3).tangent 𝓘(ℝ, ℝ) ∞
      (fun u : TangentBundle (𝓡 3) (Complement K) => nativeTubeConeInner K nu u.proj u.2 u.2)
      {u | u.proj ∈ puncturedTube K} := by
  have hs := puncturedTube_isOpen K
  have ht := (tubeInverse_contMDiffOn K).contMDiffOn_tangentMapWithin (m := ∞)
    (by simp) hs.uniqueMDiffOn
  have hc := (tubeProductConeTensor_quadratic_contMDiffOn K nu).comp ht
    (fun u hu => tubeInverse_normal_ne_zero K hu)
  apply hc.congr
  intro u hu
  change tubeProductConeTensor K nu (tubeInverse K u.proj)
    (mfderiv (𝓡 3) sourceModel (tubeInverse K) u.proj u.2)
    (mfderiv (𝓡 3) sourceModel (tubeInverse K) u.proj u.2) =
    tubeProductConeTensor K nu (tubeInverse K u.proj)
    (mfderivWithin (𝓡 3) sourceModel (tubeInverse K) (puncturedTube K) u.proj u.2)
    (mfderivWithin (𝓡 3) sourceModel (tubeInverse K) (puncturedTube K) u.proj u.2)
  rw [mfderivWithin_eq_mfderiv (hs.uniqueMDiffOn u.proj hu)
    ((tubeInverse_contMDiffAt K hu).mdifferentiableAt (by simp))]

end KnotHolonomy.Dots.Development.SphereIntegration
