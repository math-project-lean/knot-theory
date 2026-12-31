import KnotHolonomy.Dots.Development.SphereIntegration.TubeSourceFrameBracket
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeFrameRegularity

/-! Exact native moving-frame brackets, including the genuine polar correction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotNormalTwoFrame KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.GaugeGeometry

/-- The actual unit longitude and radial fields commute, with true speed retained. -/
theorem nativeTubeConeVectorField_longitude_radial (K : Representative) (nu : ℝ)
    {p : Complement K} (hp : p ∈ puncturedTube K) :
    VectorField.mlieBracket (𝓡 3) (nativeTubeConeVectorField K nu 0) (nativeTubeConeVectorField K nu 1) p = 0 := by
  rw [nativeTubeConeVectorField_bracket K nu hp, VectorField.mpullback_apply,
    tubeConeSourceFrame_longitude_radial K nu _ (tubeInverse_normal_ne_zero K hp), map_zero]

/-- The actual unit longitude and angular fields commute, with true speed retained. -/
theorem nativeTubeConeVectorField_longitude_angular (K : Representative) (nu : ℝ)
    {p : Complement K} (hp : p ∈ puncturedTube K) :
    VectorField.mlieBracket (𝓡 3) (nativeTubeConeVectorField K nu 0) (nativeTubeConeVectorField K nu 2) p = 0 := by
  rw [nativeTubeConeVectorField_bracket K nu hp, VectorField.mpullback_apply,
    tubeConeSourceFrame_longitude_angular K nu _ (tubeInverse_normal_ne_zero K hp), map_zero]

/-- The actual native frame bracket is exactly minus inverse radius times the angular unit field. -/
theorem nativeTubeConeVectorField_radial_angular (K : Representative) (nu : ℝ)
    {p : Complement K} (hp : p ∈ puncturedTube K) :
    VectorField.mlieBracket (𝓡 3) (nativeTubeConeVectorField K nu 1) (nativeTubeConeVectorField K nu 2) p =
      -‖(tubeInverse K p).2‖⁻¹ • nativeTubeConeVectorField K nu 2 p := by
  rw [nativeTubeConeVectorField_bracket K nu hp, VectorField.mpullback_apply,
    tubeConeSourceFrame_radial_angular K nu _ (tubeInverse_normal_ne_zero K hp), map_smul]
  rfl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Exact radial-angular native exterior row, with the positive one-over-radius coframe correction. -/
theorem nativeSmoothD1_tube_radial_angular (K : Representative) (nu : ℝ)
    (cov : CovariantDerivative (𝓡 3) V (Bundle.Trivial (Complement K) V))
    (α : ConeSmoothOneForm K V) {p : Complement K} (hp : p ∈ puncturedTube K) :
    nativeSmoothD1 cov α p (nativeTubeConeVectorField K nu 1 p) (nativeTubeConeVectorField K nu 2 p) =
      cov (fun q => α q (nativeTubeConeVectorField K nu 2 q)) p (nativeTubeConeVectorField K nu 1 p) -
      cov (fun q => α q (nativeTubeConeVectorField K nu 1 q)) p (nativeTubeConeVectorField K nu 2 p) +
      ‖(tubeInverse K p).2‖⁻¹ • α p (nativeTubeConeVectorField K nu 2 p) := by
  rw [nativeSmoothD1_apply, nativeCovariantExteriorDerivative_apply _ _ _
    ((nativeTubeConeVectorField_contMDiffAt K nu hp 1).mdifferentiableAt (by simp))
    ((nativeTubeConeVectorField_contMDiffAt K nu hp 2).mdifferentiableAt (by simp)),
    nativeTubeConeVectorField_radial_angular K nu hp]
  simp only [neg_smul, map_neg, map_smul, sub_neg_eq_add]

/-- Exact angular-longitude native exterior row; zero mixed bracket is proved geometrically. -/
theorem nativeSmoothD1_tube_angular_longitude (K : Representative) (nu : ℝ)
    (cov : CovariantDerivative (𝓡 3) V (Bundle.Trivial (Complement K) V))
    (α : ConeSmoothOneForm K V) {p : Complement K} (hp : p ∈ puncturedTube K) :
    nativeSmoothD1 cov α p (nativeTubeConeVectorField K nu 2 p) (nativeTubeConeVectorField K nu 0 p) =
      cov (fun q => α q (nativeTubeConeVectorField K nu 0 q)) p (nativeTubeConeVectorField K nu 2 p) -
      cov (fun q => α q (nativeTubeConeVectorField K nu 2 q)) p (nativeTubeConeVectorField K nu 0 p) := by
  rw [nativeSmoothD1_apply, nativeCovariantExteriorDerivative_apply _ _ _
    ((nativeTubeConeVectorField_contMDiffAt K nu hp 2).mdifferentiableAt (by simp))
    ((nativeTubeConeVectorField_contMDiffAt K nu hp 0).mdifferentiableAt (by simp)),
    VectorField.mlieBracket_swap_apply, nativeTubeConeVectorField_longitude_angular K nu hp,
    neg_zero, map_zero, sub_zero]

/-- Exact longitude-radial native exterior row; zero mixed bracket is proved geometrically. -/
theorem nativeSmoothD1_tube_longitude_radial (K : Representative) (nu : ℝ)
    (cov : CovariantDerivative (𝓡 3) V (Bundle.Trivial (Complement K) V))
    (α : ConeSmoothOneForm K V) {p : Complement K} (hp : p ∈ puncturedTube K) :
    nativeSmoothD1 cov α p (nativeTubeConeVectorField K nu 0 p) (nativeTubeConeVectorField K nu 1 p) =
      cov (fun q => α q (nativeTubeConeVectorField K nu 1 q)) p (nativeTubeConeVectorField K nu 0 p) -
      cov (fun q => α q (nativeTubeConeVectorField K nu 0 q)) p (nativeTubeConeVectorField K nu 1 p) := by
  rw [nativeSmoothD1_apply, nativeCovariantExteriorDerivative_apply _ _ _
    ((nativeTubeConeVectorField_contMDiffAt K nu hp 0).mdifferentiableAt (by simp))
    ((nativeTubeConeVectorField_contMDiffAt K nu hp 1).mdifferentiableAt (by simp)),
    nativeTubeConeVectorField_longitude_radial K nu hp, map_zero, sub_zero]

end KnotHolonomy.Dots.Development.SphereIntegration
