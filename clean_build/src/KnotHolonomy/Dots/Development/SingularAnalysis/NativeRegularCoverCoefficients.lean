import KnotHolonomy.Dots.Development.SingularAnalysis.ExtendedColorGauge
import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverColorDescent
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeSmoothCore
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeCartesianPhysicalNorm
import KnotHolonomy.Dots.Development.SphereIntegration.ConeHessianGreen
import KnotHolonomy.Dots.Development.SphereIntegration.ComplementTubeBall

/-! Literal full 0+1 coefficients on the genuine regular cover, followed by the
actual integer killing gauge. All norms are the existing physical Hilbert norms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open SphereIntegration ReferenceConnection SU2HilbertTrace SU2OneForm CompatibleCover

/-- The literal pullback covector coefficients in the positive true-speed Cartesian frame. -/
def coveredExtendedCoefficients (K : Representative) (n : ℕ) (u : NativeField K)
    (x : nativeTubeSourceOpen K) : RealForm :=
  WithLp.toLp 2 (nativeTubeCoveredPairCoefficients K n x (u (nativeTubeCoveredParam K n x)))

/-- The compatible full-SU2 killing gauge acts on each of those actual four coefficients. -/
def regularCoverCoefficients (K : Representative) (n ell : ℕ) (u : NativeField K)
    (x : nativeTubeSourceOpen K) : RealForm :=
  extendedGauge (killingGauge ell x.1.2) (coveredExtendedCoefficients K n u x)

/-- Pointwise physical norm equality includes genuine covector pullback, frame rotation,
and the full-SU2 action; it does not use a product norm. -/
theorem regularCoverCoefficients_norm (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (u : NativeField K) (x : nativeTubeSourceOpen K)
    (hx : ‖x.1.2‖ ≤ innerRadius K) :
    ‖regularCoverCoefficients K n ell u x‖ =
      ‖fieldCoordinates K (n : ℝ) z₀ u (nativeTubeCoveredParam K n x)‖ := by
  rw [regularCoverCoefficients, extendedGauge_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [coveredExtendedCoefficients, PiLp.norm_sq_eq_of_L2]
  change (∑ i : Fin 4, ‖nativeTubeCoveredPairCoefficients K n x (u (nativeTubeCoveredParam K n x)) i‖^2) = _
  rw [nativeTubeCoveredPairCoefficients_norm_sq K hn z₀ x hx]
  rw [fieldCoordinates, fiberCoordinates_norm_sq K (by exact_mod_cast hn)]
  rw [extendedInner, nativeConeOneFormInner_eq_coloredCometric K (by exact_mod_cast hn),
    real_inner_self_eq_norm_sq]

/-- A genuine punctured source point above every actual point in the native tube. -/
def nativeRegularCoverSection (K : Representative) (n : ℕ) (p : Complement K)
    (hp : p ∈ puncturedTube K) : nativeTubeSourceOpen K :=
  ⟨((tubeInverse K p).1, coverSection n (tubeInverse K p).2), by
    constructor
    · change ‖coverSection n (tubeInverse K p).2‖ < tubeRadius K
      rw [coverSection_norm]
      exact tubeInverse_mem_domain K hp
    · intro he
      change coverSection n (tubeInverse K p).2 = 0 at he
      have hnorm := coverSection_norm n (tubeInverse K p).2
      rw [he, norm_zero] at hnorm
      exact tubeInverse_normal_ne_zero K hp (norm_eq_zero.mp hnorm.symm)⟩

/-- This selector is a literal right inverse; no global smoothness of the selector is claimed. -/
theorem nativeRegularCoverSection_covers (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (p : Complement K) (hp : p ∈ puncturedTube K) :
    nativeTubeCoveredParam K n (nativeRegularCoverSection K n p hp) = p := by
  have hs : nativeTubeSourceCover K n (nativeRegularCoverSection K n p hp) =
      nativeTubeSourceOfPoint K p hp := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact coverSection_covers hn _
  change nativeTubeParam K (nativeTubeSourceCover K n (nativeRegularCoverSection K n p hp)) = p
  rw [hs, nativeTubeParam_sourceOfPoint]

theorem nativeRegularCoverSection_norm (K : Representative) (n : ℕ)
    (p : Complement K) (hp : p ∈ puncturedTube K) :
    ‖(nativeRegularCoverSection K n p hp).1.2‖ = ‖(tubeInverse K p).2‖ :=
  coverSection_norm n _

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
