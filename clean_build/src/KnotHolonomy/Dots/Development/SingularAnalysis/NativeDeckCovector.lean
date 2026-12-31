import KnotHolonomy.Dots.Development.SingularAnalysis.NativeDeckFrame

/-! Actual native covector deck naturality and all three Cartesian coefficient laws. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection CompatibleCover
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Genuine native cotangent pullback naturality under the actual deck differential. -/
theorem nativeTubeCoveredOneForm_deck (K : Representative) (n : ℕ) (c : Circle) (hc : c^n=1)
    (alpha : (p : Complement K) → TangentSpace (𝓡 3) p →L[ℝ] V)
    (x : nativeTubeSourceOpen K) (v : TangentSpace sourceModel x) :
    nativeTubeCoveredOneForm K n alpha (nativeDeckRotation K c x)
      (mfderiv sourceModel sourceModel (nativeDeckRotation K c) x v) =
      nativeTubeCoveredOneForm K n alpha x v := by
  change alpha (nativeTubeCoveredParam K n (nativeDeckRotation K c x))
    (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) (nativeDeckRotation K c x)
      (mfderiv sourceModel sourceModel (nativeDeckRotation K c) x v)) = _
  rw [nativeTubeCoveredParam_mfderiv_deck K n c hc x v, nativeTubeCoveredParam_deck K n c hc x]
  rfl

/-- The actual true-speed longitudinal covector coefficient is invariant. -/
theorem nativeCartesianCoefficient_deck_longitude (K : Representative) (n : ℕ)
    (c : Circle) (hc : c^n=1)
    (alpha : (p : Complement K) → TangentSpace (𝓡 3) p →L[ℝ] V) (x : nativeTubeSourceOpen K) :
    nativeTubeCoveredCartesianCoefficient K n alpha 0 (nativeDeckRotation K c x) =
      nativeTubeCoveredCartesianCoefficient K n alpha 0 x := by
  have h := nativeTubeCoveredOneForm_deck K n c hc alpha x (nativeTubeCartesianFrame K x 0)
  rwa [nativeDeckRotation_longitude] at h

/-- Both actual normal coefficients satisfy the full covector rotation law. -/
theorem nativeCartesianCoefficient_deck_normals (K : Representative) (n : ℕ)
    (c : Circle) (hc : c^n=1)
    (alpha : (p : Complement K) → TangentSpace (𝓡 3) p →L[ℝ] V) (x : nativeTubeSourceOpen K) :
    nativeTubeCoveredCartesianCoefficient K n alpha 1 (nativeDeckRotation K c x) =
      (c : ℂ).re • nativeTubeCoveredCartesianCoefficient K n alpha 1 x -
        (c : ℂ).im • nativeTubeCoveredCartesianCoefficient K n alpha 2 x ∧
    nativeTubeCoveredCartesianCoefficient K n alpha 2 (nativeDeckRotation K c x) =
      (c : ℂ).im • nativeTubeCoveredCartesianCoefficient K n alpha 1 x +
        (c : ℂ).re • nativeTubeCoveredCartesianCoefficient K n alpha 2 x := by
  have h1 := nativeTubeCoveredOneForm_deck K n c hc alpha x (nativeTubeCartesianFrame K x 1)
  have h2 := nativeTubeCoveredOneForm_deck K n c hc alpha x (nativeTubeCartesianFrame K x 2)
  rw [nativeDeckRotation_normal_one, map_add, map_smul, map_smul] at h1
  rw [nativeDeckRotation_normal_two, map_add, map_smul, map_smul] at h2
  have hsq : (c : ℂ).re^2 + (c : ℂ).im^2 = 1 := by
    have h : Complex.normSq (c : ℂ) = 1 := by simp
    simpa only [Complex.normSq_apply, ← pow_two] using h
  let a := nativeTubeCoveredCartesianCoefficient K n alpha 1 (nativeDeckRotation K c x)
  let b := nativeTubeCoveredCartesianCoefficient K n alpha 2 (nativeDeckRotation K c x)
  change (c : ℂ).re • a + (c : ℂ).im • b = nativeTubeCoveredCartesianCoefficient K n alpha 1 x at h1
  change -(c : ℂ).im • a + (c : ℂ).re • b = nativeTubeCoveredCartesianCoefficient K n alpha 2 x at h2
  constructor
  · calc
      a = ((c : ℂ).re^2 + (c : ℂ).im^2) • a := by rw [hsq,one_smul]
      _ = (c : ℂ).re • ((c : ℂ).re • a + (c : ℂ).im • b) -
          (c : ℂ).im • (-(c : ℂ).im • a + (c : ℂ).re • b) := by module
      _ = _ := by rw [h1,h2]
  · calc
      b = ((c : ℂ).re^2 + (c : ℂ).im^2) • b := by rw [hsq,one_smul]
      _ = (c : ℂ).im • ((c : ℂ).re • a + (c : ℂ).im • b) +
          (c : ℂ).re • (-(c : ℂ).im • a + (c : ℂ).re • b) := by module
      _ = _ := by rw [h1,h2]

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
