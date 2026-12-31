import KnotHolonomy.Dots.Development.SphereIntegration.AmbientGramDeterminant
import KnotHolonomy.Dots.Development.SphereIntegration.TubeConeJacobian
import KnotHolonomy.Dots.Development.SphereIntegration.TubeProductConeMetric

/-! Actual angular/Cartesian source tangent basis and its round Gram
determinant. The actual ambient Jacobian is linked to the induced metric. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff Matrix

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Dots.Development.SingularAnalysis

local instance : Fact (finrank ℝ E4 = 3 + 1) := ⟨by simp [E4]⟩

/-- Every genuine sphere-inclusion tangent is orthogonal to the actual outward point. -/
theorem sphereAmbientTangent_inner_position (p : S3) (u : TangentSpace (𝓡 3) p) :
    ⟪(p : E4), sphereAmbientTangent p u⟫_ℝ = 0 := by
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
  rw [← range_mvfderiv_subtypeVal (n := 3) p]
  exact ⟨u, rfl⟩

/-- Source basis retains the literal angular derivative and Cartesian normal coordinates. -/
def tubeSourceBasis (x : Source) : Fin 3 → TangentSpace sourceModel x :=
  ![(DiagramReparametrization.angularDirection x.1, 0),
    (0, EuclideanSpace.single 0 1), (0, EuclideanSpace.single 1 1)]

theorem tubeSourceBasis_ambient (K : Representative) (x : Source) (i : Fin 3) :
    mvfderiv sourceModel (ambientTube K) x (tubeSourceBasis x i) =
      tubeOrientedVectors K x.1 x.2 (tubeAngularTangent K x) i.succ := by
  fin_cases i
  · change mvfderiv sourceModel (ambientTube K) x
      (DiagramReparametrization.angularDirection x.1, 0) = tubeAngularTangent K x
    simpa only [one_smul, map_zero, add_zero] using ambientTube_mvfderiv_angular K x 1 0
  · change mvfderiv sourceModel (ambientTube K) x (0, EuclideanSpace.single 0 1) =
      tubeFiberDerivative K x.1 x.2 (EuclideanSpace.single 0 1)
    simpa only [zero_smul, zero_add] using ambientTube_mvfderiv_angular K x 0 (EuclideanSpace.single 0 1)
  · change mvfderiv sourceModel (ambientTube K) x (0, EuclideanSpace.single 1 1) =
      tubeFiberDerivative K x.1 x.2 (EuclideanSpace.single 1 1)
    simpa only [zero_smul, zero_add] using ambientTube_mvfderiv_angular K x 0 (EuclideanSpace.single 1 1)

/-- Literal pullback of the genuine round pairing to the actual source basis. -/
def tubeRoundSourceGram (K : Representative) (x : Source) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => sphereRoundInner (tubeMap K x)
    (mfderiv sourceModel (𝓡 3) (tubeMap K) x (tubeSourceBasis x i))
    (mfderiv sourceModel (𝓡 3) (tubeMap K) x (tubeSourceBasis x j))

theorem tubeRoundSourceGram_eq_ambient (K : Representative) (x : Source) :
    tubeRoundSourceGram K x =
      ambientTangentGram (tubeOrientedVectors K x.1 x.2 (tubeAngularTangent K x)) := by
  ext i j
  rw [tubeRoundSourceGram, sphereRoundInner_tubeMap, tubeSourceBasis_ambient, tubeSourceBasis_ambient]
  rfl

/-- Exact relation between the true round source metric and the already proved
native Cartesian Jacobian, with no determinant or metric certificate assumption. -/
theorem tubeRoundSourceGram_det (K : Representative) (x : Source) :
    (tubeRoundSourceGram K x).det = tubeCartesianJacobian K x ^ 2 := by
  have hunit : ⟪tubeOrientedVectors K x.1 x.2 (tubeAngularTangent K x) 0,
      tubeOrientedVectors K x.1 x.2 (tubeAngularTangent K x) 0⟫_ℝ = 1 := by
    change ⟪ambientTube K x, ambientTube K x⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq, ambientTube_norm, one_pow]
  have horth (i : Fin 3) : ⟪tubeOrientedVectors K x.1 x.2 (tubeAngularTangent K x) 0,
      tubeOrientedVectors K x.1 x.2 (tubeAngularTangent K x) i.succ⟫_ℝ = 0 := by
    change ⟪ambientTube K x, tubeOrientedVectors K x.1 x.2 (tubeAngularTangent K x) i.succ⟫_ℝ = 0
    rw [← tubeSourceBasis_ambient, ← sphereAmbientTangent_tubeMap]
    exact sphereAmbientTangent_inner_position (tubeMap K x) _
  rw [tubeRoundSourceGram_eq_ambient, ← ambientRows_det_sq_eq_tangentGram _ hunit horth,
    tubeCartesianJacobian, sq_abs]

end KnotHolonomy.Dots.Development.SphereIntegration
