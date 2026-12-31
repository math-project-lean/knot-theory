import KnotHolonomy.Handoff20261011.IntegralHurewiczSphereChartCoherence
import KnotHolonomy.Handoff20261011.IntegralHurewiczSphereLocalization
import KnotHolonomy.Handoff20261011.IntegralHurewiczSphereSigns

/-!
# The actual orientation-preserving half-turn of the original sphere

The literal map `(x,y,z) ↦ (x,-y,-z)` is a real linear isometry with
determinant one. Its original sphere restriction preserves every native
integral H2 class by the already proved determinant-sign action. Naturality
uses the original absolute-to-relative map and the original point complement.
-/
noncomputable section
open CategoryTheory ContinuousMap Metric Set Module
open scoped Topology InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.Handoff20261011.IntegralHurewiczSphereHalfTurn
open DifferentialGeometry.Topology
open IntegralSingularLoopClass IntegralHurewiczSphereEquator
open IntegralHurewiczSphereSigns IntegralHurewiczSphereLocalization
open TargetLinkingGaussMap (E3 Sphere2)

/-- The exact half-turn around the original first Euclidean axis. -/
def halfTurnE3Z : E3 ≃ₗᵢ[ℝ] E3 where
  toFun z := WithLp.toLp 2 ![z 0, -z 1, -z 2]
  invFun z := WithLp.toLp 2 ![z 0, -z 1, -z 2]
  left_inv z := by ext j; fin_cases j <;> simp
  right_inv z := by ext j; fin_cases j <;> simp
  map_add' z w := by ext j; fin_cases j <;> simp [add_comm]
  map_smul' c z := by ext j; fin_cases j <;> simp
  norm_map' z := by
    change ‖(WithLp.toLp 2 ![z 0, -z 1, -z 2] : E3)‖ = ‖z‖
    have hs : ‖(WithLp.toLp 2 ![z 0, -z 1, -z 2] : E3)‖ ^ 2 = ‖z‖ ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![z 0, -z 1, -z 2] : E3), norm_nonneg z]

@[simp] theorem halfTurnE3Z_zero (z : E3) : halfTurnE3Z z 0 = z 0 := rfl
@[simp] theorem halfTurnE3Z_one (z : E3) : halfTurnE3Z z 1 = -z 1 := rfl
@[simp] theorem halfTurnE3Z_two (z : E3) : halfTurnE3Z z 2 = -z 2 := rfl

@[simp] theorem halfTurnE3Z_involutive (z : E3) : halfTurnE3Z (halfTurnE3Z z) = z := by
  ext j
  fin_cases j <;> simp

/-- The matrix is in the unchanged literal `e0,e1,e2` coordinate order. -/
theorem halfTurnE3Z_matrix :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      halfTurnE3Z.toContinuousLinearEquiv.toLinearMap =
      ![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]] := by
  ext i j
  simp only [LinearMap.toMatrix_apply]
  change (halfTurnE3Z (EuclideanSpace.basisFun (Fin 3) ℝ j)) i = _
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.basisFun_apply]

/-- This actual ambient isometry preserves the fixed Euclidean orientation. -/
theorem halfTurnE3Z_det :
    LinearMap.det halfTurnE3Z.toContinuousLinearEquiv.toLinearMap = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    halfTurnE3Z_matrix, Matrix.det_fin_three]
  norm_num

/-- The actual restriction to the same original metric unit sphere. -/
def sphereHalfTurnZ : Sphere2 ≃ₜ Sphere2 :=
  halfTurnE3Z.toHomeomorph.subtype (fun x => by
    change (x ∈ sphere (0 : E3) 1) ↔ halfTurnE3Z x ∈ sphere (0 : E3) 1
    simp only [mem_sphere, dist_zero_right, halfTurnE3Z.norm_map])

@[simp] theorem sphereHalfTurnZ_coe (x : Sphere2) :
    (sphereHalfTurnZ x : E3) = halfTurnE3Z (x : E3) := rfl

theorem sphereHalfTurnZ_eq_unitSphereMap :
    toContinuousMap sphereHalfTurnZ = unitSphereMap halfTurnE3Z := rfl

@[simp] theorem sphereHalfTurnZ_involutive (x : Sphere2) :
    sphereHalfTurnZ (sphereHalfTurnZ x) = x := by
  apply Subtype.ext
  exact halfTurnE3Z_involutive (x : E3)

@[simp] theorem sphereHalfTurnZ_north :
    sphereHalfTurnZ standardNorthPoleZ = -standardNorthPoleZ := by
  apply Subtype.ext
  ext j
  fin_cases j <;> simp [standardNorthPoleZ, EuclideanSpace.basisFun_apply]

@[simp] theorem sphereHalfTurnZ_south :
    sphereHalfTurnZ (-standardNorthPoleZ) = standardNorthPoleZ := by
  rw [← sphereHalfTurnZ_north, sphereHalfTurnZ_involutive]

/-- The native integral H2 action fixes every original class, without choosing a generator. -/
theorem sphereHalfTurnZ_H2 (h : HnZ 2 Sphere2) :
    integralSingularHomologyMap 2 (toContinuousMap sphereHalfTurnZ) h = h := by
  have ha := unitSphereMap_homology_sign 2 (by decide) (by simp) halfTurnE3Z h
  have hs : (SignType.sign
      (LinearMap.det halfTurnE3Z.toContinuousLinearEquiv.toLinearMap) : ℤ) = 1 := by
    rw [halfTurnE3Z_det]
    norm_num
  rw [hs, one_smul] at ha
  exact ha

/-- The one previously constructed equatorial class is therefore unchanged. -/
theorem sphereHalfTurnZ_generator :
    integralSingularHomologyMap 2 (toContinuousMap sphereHalfTurnZ)
      sphere2EquatorGeneratorZ = sphere2EquatorGeneratorZ :=
  sphereHalfTurnZ_H2 sphere2EquatorGeneratorZ

/-- The literal point-complement map of this same sphere homeomorphism. -/
theorem sphereHalfTurnZ_mapsTo_pointComplement (x : Sphere2) :
    MapsTo sphereHalfTurnZ ({x}ᶜ : Set Sphere2) ({sphereHalfTurnZ x}ᶜ : Set Sphere2) :=
  fun _ hz he => hz (sphereHalfTurnZ.injective he)

/-- Native localization of the same global class commutes with the actual half-turn. -/
theorem sphereHalfTurnZ_pointClass (x : Sphere2) :
    integralRelativeHomologyMap 2 (toContinuousMap sphereHalfTurnZ)
      (sphereHalfTurnZ_mapsTo_pointComplement x) (spherePointClassZ x) =
      spherePointClassZ (sphereHalfTurnZ x) := by
  have h := LinearMap.congr_fun
    (integralAbsoluteToRelative_natural 2 (toContinuousMap sphereHalfTurnZ)
      (sphereHalfTurnZ_mapsTo_pointComplement x)) sphere2EquatorGeneratorZ
  rw [LinearMap.comp_apply, LinearMap.comp_apply, sphereHalfTurnZ_generator] at h
  exact h.symm

end KnotHolonomy.Handoff20261011.IntegralHurewiczSphereHalfTurn
