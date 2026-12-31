import KnotHolonomy.Handoff20261011.IntegralHurewiczSphere2
import KnotHolonomy.Handoff20261011.IntegralHurewiczCircle

/-!
# Explicit north-pole and positive-equator coordinates on the original sphere

The pole is the literal third coordinate vector. The orthogonal plane uses
the first and second coordinate vectors in that order. The actual positive
complex-circle loop, transported by this explicit real linear isometry, fixes
the sign in the original singular excision computation. No orthonormal basis,
generator, rank computation, or desired Gauss value is supplied as an input.

This removes the arbitrary-pole choice from a new coordinate map. Its comparison
with the global outward fundamental class and the actual numerical linking
calculation is retained as a separate obligation.
-/
noncomputable section
open CategoryTheory ContinuousMap Metric Module Set
open scoped Topology InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
open DifferentialGeometry.Topology
open IntegralSingularLoopClass IntegralHurewiczCircle
open TargetLinkingGaussMap (E3 Sphere2)
open KnotHolonomy.Topology.CircleFundamentalGroup (positiveLoop)

/-- The literal north pole e₂ in the original Euclidean Gauss target. -/
def standardNorthPoleZ : Sphere2 :=
  ⟨EuclideanSpace.basisFun (Fin 3) ℝ 2, by
    simp only [mem_sphere_zero_iff_norm, OrthonormalBasis.norm_eq_one]⟩

/-- The exact hyperplane appearing in the original north/south excision map. -/
abbrev NorthEquatorPlaneZ : Submodule ℝ E3 :=
  (ℝ ∙ ((-standardNorthPoleZ : Sphere2) : E3))ᗮ

/-- Membership is exactly vanishing of the original third coordinate. -/
theorem northEquatorPlane_mem_iff (x : E3) : x ∈ NorthEquatorPlaneZ ↔ x 2 = 0 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  change inner ℝ (-(EuclideanSpace.basisFun (Fin 3) ℝ 2)) x = 0 ↔ x 2 = 0
  rw [inner_neg_left, EuclideanSpace.basisFun_inner, neg_eq_zero]

/-- The literal e₀ and e₁ vectors, as members of that same native hyperplane. -/
def northEquatorVectorZ (i : Fin 2) : NorthEquatorPlaneZ :=
  ⟨EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc,
    (northEquatorPlane_mem_iff _).mpr (by
      fin_cases i <;> simp [EuclideanSpace.basisFun_apply])⟩

theorem northEquatorVectorZ_orthonormal : Orthonormal ℝ northEquatorVectorZ := by
  rw [orthonormal_iff_ite]
  intro i j
  change inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i.castSucc)
    (EuclideanSpace.basisFun (Fin 3) ℝ j.castSucc) = if i = j then 1 else 0
  rw [EuclideanSpace.basisFun_inner]
  fin_cases i <;> fin_cases j <;>
    simp [EuclideanSpace.basisFun_apply]

/-- Every actual plane vector is its literal first/second-coordinate linear combination. -/
theorem northEquatorVectorZ_decomposition (x : NorthEquatorPlaneZ) :
    x = (x : E3) 0 • northEquatorVectorZ 0 + (x : E3) 1 • northEquatorVectorZ 1 := by
  have hx := (northEquatorPlane_mem_iff (x : E3)).mp x.property
  apply Subtype.ext
  ext j
  fin_cases j <;>
    simp [northEquatorVectorZ, EuclideanSpace.basisFun_apply, hx]

theorem northEquatorVectorZ_spans :
    ⊤ ≤ Submodule.span ℝ (range northEquatorVectorZ) := by
  intro x _
  rw [northEquatorVectorZ_decomposition x]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- Actual orthonormal basis in the fixed positive equatorial coordinate order. -/
def northEquatorOrthonormalBasisZ : OrthonormalBasis (Fin 2) ℝ NorthEquatorPlaneZ :=
  OrthonormalBasis.mk northEquatorVectorZ_orthonormal northEquatorVectorZ_spans

@[simp] theorem northEquatorOrthonormalBasisZ_apply (i : Fin 2) :
    northEquatorOrthonormalBasisZ i = northEquatorVectorZ i :=
  congrFun (OrthonormalBasis.coe_mk northEquatorVectorZ_orthonormal northEquatorVectorZ_spans) i

/-- The actual complex-coordinate isometry sends 1 to e₀ and I to e₁. -/
def complexNorthEquatorIsometryZ : ℂ ≃ₗᵢ[ℝ] NorthEquatorPlaneZ :=
  Complex.isometryOfOrthonormal northEquatorOrthonormalBasisZ

theorem complexNorthEquatorIsometryZ_coordinates (z : ℂ) (i : Fin 3) :
    ((complexNorthEquatorIsometryZ z : NorthEquatorPlaneZ) : E3) i =
      ![z.re, z.im, 0] i := by
  rw [complexNorthEquatorIsometryZ, Complex.isometryOfOrthonormal_apply,
    northEquatorOrthonormalBasisZ_apply, northEquatorOrthonormalBasisZ_apply]
  fin_cases i <;>
    simp [northEquatorVectorZ, EuclideanSpace.basisFun_apply]

/-- The actual unit-circle restriction, on the exact sphere used by the excision map. -/
def northEquatorCircleHomeomorphZ : Circle ≃ₜ sphere (0 : NorthEquatorPlaneZ) 1 :=
  complexNorthEquatorIsometryZ.toHomeomorph.subtype (fun z => by
    change z ∈ sphere (0 : ℂ) 1 ↔ complexNorthEquatorIsometryZ z ∈
      sphere (0 : NorthEquatorPlaneZ) 1
    simp only [mem_sphere_zero_iff_norm, complexNorthEquatorIsometryZ.norm_map])

/-- Every actual equatorial circle point retains its literal real/imaginary coordinates. -/
theorem northEquatorCircleHomeomorphZ_coordinates (z : Circle) (i : Fin 3) :
    (((northEquatorCircleHomeomorphZ z : sphere (0 : NorthEquatorPlaneZ) 1) :
      NorthEquatorPlaneZ) : E3) i = ![(z : ℂ).re, (z : ℂ).im, 0] i :=
  complexNorthEquatorIsometryZ_coordinates (z : ℂ) i

/-- Native singular H2 coordinates fixed by the exact pole and exact positive equatorial loop. -/
def sphere2EquatorCoordinatesZ : HnZ 2 Sphere2 ≃ₗ[ℤ] ℤ :=
  (integralSphereHomologyShiftEquiv 0 standardNorthPoleZ).trans
    ((homotopyEquivHnZLinearEquiv 1 northEquatorCircleHomeomorphZ.symm.toHomotopyEquiv).trans
      circleH1CoordinatesZ)

/-- A produced integral generator with that literal equatorial normalization. -/
def sphere2EquatorGeneratorZ : HnZ 2 Sphere2 := sphere2EquatorCoordinatesZ.symm 1

@[simp] theorem sphere2EquatorCoordinatesZ_generator :
    sphere2EquatorCoordinatesZ sphere2EquatorGeneratorZ = 1 :=
  sphere2EquatorCoordinatesZ.apply_symm_apply 1

/-- The original excision boundary, in the literal coordinate-plane circle, is the positive loop. -/
theorem sphere2EquatorGeneratorZ_boundary :
    homotopyEquivHnZLinearEquiv 1 northEquatorCircleHomeomorphZ.symm.toHomotopyEquiv
      (integralSphereHomologyShiftEquiv 0 standardNorthPoleZ sphere2EquatorGeneratorZ) =
        loopClassZ positiveLoop := by
  apply circleH1CoordinatesZ.injective
  change sphere2EquatorCoordinatesZ sphere2EquatorGeneratorZ =
    circleH1CoordinatesZ (loopClassZ positiveLoop)
  rw [sphere2EquatorCoordinatesZ_generator, circleH1CoordinatesZ_positive]

theorem sphere2EquatorGeneratorZ_spans (h : HnZ 2 Sphere2) :
    sphere2EquatorCoordinatesZ h • sphere2EquatorGeneratorZ = h := by
  apply sphere2EquatorCoordinatesZ.injective
  rw [map_zsmul, sphere2EquatorCoordinatesZ_generator]
  exact mul_one _

/-- These are actual complete native coordinates, with no generator premise. -/
theorem sphere2EquatorGeneratorZ_multiples_bijective :
    Function.Bijective (fun n : ℤ => n • sphere2EquatorGeneratorZ) := by
  constructor
  · intro n k hnk
    have h := congrArg sphere2EquatorCoordinatesZ hnk
    rw [map_zsmul, map_zsmul, sphere2EquatorCoordinatesZ_generator] at h
    change n * 1 = k * 1 at h
    simpa only [mul_one] using h
  · intro h
    exact ⟨sphere2EquatorCoordinatesZ h, sphere2EquatorGeneratorZ_spans h⟩

end KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
