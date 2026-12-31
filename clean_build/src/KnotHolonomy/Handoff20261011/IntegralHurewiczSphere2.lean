import KnotHolonomy.Handoff20261011.IntegralTorusGaussCycle
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereTopHomology

/-!
# Actual integral H₂ of the actual Gauss target sphere

The existing excision computation supplies integer coordinates on the unchanged
`ULift ℤ` singular homology of the exact Euclidean unit sphere used by the actual
Gauss maps. Its inverse at `1` is a constructed primitive generator. The four
actual Gauss images therefore have actual integer coordinates.

The excision computation chooses poles; its generator has not been calibrated
against the intended boundary orientation of Euclidean three-space. The fixed
torus `B - A` class has not yet been proved to be the oriented primitive torus
class. Accordingly, these integers are not claimed to be signed linking numbers,
and no written Seifert-matrix entry is assigned to them here.
-/
noncomputable section
open CategoryTheory
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace KnotHolonomy.Handoff20261011.IntegralHurewiczSphere2
open IntegralSingularLoopClass IntegralTorusGaussCycle
open TargetLinkingGaussMap (E3 Sphere2 Torus)

/-- The actual excision computation on the exact unit sphere of the actual Gauss maps. -/
def sphere2H2CoordinatesZ : HnZ 2 Sphere2 ≃ₗ[ℤ] ℤ := by
  change DifferentialGeometry.Topology.integralSingularHomology 2
    (Metric.sphere (0 : E3) 1) ≃ₗ[ℤ] ℤ
  exact DifferentialGeometry.Topology.integralSphereTopHomologyEquiv 1 E3 (by simp)

/-- A primitive actual sphere class constructed from proved singular-homology coordinates.
Its relation to the required boundary orientation is a separate calibration. -/
def sphere2GeneratorZ : HnZ 2 Sphere2 := sphere2H2CoordinatesZ.symm 1

@[simp] theorem sphere2H2CoordinatesZ_generator :
    sphere2H2CoordinatesZ sphere2GeneratorZ = 1 :=
  sphere2H2CoordinatesZ.apply_symm_apply 1

/-- Every actual integral two-class is its actual integer coordinate times the constructed generator. -/
theorem sphere2Class_eq_coordinate_smul (h : HnZ 2 Sphere2) :
    h = sphere2H2CoordinatesZ h • sphere2GeneratorZ := by
  apply sphere2H2CoordinatesZ.injective
  rw [map_zsmul, sphere2H2CoordinatesZ_generator]
  change sphere2H2CoordinatesZ h = sphere2H2CoordinatesZ h * 1
  exact (mul_one _).symm

@[simp] theorem sphere2H2CoordinatesZ_smul_generator (n : ℤ) :
    sphere2H2CoordinatesZ (n • sphere2GeneratorZ) = n := by
  rw [map_zsmul, sphere2H2CoordinatesZ_generator]
  exact mul_one n

/-- Literal integer multiples of the constructed sphere class exhaust H₂ uniquely. -/
theorem sphere2GeneratorZ_multiples_bijective :
    Function.Bijective (fun n : ℤ => n • sphere2GeneratorZ) := by
  constructor
  · intro n k h
    have hc := congrArg sphere2H2CoordinatesZ h
    simpa only [sphere2H2CoordinatesZ_smul_generator] using hc
  · intro h
    exact ⟨sphere2H2CoordinatesZ h, (sphere2Class_eq_coordinate_smul h).symm⟩

theorem sphere2GeneratorZ_ne_zero : sphere2GeneratorZ ≠ 0 := by
  intro h
  have hc := congrArg sphere2H2CoordinatesZ h
  simp only [sphere2H2CoordinatesZ_generator, map_zero, one_ne_zero] at hc

/-- Every integral divisor of the constructed actual sphere class is a unit. -/
theorem sphere2GeneratorZ_primitive (n : ℤ) (h : HnZ 2 Sphere2)
    (he : n • h = sphere2GeneratorZ) : IsUnit n := by
  have hc := congrArg sphere2H2CoordinatesZ he
  rw [map_zsmul, sphere2H2CoordinatesZ_generator] at hc
  change n * sphere2H2CoordinatesZ h = 1 at hc
  exact isUnit_iff_exists_inv.mpr ⟨sphere2H2CoordinatesZ h, hc⟩

/-- The integer coordinate of the actual image of the fixed literal torus cycle.
No oriented degree or linking normalization is asserted. -/
def torusGaussCoordinateZ (f : C(Torus, Sphere2)) : ℤ :=
  sphere2H2CoordinatesZ (mappedTorus2ClassZ f)

theorem mappedTorus2ClassZ_eq_coordinate (f : C(Torus, Sphere2)) :
    mappedTorus2ClassZ f = torusGaussCoordinateZ f • sphere2GeneratorZ :=
  sphere2Class_eq_coordinate_smul _

/-- Actual homotopy invariance uses the original maps and the fixed `B - A` torus cycle. -/
theorem torusGaussCoordinateZ_homotopic {f g : C(Torus, Sphere2)} (h : f.Homotopic g) :
    torusGaussCoordinateZ f = torusGaussCoordinateZ g := by
  unfold torusGaussCoordinateZ
  rw [← torus2ClassZ_naturality f, ← torus2ClassZ_naturality g,
    Hn_map_eq_of_homotopic 2 h]

/-- The actual target's four integer coordinates, before any orientation or numerical calibration. -/
def actualGauss2CoordinateZ (m : ℕ) (hm : 0 < m) (i j : Fin 2) : ℤ :=
  torusGaussCoordinateZ (TargetLinkingGaussMap.canonicalActualTargetGaussMaps m hm i j)

theorem actualGauss2CoordinateZ_eq_actualClass (m : ℕ) (hm : 0 < m) (i j : Fin 2) :
    actualGauss2CoordinateZ m hm i j = sphere2H2CoordinatesZ (actualGauss2ClassZ m hm i j) := rfl

/-- The same actual Gauss image, with its complete original geometry, has the computed integer coordinate. -/
theorem actualGauss2ClassZ_eq_coordinate (m : ℕ) (hm : 0 < m) (i j : Fin 2) :
    actualGauss2ClassZ m hm i j = actualGauss2CoordinateZ m hm i j • sphere2GeneratorZ :=
  sphere2Class_eq_coordinate_smul _

/-- Exact agreement with the actual homology pushforward of the fixed original torus class. -/
theorem actualGauss2CoordinateZ_eq_pushforward (m : ℕ) (hm : 0 < m) (i j : Fin 2) :
    actualGauss2CoordinateZ m hm i j = sphere2H2CoordinatesZ
      (((HnFunctorZ 2).map (TopCat.ofHom
        (TargetLinkingGaussMap.canonicalActualTargetGaussMaps m hm i j))).hom torus2ClassZ) := by
  rw [actualGauss2CoordinateZ_eq_actualClass, actualGauss2ClassZ_eq_pushforward]

theorem actualGauss2CoordinateZ_eq_zero_iff (m : ℕ) (hm : 0 < m) (i j : Fin 2) :
    actualGauss2CoordinateZ m hm i j = 0 ↔ actualGauss2ClassZ m hm i j = 0 := by
  rw [actualGauss2CoordinateZ_eq_actualClass]
  exact sphere2H2CoordinatesZ.map_eq_zero_iff

end KnotHolonomy.Handoff20261011.IntegralHurewiczSphere2
