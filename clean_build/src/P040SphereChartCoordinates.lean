import P040LinearChartPoint
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 6000
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sphere
open PD04 PD05 DG01 DG01.RationalCap
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Handoff20261011 TargetLinkingGaussMap
open IntegralHurewiczChartCoherence IntegralHurewiczSphereChartCoherence
open IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation IntegralHurewiczSphereOutwardAtlas

lemma nativeChart_physical_global {Y E : Type} [TopologicalSpace Y] [T2Space Y]
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
 (k : ℕ) (e : OpenPartialHomeomorph Y E) (p : Y) (hp : p ∈ e.source)
 (a : integralSingularHomology k Y) :
 physicalChartToZero k e p hp (integralAbsoluteToRelative k ({p}ᶜ) a) =
  chartZeroImageZ k e p hp a := by
 rw [physicalChartToZero_readback]
 unfold chartZeroImageZ chartLocalImageZ shiftZ
 congr 2
 apply ContinuousMap.ext
 intro v
 change v + (0 - e p) = v - e p
 simp [sub_eq_add_neg]

def sphereChartIndex (p : Sphere2) : Bool :=
 Classical.choose (sphere2EquatorGeneratorZ_every_point_outward p)

theorem sphereChart_native_source (p : Sphere2) :
 p ∈ (sphereOutwardAtlasZ (sphereChartIndex p)).source :=
 Classical.choose (Classical.choose_spec (sphere2EquatorGeneratorZ_every_point_outward p))

theorem sphereChart_native_positive (p : Sphere2) :
 chartZeroImageZ 2 (sphereOutwardAtlasZ (sphereChartIndex p)) p (sphereChart_native_source p)
  sphere2EquatorGeneratorZ = northPlanePositiveLocalZ :=
 (Classical.choose_spec (Classical.choose_spec (sphere2EquatorGeneratorZ_every_point_outward p))).1

/-- Fix the original north-plane normed-space instance once. -/
def sphereNorthNormedSpace : NormedSpace ℝ NorthEquatorPlaneZ := inferInstance
attribute [local instance] sphereNorthNormedSpace

/-- One named linear model change, fixing its exact inherited instances. -/
def spherePositiveCoordinates : NorthEquatorPlaneZ ≃L[ℝ] E2 :=
 planeToNorth.symm.toContinuousLinearEquiv

/-- The chosen original outward sphere chart in the same ordered real plane. -/
def spherePositiveChart (p : Sphere2) : OpenPartialHomeomorph Sphere2 E2 :=
 convertChartModel spherePositiveCoordinates (sphereOutwardAtlasZ (sphereChartIndex p))

theorem spherePositiveChart_source (p : Sphere2) : p ∈ (spherePositiveChart p).source :=
 ⟨sphereChart_native_source p,trivial⟩

lemma planeToNorth_literal :
 integralRelativeHomologyMap 2 (planeToNorth.toHomeomorph : C(E2,NorthEquatorPlaneZ)) planeToNorthAvoid
  literalPlaneTwo = northPlanePositiveLocalZ := by
 apply northPlaneLocalCoordinatesZ.injective
 exact literal_plane_cube_positive.trans northPlaneLocalCoordinatesZ_positive.symm

lemma northToPlane_literal :
 integralRelativeHomologyMap 2 (planeToNorth.symm.toHomeomorph : C(NorthEquatorPlaneZ,E2)) northToPlaneAvoid
  northPlanePositiveLocalZ = literalPlaneTwo := by
 let I := integralRelativeHomologyHomeomorphIso 2 planeToNorth.toHomeomorph _ _ planeToNorthAvoid northToPlaneAvoid
 change I.inv.hom northPlanePositiveLocalZ = literalPlaneTwo
 have h : I.hom.hom literalPlaneTwo = northPlanePositiveLocalZ := planeToNorth_literal
 rw [←h]
 exact ConcreteCategory.congr_hom I.hom_inv_id _


#print axioms northToPlane_literal
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040Sphere
