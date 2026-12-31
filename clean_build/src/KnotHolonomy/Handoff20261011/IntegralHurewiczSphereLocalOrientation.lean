import KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeHomeomorphism

/-!
# The original sphere generator in actual local north-pole homology

All relative groups are the original singular point-complement groups. The
actual north/south excision map and the actual south-pole stereographic chart
carry the new global generator to the local plane generator whose boundary is
the literal positive complex circle. The comparison is proved from the original
connecting-map naturality, rather than imposed as an orientation certificate.
-/
noncomputable section
open CategoryTheory ContinuousMap Metric Module Set
open scoped Topology InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.Handoff20261011.IntegralHurewiczSphereLocalOrientation
open DifferentialGeometry.Topology
open IntegralSingularLoopClass IntegralHurewiczCircle IntegralHurewiczSphereEquator
open IntegralTorusGaussCycle
open TargetLinkingGaussMap (E3 Sphere2)

abbrev NorthComplementZ : Set Sphere2 := {standardNorthPoleZ}ᶜ
abbrev SouthComplementZ : Set Sphere2 := {-standardNorthPoleZ}ᶜ
abbrev NorthSouthIntersectionZ : Set SouthComplementZ :=
  subspaceIntersection NorthComplementZ SouthComplementZ

local instance : ContractibleSpace NorthComplementZ := spherePuncture_contractible standardNorthPoleZ
local instance : ContractibleSpace SouthComplementZ := spherePuncture_contractible (-standardNorthPoleZ)

/-- The exact south-pole stereographic chart sends the original double puncture into the punctured plane. -/
theorem northChart_mapsTo :
    MapsTo (spherePunctureHomeomorph (-standardNorthPoleZ)) NorthSouthIntersectionZ
      ({0}ᶜ : Set NorthEquatorPlaneZ) := by
  intro x hx
  exact (sphereDoublePunctureHomeomorph standardNorthPoleZ ⟨x, hx⟩).property

theorem northChart_symm_mapsTo :
    MapsTo (spherePunctureHomeomorph (-standardNorthPoleZ)).symm
      ({0}ᶜ : Set NorthEquatorPlaneZ) NorthSouthIntersectionZ := by
  intro x hx
  exact ((sphereDoublePunctureHomeomorph standardNorthPoleZ).symm ⟨x, hx⟩).property

/-- Native relative homology of the original chart pair, with both pair maps produced. -/
def northRelativeChartZ :
    integralRelativeHomology 2 NorthSouthIntersectionZ ≃ₗ[ℤ]
      integralLocalHomology 2 (0 : NorthEquatorPlaneZ) :=
  (integralRelativeHomologyHomeomorphIso 2
    (spherePunctureHomeomorph (-standardNorthPoleZ)) NorthSouthIntersectionZ
      ({0}ᶜ : Set NorthEquatorPlaneZ) northChart_mapsTo northChart_symm_mapsTo).toLinearEquiv

/-- The actual connecting square uses exactly the original double-puncture homeomorphism. -/
theorem northRelativeChartZ_connecting (c : integralRelativeHomology 2 NorthSouthIntersectionZ) :
    integralRelativeConnecting 1 ({0}ᶜ : Set NorthEquatorPlaneZ) (northRelativeChartZ c) =
      integralSingularHomologyMap 1
        (toContinuousMap (sphereDoublePunctureHomeomorph standardNorthPoleZ))
        (integralRelativeConnecting 1 NorthSouthIntersectionZ c) := by
  have h := LinearMap.congr_fun
    (integralRelativeConnecting_natural 1
      (toContinuousMap (spherePunctureHomeomorph (-standardNorthPoleZ))) northChart_mapsTo) c
  exact h.symm

/-- Actual global-to-local homology at north is the original absolute-to-relative map. -/
def sphereNorthGlobalToLocalZ :
    HnZ 2 Sphere2 ≃ₗ[ℤ] integralLocalHomology 2 standardNorthPoleZ :=
  (integralAbsoluteToRelativeIsoOfContractible 0 NorthComplementZ).toLinearEquiv

theorem sphereNorthGlobalToLocalZ_apply (h : HnZ 2 Sphere2) :
    sphereNorthGlobalToLocalZ h = integralAbsoluteToRelative 2 NorthComplementZ h := rfl

/-- The same local sphere group is carried by the actual excision and chart into the actual local plane. -/
def sphereNorthLocalToPlaneZ :
    integralLocalHomology 2 standardNorthPoleZ ≃ₗ[ℤ]
      integralLocalHomology 2 (0 : NorthEquatorPlaneZ) :=
  (integralRelativeOpenExcisionIso 2 NorthComplementZ SouthComplementZ
    isOpen_compl_singleton isOpen_compl_singleton
    (spherePunctures_cover standardNorthPoleZ)).symm.toLinearEquiv.trans northRelativeChartZ

/-- Local plane coordinates use the original connecting map, radial normalization,
and the literal positive-circle Hurewicz coordinate. -/
def northPlaneLocalCoordinatesZ : integralLocalHomology 2 (0 : NorthEquatorPlaneZ) ≃ₗ[ℤ] ℤ :=
  ((integralRelativeConnectingEquivOfContractible 1 (by decide)
      ({0}ᶜ : Set NorthEquatorPlaneZ)).trans
    (integralPuncturedSpaceSphereHomologyEquiv NorthEquatorPlaneZ 1)).trans
      ((homotopyEquivHnZLinearEquiv 1 northEquatorCircleHomeomorphZ.symm.toHomotopyEquiv).trans
        circleH1CoordinatesZ)

/-- This local class is fixed independently by the exact positive boundary circle. -/
def northPlanePositiveLocalZ : integralLocalHomology 2 (0 : NorthEquatorPlaneZ) :=
  northPlaneLocalCoordinatesZ.symm 1

@[simp] theorem northPlaneLocalCoordinatesZ_positive :
    northPlaneLocalCoordinatesZ northPlanePositiveLocalZ = 1 :=
  northPlaneLocalCoordinatesZ.apply_symm_apply 1

/-- Compatibility is a theorem of the original pair/excision/connecting maps. -/
theorem sphere2EquatorCoordinatesZ_eq_local (h : HnZ 2 Sphere2) :
    sphere2EquatorCoordinatesZ h =
      northPlaneLocalCoordinatesZ (sphereNorthLocalToPlaneZ (sphereNorthGlobalToLocalZ h)) := by
  let c := (integralRelativeOpenExcisionIso 2 NorthComplementZ SouthComplementZ
    isOpen_compl_singleton isOpen_compl_singleton
    (spherePunctures_cover standardNorthPoleZ)).symm.toLinearEquiv
      (integralAbsoluteToRelative 2 NorthComplementZ h)
  let L := fun v : HnZ 1 (sphere (0 : NorthEquatorPlaneZ) 1) =>
    circleH1CoordinatesZ
      (homotopyEquivHnZLinearEquiv 1 northEquatorCircleHomeomorphZ.symm.toHomotopyEquiv v)
  have hcomp := LinearMap.congr_fun
    (integralSingularHomologyMap_comp 1
      (toContinuousMap (sphereDoublePunctureHomeomorph standardNorthPoleZ))
      (puncturedSpaceSphereHomotopyEquiv NorthEquatorPlaneZ).toFun)
    (integralRelativeConnecting 1 NorthSouthIntersectionZ c)
  have hleft := congrArg L hcomp
  have hright := congrArg
    (fun v => L (integralSingularHomologyMap 1
      (puncturedSpaceSphereHomotopyEquiv NorthEquatorPlaneZ).toFun v))
    (northRelativeChartZ_connecting c).symm
  exact hleft.trans hright

/-- Literal native consumer: the actual global generator maps to the independently normalized local class. -/
theorem sphere2EquatorGeneratorZ_local_positive :
    sphereNorthLocalToPlaneZ (integralAbsoluteToRelative 2 NorthComplementZ sphere2EquatorGeneratorZ) =
      northPlanePositiveLocalZ := by
  apply northPlaneLocalCoordinatesZ.injective
  rw [← sphereNorthGlobalToLocalZ_apply, ← sphere2EquatorCoordinatesZ_eq_local,
    sphere2EquatorCoordinatesZ_generator, northPlaneLocalCoordinatesZ_positive]

/-- The literal inverse of the actual south-pole chart, in original Euclidean coordinates. -/
def northChartInverseE3Z (w : NorthEquatorPlaneZ) : E3 :=
  (((spherePunctureHomeomorph (-standardNorthPoleZ)).symm w : SouthComplementZ) : Sphere2)

theorem northChartInverseE3Z_zero : northChartInverseE3Z 0 = (standardNorthPoleZ : E3) := by
  let p : SouthComplementZ := ⟨standardNorthPoleZ, unitSphere_ne_antipode standardNorthPoleZ⟩
  have hp : spherePunctureHomeomorph (-standardNorthPoleZ) p = 0 :=
    stereographic_neg_apply standardNorthPoleZ
  have h := (spherePunctureHomeomorph (-standardNorthPoleZ)).symm_apply_apply p
  rw [hp] at h
  exact congrArg (fun z : SouthComplementZ => ((z : Sphere2) : E3)) h

/-- Its actual derivative at the north chart origin is exactly the original plane inclusion. -/
theorem northChartInverseE3Z_hasFDerivAt :
    HasFDerivAt northChartInverseE3Z NorthEquatorPlaneZ.subtypeL 0 :=
  hasFDerivAt_stereoInvFunAux_comp_coe (-(standardNorthPoleZ : E3))

/-- Outward position followed by both derivatives of the same original inverse chart. -/
def northChartOutwardFrameZ : Matrix (Fin 3) (Fin 3) ℝ :=
  ![fun i => northChartInverseE3Z 0 i,
    fun i => fderiv ℝ northChartInverseE3Z 0 (northEquatorVectorZ 0) i,
    fun i => fderiv ℝ northChartInverseE3Z 0 (northEquatorVectorZ 1) i]

/-- The actual chart normal and actual positive equatorial coordinate directions have determinant +1. -/
theorem northChartOutwardFrameZ_det : northChartOutwardFrameZ.det = 1 := by
  unfold northChartOutwardFrameZ
  rw [northChartInverseE3Z_zero, northChartInverseE3Z_hasFDerivAt.fderiv]
  norm_num [standardNorthPoleZ, northEquatorVectorZ, EuclideanSpace.basisFun_apply,
    Matrix.det_fin_three]

/-- The new explicit equatorial coordinate is evaluated on the four original actual Gauss classes. -/
def actualGauss2EquatorCoordinateZ (m : ℕ) (hm : 0 < m) (i j : Fin 2) : ℤ :=
  sphere2EquatorCoordinatesZ (actualGauss2ClassZ m hm i j)

/-- The exact original class is reconstructed in the new explicitly normalized native sphere basis. -/
theorem actualGauss2ClassZ_eq_equatorCoordinate (m : ℕ) (hm : 0 < m) (i j : Fin 2) :
    actualGauss2ClassZ m hm i j = actualGauss2EquatorCoordinateZ m hm i j • sphere2EquatorGeneratorZ :=
  (sphere2EquatorGeneratorZ_spans (actualGauss2ClassZ m hm i j)).symm

/-- Literal actual consumer: the original canonical Gauss pushforward has this local-chart coordinate. -/
theorem actualGauss2EquatorCoordinateZ_eq_local_pushforward (m : ℕ) (hm : 0 < m) (i j : Fin 2) :
    actualGauss2EquatorCoordinateZ m hm i j =
      northPlaneLocalCoordinatesZ (sphereNorthLocalToPlaneZ
        (integralAbsoluteToRelative 2 NorthComplementZ
          (((HnFunctorZ 2).map (TopCat.ofHom
            (TargetLinkingGaussMap.canonicalActualTargetGaussMaps m hm i j))).hom torus2ClassZ))) := by
  unfold actualGauss2EquatorCoordinateZ
  rw [actualGauss2ClassZ_eq_pushforward]
  exact sphere2EquatorCoordinatesZ_eq_local _

end KnotHolonomy.Handoff20261011.IntegralHurewiczSphereLocalOrientation
