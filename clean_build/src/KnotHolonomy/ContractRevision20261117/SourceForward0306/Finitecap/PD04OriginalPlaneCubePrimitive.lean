import KnotHolonomy.ContractRevision20261027.NativeActualSphereComplexOrientationBundle
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04ActualTwoCubeSupport
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026 NativeActualSourceLocalSquare NativeActualOriginalCubeChainTransport NativeActualRelativeTwoChainRepresentatives
open KnotHolonomy.ContractRevision20261027.NativeActualNorthPlaneCubeOrientation
open KnotHolonomy.Handoff20261011 IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
def planeToNorth := Complex.orthonormalBasisOneI.repr.symm.trans complexNorthEquatorIsometryZ
private theorem plane_to_north_apply (p : E2) : planeToNorth p = originalOrderedPlaneToNorth p := by
  change complexNorthEquatorIsometryZ (Complex.orthonormalBasisOneI.repr.symm p) = _
  simp [originalOrderedPlaneToNorth]
def planeToNorthAvoid : MapsTo planeToNorth ({(0:E2)}ᶜ) ({(0:NorthEquatorPlaneZ)}ᶜ) :=
  fun _ hp h => hp (planeToNorth.injective (h.trans (map_zero planeToNorth).symm))
def northToPlaneAvoid : MapsTo planeToNorth.symm ({(0:NorthEquatorPlaneZ)}ᶜ) ({(0:E2)}ᶜ) :=
  fun _ hp h => hp (planeToNorth.symm.injective (h.trans (map_zero planeToNorth.symm).symm))
def orientedPlaneClock : integralLocalHomology 2 (0:E2) ≃ₗ[ℤ] ℤ :=
  ((integralRelativeHomologyHomeomorphIso 2 planeToNorth.toHomeomorph _ _ planeToNorthAvoid northToPlaneAvoid).toLinearEquiv).trans northPlaneLocalCoordinatesZ
def literalPlaneTwo := originalRelativeTwoClass ({(0:E2)}ᶜ) (cubeChain 2 (originalPlaneCubeSimplex 0 1)) (originalPlaneCubeChain_boundary_supported 0 1 (by norm_num))
theorem literal_plane_cube_positive : orientedPlaneClock literalPlaneTwo = 1 := by
  let F : C(E2,NorthEquatorPlaneZ) := ⟨planeToNorth,planeToNorth.continuous⟩
  change northPlaneLocalCoordinatesZ (integralRelativeHomologyMap 2 F planeToNorthAvoid literalPlaneTwo) = 1
  unfold literalPlaneTwo
  rw [originalRelativeTwoClass_map]
  have hc : ((integralSingularChainMap F).f 2).hom (cubeChain 2 (originalPlaneCubeSimplex 0 1)) = cubeChain 2 originalNorthCubeSimplex := by
    rw [originalCubeChain_two_map]; apply congrArg (cubeChain 2); funext π; apply ContinuousMap.ext; intro t; exact plane_to_north_apply _
  have he {a b : Chain 2 NorthEquatorPlaneZ} (ha : SupportedIn 1 ({0}ᶜ) (((integralSingularChains _).d 2 1).hom a)) (hb : SupportedIn 1 ({0}ᶜ) (((integralSingularChains _).d 2 1).hom b)) (h : a=b) : originalRelativeTwoClass _ a ha = originalRelativeTwoClass _ b hb := by subst b;rfl
  rw [he _ originalNorthCubeChain_boundary_supported hc,originalNorthCubeChain_local_positive,northPlaneLocalCoordinatesZ_positive]
theorem literal_plane_cube_generates (v : integralLocalHomology 2 (0:E2)) : v = orientedPlaneClock v • literalPlaneTwo := by
  apply orientedPlaneClock.injective
  simp [literal_plane_cube_positive]
#print axioms literal_plane_cube_positive
#print axioms literal_plane_cube_generates
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
