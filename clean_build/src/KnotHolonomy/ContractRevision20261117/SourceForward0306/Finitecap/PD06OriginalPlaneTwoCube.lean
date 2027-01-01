import KnotHolonomy.ContractRevision20261026.NativeActualSourceFundamentalCycleBundle
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01OriginalIntegralCoordinateComparison
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01IntegralCubeCoefficients
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026 NativeActualSourceLocalSquare NativeActualOriginalCubeChainTransport
  NativeActualRelativeTwoChainRepresentatives
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open DG01 DG01.RationalCap
/-- The exact two simplices and their original signs, with the original integer
class map and the actual rational point-complement quotient. No rank convention. -/
def originalPlaneTwoQ (p : E2) (r : ℝ) (hr : 0 < r) :
    ((qSubsetPair ({p}ᶜ)).chainComplex coeff).homology 2 :=
  (integerToRationalRelativeH ({p}ᶜ) 2).hom (originalRelativeTwoClass ({p}ᶜ)
    (cubeChain 2 (originalPlaneCubeSimplex p r)) (originalPlaneCubeChain_boundary_supported p r hr))

theorem originalPlaneTwo_transport (p : E2) (r : ℝ) (hr : 0 < r) :
    let f : C(E2,E2) := Homeomorph.subRight p
    let hp : MapsTo f ({p}ᶜ) ({(0:E2)}ᶜ) := fun v hv he => hv (sub_eq_zero.mp he)
    (TopPair.singularHomologyMap (subsetMap f hp) coeff 2).hom (originalPlaneTwoQ p r hr) =
      originalPlaneTwoQ 0 r hr := by
  intro f hp
  unfold originalPlaneTwoQ
  rw [actual_integral_pair_map_readback,originalRelativeTwoClass_map]
  apply congrArg (integerToRationalRelativeH ({(0:E2)}ᶜ) 2).hom
  have eqClass {c e : Chain 2 E2}
      (hc : SupportedIn 1 ({(0:E2)}ᶜ) (((integralSingularChains E2).d 2 1).hom c))
      (he : SupportedIn 1 ({(0:E2)}ᶜ) (((integralSingularChains E2).d 2 1).hom e))
      (q : c=e) : originalRelativeTwoClass ({(0:E2)}ᶜ) c hc = originalRelativeTwoClass ({(0:E2)}ᶜ) e he := by
    subst e; rfl
  exact eqClass _ _ (originalPlaneCubeChain_translate p r)
#print axioms originalPlaneTwoQ
#print axioms originalPlaneTwo_transport
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
