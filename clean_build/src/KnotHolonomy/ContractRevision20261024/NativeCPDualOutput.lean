import KnotHolonomy.ContractRevision20261024.NativeCPDualIntegral
import KnotHolonomy.ContractRevision20261024.NativeReducedCurvatureIntegrability

/-!
Construct all eight fields of the ORIGINAL CP dual Output from the original
CharacteristicData.Conditions.  Geometry, the actual dual connection, its
Cartan curvature, and both actual densities retain their original carriers.
Native integrability is proved from the same compact source and area measure;
it is not supplied through IntegerOutput or an additional input hypothesis.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open Set Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261024.NativeCPDualOutput
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 CPDualCharacteristicNumbers
open NativeCPDualGeometry NativeCPDualConnection NativeCPDualCurvature
open NativeCPDualIntegral NativeReducedCurvatureIntegrability

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (C : S.CharacteristicData)

/-- The original dual characteristic output, with every field constructed. -/
def canonicalOutput (hC : C.Conditions) : Output S C where
  geometry := canonicalGeometry S C
  connection := canonicalConnection S C
  smooth := canonicalConnection_smooth S C hC
  dual_connection := canonicalDualConnectionCondition S C hC
  framed := canonicalFramedCondition S C hC
  curvature_opposite := canonicalCurvature_opposite S C hC
  integrable := (canonicalDensity_integrable_iff S C hC).mpr
    (nativeReducedReference_LIntegrable S C hC)
  integral_opposite := canonicalIntegral_opposite S C hC

/-- The unchanged original existence goal is now discharged. -/
theorem constructionGoal : ConstructionGoal S C :=
  fun hC => ⟨canonicalOutput S C hC⟩

end KnotHolonomy.ContractRevision20261024.NativeCPDualOutput
