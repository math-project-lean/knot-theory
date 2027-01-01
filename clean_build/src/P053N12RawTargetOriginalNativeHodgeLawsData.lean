import P053N12RawTargetOriginalNativeHodgeData
import P053N12RawTargetOriginalNativeHodgeFullLaws
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open scoped ContDiff Topology
namespace KnotHolonomy.P036OriginalNativeHodgeLawsData
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P036OriginalNativeHodgeData KnotHolonomy.P036OriginalNativeHodgeLaws
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
/-- Actual full-native deck and every actual arrow law for the same signed
Hodge producer used by the physical P036 core. -/
def laws : NativeHodgeTwoLaws (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) Ra (hodge S hS) := by
  constructor
  · exact star_deck_full S Ra hS
  · exact star_arrow_full S Ra hS
#print axioms laws
end KnotHolonomy.P036OriginalNativeHodgeLawsData
