import GP031057CoverFormula
import GP041073ActualNormalCalibrationV3
noncomputable section
set_option autoImplicit false
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001
open KnotHolonomy.ContractRevision20261110.SourceNativeComplexCover
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041074
#print nativeComplexCover
#print incomingNormalCoordinate
#print incomingNormalEmbedding
#print incomingNativeCover_normal
 theorem actual_incoming_normal_projection (n : ℕ) (v : E4) :
    incomingNormalCoordinate (incomingNativeCover n v) =
      nativeComplexCover n (incomingNormalCoordinate v) := incomingNativeCover_normal n v
#print axioms actual_incoming_normal_projection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041074
