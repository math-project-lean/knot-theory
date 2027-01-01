import GP041074PolarDefinition
noncomputable section
set_option autoImplicit false
open KnotHolonomy.ContractRevision20261110.SourceNativeComplexCover
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.ReferenceConnection
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041074
#print radialUnit
#print KnotHolonomy.Family.KnotNormalTwoFrame.normalDirectionsCLM
theorem original_unit_circle_clock (n : ℕ) (z : ℂ) (hz : ‖z‖=1) :
    nativeComplexCover n z = z^n := by
  simp [nativeComplexCover,coverMap,radialUnit,normalComplexCLM,hz]
theorem actual_incoming_unit_normal_clock (n : ℕ) (v : KnotHolonomy.Dots.SharedGeometry.E4)
    (hv : ‖incomingNormalCoordinate v‖=1) :
    incomingNormalCoordinate (incomingNativeCover n v) = (incomingNormalCoordinate v)^n := by
  rw [incomingNativeCover_normal]
  exact original_unit_circle_clock n _ hv
#print axioms original_unit_circle_clock
#print axioms actual_incoming_unit_normal_clock
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP041074
