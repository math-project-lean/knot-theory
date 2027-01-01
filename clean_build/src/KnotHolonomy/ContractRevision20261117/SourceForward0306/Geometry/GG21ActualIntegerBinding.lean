import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21EndNormalPositive
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualCircleLoop
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualPositiveClass
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualIntegerBinding
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint ASDGeometry EndpointIndexContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceNativePositiveMeridianLift SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open GG13 GG14 GG17 GG21PositiveAxisPoint GG21PositiveNormalWinding GG21FullChartPosting GG21WithinPacket

open GG21FullChartDomain GG21ActualNormalCoefficient GG21WithinEndpoint GG21WithinGlobalReturn
open DifferentialGeometry.Topology GG19
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open GG21WithinPostedCircle GG21ActualPositiveClass GG21EndNormalComparison GG21 GG20
open KnotHolonomy.Handoff20261011 IntegralSingularLoopClass
open KnotHolonomy.Topology.CircleFundamentalGroup

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (anchor : Circle) (ε : ℝ) (hε : 0<ε)

/-- Actual original integer linking receiver. The ONLY remaining explicit
upstream input is the positive invertible actual normal derivative. The
integer +1 itself is proved from actual original tube/class readbacks. -/
theorem actual_positive_loop_integer
    (A : NativeNormal ≃L[ℝ] NativeNormal)
    (hA : A.toContinuousLinearMap=originalNormalDerivativeBlock S anchor)
    (hpositive : 0<nativeDet A) (D19 : GG19Data K anchor) :
    actualLoopLinking K anchor D19
      (originalPositiveLoop S hS hAb anchor (postingSize S anchor ε) (postingSize_pos S anchor ε hε))=1 := by
  obtain ⟨r,hr,hrR,hclass⟩ := actual_positive_axis_exterior_class S anchor A hA hpositive
  have hp := (actualPostedCircle_positive_axis_class S hS hAb anchor ε hε r hr hrR).trans
    (hclass (originalAnchor S hS hAb anchor (postingSize S anchor ε) (postingSize_pos S anchor ε hε)))
  unfold actualLoopLinking
  rw [←actualPostedCircle_loopClass S hS hAb anchor ε hε,hp]
  exact originalExteriorInteger_positive_meridian K anchor D19

/-- Original early positive-normal input supplies the actual derivative;
no linking or homology calibration premise remains. -/
theorem original_positive_loop_integer
    (hPositive : KnotHolonomy.FullContracts20261013.ASDNormalConventions.PositiveNormalConvention S)
    (D19 : GG19Data K anchor) :
    actualLoopLinking K anchor D19
      (originalPositiveLoop S hS hAb anchor (postingSize S anchor ε) (postingSize_pos S anchor ε hε))=1 := by
  let A := actualOriginalNormalDerivativeEquiv S anchor hS hPositive
  have hA : A.toContinuousLinearMap=originalNormalDerivativeBlock S anchor :=
    actualOriginalNormalDerivativeEquiv_coe S anchor hS hPositive
  have hp : 0<nativeDet A := by
    rw [nativeDet_ordered_basis]
    exact originalNormalBlockDet_pos S anchor hS hPositive
  exact actual_positive_loop_integer S hS hAb anchor ε hε A hA hp D19

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualIntegerBinding
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualIntegerBinding.actualPostedCircle_loopClass
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualIntegerBinding.actual_positive_loop_integer

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualIntegerBinding.original_positive_loop_integer
