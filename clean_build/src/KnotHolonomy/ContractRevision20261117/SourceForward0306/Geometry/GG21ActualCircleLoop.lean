import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21FullChartPosting
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21WithinGlobalReturn
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualNormalCoefficient
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21WithinPostedCircle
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
open GG21WithinPostedCircle GG21 GG20
open KnotHolonomy.Handoff20261011 IntegralSingularLoopClass
open KnotHolonomy.Topology.CircleFundamentalGroup

private theorem actual_loopClass_eq_of_pointwise {X : Type} [TopologicalSpace X]
    {a b : X} (p : Path a a) (q : Path b b) (h : ∀t,p t=q t) : loopClassZ p=loopClassZ q := by
  have hab : a=b := p.source'.symm.trans ((h 0).trans q.source')
  subst b
  have he : p=q := Path.ext (funext h)
  rw [he]

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (anchor : Circle) (ε : ℝ) (hε : 0<ε)

theorem actualPostedCircle_loopClass :
    integralSingularHomologyMap 1 (actualPostedCircle S hS hAb anchor ε hε) positiveCircleClass =
      loopClassZ (originalPositiveLoop S hS hAb anchor (postingSize S anchor ε) (postingSize_pos S anchor ε hε)) := by
  have hm := loopClassZ_map (actualPostedCircle S hS hAb anchor ε hε) positiveLoop
  change integralSingularHomologyMap 1 (actualPostedCircle S hS hAb anchor ε hε) positiveCircleClass =
    loopClassZ (positiveLoop.map (actualPostedCircle S hS hAb anchor ε hε).continuous) at hm
  exact hm.trans (actual_loopClass_eq_of_pointwise _ _ (fun t=>
    actualPostedCircle_path_readback S hS hAb anchor ε hε t))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualIntegerBinding
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG21ActualIntegerBinding.actualPostedCircle_loopClass
