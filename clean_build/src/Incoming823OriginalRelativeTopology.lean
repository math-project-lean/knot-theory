import Relative819TendstoZero
import Incoming716OriginalMetric
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceOpenInclusionSmooth001
universe u

theorem incoming823_original_relative_tendsto_zero (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n:ℕ} {omega:ℝ} (S : ASDSetup.Raw.{u} d.disk n omega) (hS : S.GeometryConditions) (hn:0<n)
    (F : Set incomingCapBall) (op : IsOpen F) (q : incomingCapBall) (hq : q∈F)
    {ι : Type*} (l : Filter ι) (a b : ι→incomingCapBall)
    (ha : Tendsto a l (𝓝 q)) (hb : Tendsto b l (𝓝 q)) :
    Tendsto (fun i=>ambientIntrinsic 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) F (a i) (b i)) l (𝓝 0) := by
  letI : LocallyCompactSpace incomingCapBall := incomingCapBall.isOpen.locallyCompactSpace
  exact relative819_tendsto_zero 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn)
    (incomingGlobalTensor_positive x d S hn)
    (incomingGlobalTensor_quadratic_smooth x d S hS hn).continuous F op q hq l a b ha hb
#print axioms incoming823_original_relative_tendsto_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
