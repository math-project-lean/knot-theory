import Incoming823OriginalRelativeTopology
import Intrinsic805CompletionTransport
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

theorem incoming823_relative_completion_readout (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {n:ℕ} {omega:ℝ} (S : ASDSetup.Raw.{u} d.disk n omega) (hS : S.GeometryConditions) (hn:0<n)
    (F : Set incomingCapBall) (op : IsOpen F) (q : F)
    {ι : Type*} (l : Filter ι) (a : ι→F)
    (ha : Tendsto (fun i=>(a i).val) l (𝓝 q.val)) :
    let D := intrinsic805PseudoEMetric 𝓘(ℝ,E4) (incomingGlobalTensor x d S hn) F
    letI : PseudoEMetricSpace F := D
    letI : EDist F := D.toEDist
    letI : UniformSpace F := D.toUniformSpace
    letI : TopologicalSpace F := D.toUniformSpace.toTopologicalSpace
    Tendsto a l (𝓝 q) ∧
      Tendsto (fun i=>(a i : UniformSpace.Completion F)) l
        (𝓝 (q : UniformSpace.Completion F)) := by
  intro D
  letI : PseudoEMetricSpace F := D
  letI : EDist F := D.toEDist
  letI : UniformSpace F := D.toUniformSpace
  letI : TopologicalSpace F := D.toUniformSpace.toTopologicalSpace
  have hz := incoming823_original_relative_tendsto_zero x d S hS hn F op q.val q.property
    l (fun i=>(a i).val) (fun _=>q.val) ha tendsto_const_nhds
  have ha' : Tendsto a l (𝓝 q) := tendsto_iff_edist_tendsto_0.mpr hz
  exact ⟨ha',(UniformSpace.Completion.continuous_coe F).continuousAt.tendsto.comp ha'⟩
#print axioms incoming823_relative_completion_readout
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
