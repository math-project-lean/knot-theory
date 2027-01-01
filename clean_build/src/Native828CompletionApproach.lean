import Original820FullEndpoints
import Intrinsic805CompletionTransport
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open ASDGeometry ASDAdjoint
open SourceActualSeifertCap
open GG01 GG25Canonical ASDNormalConventions
open SourceCapBranchedTopology SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceActualCapContractibleCharts
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
theorem native828_full_box_completion_approach (hS:S.GeometryConditions) (p:Completion.Surface d.disk)
    (a:axisPlane) (δ:ℝ) :
    let G:=actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
    let U:=range (originalBoxPos (a:=a) (R:=δ))
    let r : axisBox a δ → U := fun q=>⟨originalBoxPos q,⟨q,rfl⟩⟩
    let D:=intrinsic805PseudoEMetric 𝓘(ℝ,Model 4) G U
    letI : PseudoEMetricSpace U := D
    letI : EDist U := D.toEDist
    letI : UniformSpace U := D.toUniformSpace
    letI : TopologicalSpace U := D.toUniformSpace.toTopologicalSpace
    (∀ (u:ℕ→punctBox (a:=a) (R:=δ)) (q:axisBox a δ),
      Tendsto (fun i=>incDiskBox (u i)) atTop (𝓝 q) →
      Tendsto (fun i=>(r (incDiskBox (u i)) : UniformSpace.Completion U)) atTop
        (𝓝 (r q : UniformSpace.Completion U))) ∧
    (∀ q:axisBox a δ,∃ u:ℕ→punctBox (a:=a) (R:=δ),
      Tendsto (fun i=>incDiskBox (u i)) atTop (𝓝 q) ∧
      Tendsto (fun i=>(r (incDiskBox (u i)) : UniformSpace.Completion U)) atTop
        (𝓝 (r q : UniformSpace.Completion U))) := by
  intro G U r D
  letI : PseudoEMetricSpace U := D
  letI : EDist U := D.toEDist
  letI : UniformSpace U := D.toUniformSpace
  letI : TopologicalSpace U := D.toUniformSpace.toTopologicalSpace
  have go (u:ℕ→punctBox (a:=a) (R:=δ)) (q:axisBox a δ)
      (lim:Tendsto (fun i=>incDiskBox (u i)) atTop (𝓝 q)) :
      Tendsto (fun i=>(r (incDiskBox (u i)) : UniformSpace.Completion U)) atTop
        (𝓝 (r q : UniformSpace.Completion U)) := by
    have hz := native820_axis_box_topology x d n S hS p a δ q (fun i=>incDiskBox (u i)) lim
    have hr : Tendsto (fun i=>r (incDiskBox (u i))) atTop (𝓝 (r q)) := by
      apply tendsto_iff_edist_tendsto_0.mpr
      have eq : (fun i=>edist (r (incDiskBox (u i))) (r q)) =
          (fun i=>ambientIntrinsic 𝓘(ℝ,Model 4) G U (originalBoxPos q) (originalBoxPos (incDiskBox (u i)))) :=
        funext fun _=>ambientIntrinsic_symm _ _ _ _ _
      exact eq.symm ▸ hz
    exact (UniformSpace.Completion.continuous_coe U).continuousAt.tendsto.comp hr
  refine ⟨go,?_⟩
  intro q
  obtain ⟨u,lim⟩:=original818_literal_punctured_approach a δ q
  exact ⟨u,lim,go u q lim⟩
#print axioms native828_full_box_completion_approach
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
