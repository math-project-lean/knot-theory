import Native828CompletionApproach
import Native828CompletionInjective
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
theorem native828_interior_inverse_and_representatives (hS:S.GeometryConditions) (p:Completion.Surface d.disk)
    (a:axisPlane) (δ:ℝ) :
    let G:=actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
    let U:=range (originalBoxPos (a:=a) (R:=δ))
    let r : axisBox a δ → U := fun q=>⟨originalBoxPos q,⟨q,rfl⟩⟩
    let D:=intrinsic805PseudoEMetric 𝓘(ℝ,Model 4) G U
    letI : PseudoEMetricSpace U := D
    letI : EDist U := D.toEDist
    letI : UniformSpace U := D.toUniformSpace
    letI : TopologicalSpace U := D.toUniformSpace.toTopologicalSpace
    let j : axisBox a δ → UniformSpace.Completion U := fun q=>(r q : UniformSpace.Completion U)
    ∃ e : axisBox a δ ≃ range j,
      (∀ q,(e q).val=j q) ∧ (∀ z,j (e.symm z)=z.val) ∧
      (∀ q,e.symm (e q)=q) ∧
      (∀ (u:ℕ→punctBox (a:=a) (R:=δ)) (q:axisBox a δ) (z:UniformSpace.Completion U),
        Tendsto (fun i=>incDiskBox (u i)) atTop (𝓝 q) →
        Tendsto (fun i=>j (incDiskBox (u i))) atTop (𝓝 z) →
        z=j q ∧ ∃ hz:z∈range j,e.symm ⟨z,hz⟩=q) ∧
      (∀ (u v:ℕ→punctBox (a:=a) (R:=δ)) (q:axisBox a δ) (z w:UniformSpace.Completion U),
        Tendsto (fun i=>incDiskBox (u i)) atTop (𝓝 q) →
        Tendsto (fun i=>incDiskBox (v i)) atTop (𝓝 q) →
        Tendsto (fun i=>j (incDiskBox (u i))) atTop (𝓝 z) →
        Tendsto (fun i=>j (incDiskBox (v i))) atTop (𝓝 w) → z=w) := by
  intro G U r D
  letI : PseudoEMetricSpace U := D
  letI : EDist U := D.toEDist
  letI : UniformSpace U := D.toUniformSpace
  letI : TopologicalSpace U := D.toUniformSpace.toTopologicalSpace
  intro j
  have inj : Injective j := native828_completion_injective x d n S hS p a δ
  let e : axisBox a δ ≃ range j := Equiv.ofInjective j inj
  have read (u:ℕ→punctBox (a:=a) (R:=δ)) (q:axisBox a δ) (z:UniformSpace.Completion U)
      (hu:Tendsto (fun i=>incDiskBox (u i)) atTop (𝓝 q))
      (hz:Tendsto (fun i=>j (incDiskBox (u i))) atTop (𝓝 z)) : z=j q :=
    tendsto_nhds_unique hz ((native828_full_box_completion_approach x d n S hS p a δ).1 u q hu)
  refine ⟨e,fun _=>rfl,fun z=>congrArg Subtype.val (e.apply_symm_apply z),e.symm_apply_apply,?_,?_⟩
  · intro u q z hu hz
    have eq:=read u q z hu hz
    subst z
    exact ⟨rfl,⟨q,rfl⟩,e.symm_apply_apply q⟩
  · intro u v q z w hu hv hz hw
    exact (read u q z hu hz).trans (read v q w hv hw).symm
#print axioms native828_interior_inverse_and_representatives
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
