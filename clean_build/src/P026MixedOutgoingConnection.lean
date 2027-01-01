import P026MixedOutgoingBase
import P026MixedOutgoingSelection
import P026MixedOutgoingGlue
import P026MixedOutgoingRegularConnection
import P026FoundationGG30

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOutgoingConnection
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG02 Window812
open GG02.G5R812
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk punctBox axisPlane
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam ActualOutgoingFilledSeam
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open GC03
open SourceActualIncomingBallNative001
open GG02.Reentry994 GG02.Reentry992 GG02.Reentry993 GG02.Reentry983 GG02.Reentry990
open GG06.Rescue809 GG02.OriginalFrame809 GG02.OriginalBeta809 GG02.Reentry984
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open GG02.Reentry996 GG02.Reentry993
open GG02.Reentry999 GG02.Reentry997
open GG02.Reentry995 GG02.G5R812
open GG02.Reentry1000

open GG02.Reentry1002 GG02.Reentry1007 GG02.Outgoing809 GG02.OriginalWeight809
open GG02.Reentry1008 GG02.Reentry995 P012Original

open P026MixedOutgoingBase P026MixedOutgoingSelection P026MixedOutgoingCompare
open GG02.Reentry1006 Filter GG25Axis

open P026MixedOutgoingData P026MixedOutgoingPhysical P026MixedOutgoingReference
open P026MixedOutgoingOperators P026MixedOutgoingAxisRead P026MixedOutgoingRegular
open GG28Construction P026GG28MixedPhysical GG26CanonicalFibre
variable {x d n S} [NeZero n] {hn : 0 < n} {β : ℝ} {p : Completion.Surface d.disk}
  {bp : retained949Domain x d n S p} {q : actual962FullPiece x d n}
  (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D5 : GG05Data x d n S hn g β)
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hPositive : PositiveNormalConvention S) (anchor : Circle) (D20 : GG20Data x d S anchor)
  (A : FixedArrow x d n S hn β p bp q)

local instance : NormedAddCommGroup (V S hS hAb anchor →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (V S hS hAb anchor →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (AdjointModel →L[ℝ] V S hS hAb anchor) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (AdjointModel →L[ℝ] V S hS hAb anchor) :=
  ContinuousLinearMap.toNormedSpace



open P026MixedOutgoingGlue P026MixedOutgoingRegularSmooth P026MixedOutgoingRegularTopology
open P026MixedOutgoingRegularConnection P026Connection

theorem inverse_parallel_regular (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet)
    (w : E4) (v : V S hS hAb anchor) :
    fderiv ℝ (fun y => (transition g D5 hS hAb hPositive anchor D20 A y).symm v) u w +
      retained809Coefficients x d S hS p bp u w
        ((transition g D5 hS hAb hPositive anchor D20 A u).symm v) = 0 := by
  have hp := readerForward_column_parallel hS hAb anchor hPositive D20 A u hu hr u ⟨hu,hr⟩ w v
  have eqf : (fun y => (transition g D5 hS hAb hPositive anchor D20 A y).symm v)
      =ᶠ[𝓝 u] (fun y => readerForward hS hAb anchor A u hu hr y v) := by
    filter_upwards [(A.base.open_source.inter (regularSet_open A)).mem_nhds ⟨hu,hr⟩] with y hy
    rw [transition_regular g D5 hS hAb hPositive anchor D20 A y hy.1 hy.2,
      readerForward_regular hS hAb anchor A u hu hr y ⟨hy.1,hy.2⟩]
  have val := eqf.self_of_nhds
  dsimp only at val
  rw [← eqf.fderiv_eq, ← val] at hp
  rw [retained809Coefficients_readback]
  exact hp

/-- Every tangent slot of the fixed original reference law holds on the
entire outgoing mixed arrow, including the axis. -/
theorem inverse_parallel (u : E4) (hu : u ∈ A.base.source)
    (w : E4) (v : V S hS hAb anchor) :
    fderiv ℝ (fun y => (transition g D5 hS hAb hPositive anchor D20 A y).symm v) u w +
      retained809Coefficients x d S hS p bp u w
        ((transition g D5 hS hAb hPositive anchor D20 A u).symm v) = 0 := by
  let F := fun y => (transition g D5 hS hAb hPositive anchor D20 A y).symm v
  have hF : ContDiffOn ℝ ∞ F A.base.source :=
    (transition_inverse_smooth g D5 hS hAb hPositive anchor D20 A).clm_apply contDiffOn_const
  have hDF : ContDiffOn ℝ ∞ (fderiv ℝ F) A.base.source :=
    hF.fderiv_of_isOpen A.base.open_source (by simp)
  have hd : ContinuousOn (fun y => fderiv ℝ F y w) A.base.source :=
    hDF.continuousOn.clm_apply continuousOn_const
  have hB := (retained809Coefficients_smooth x d S hS hn β p bp).mono A.source
  have hb : ContinuousOn (fun y => retained809Coefficients x d S hS p bp y w (F y)) A.base.source :=
    (hB.continuousOn.clm_apply continuousOn_const).clm_apply hF.continuousOn
  have he : EqOn (fun y => fderiv ℝ F y w + retained809Coefficients x d S hS p bp y w (F y))
      (fun _ => 0) (A.base.source ∩ A.regularSet) := by
    intro y hy
    exact inverse_parallel_regular g D5 hS hAb hPositive anchor D20 A y hy.1 hy.2 w v
  have den : A.base.source ⊆ closure (A.base.source ∩ A.regularSet) :=
    fun y hy => A.base.open_source.inter_closure ⟨hy,A.regularSet_dense y⟩
  exact he.of_subset_closure (hd.add hb) continuousOn_const inter_subset_left den hu

theorem transition_derivative (u : E4) (hu : u ∈ A.base.source) (w : E4) (a : AdjointModel) :
    fderiv ℝ (fun y => (transition g D5 hS hAb hPositive anchor D20 A y
        ).toContinuousLinearEquiv.toContinuousLinearMap) u w a =
      transition g D5 hS hAb hPositive anchor D20 A u
        (retained809Coefficients x d S hS p bp u w a) := by
  let F := fun y => (transition g D5 hS hAb hPositive anchor D20 A y
    ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let E := fun y => (transition g D5 hS hAb hPositive anchor D20 A y
    ).toContinuousLinearEquiv.toContinuousLinearMap
  have hF : DifferentiableAt ℝ F u :=
    ((transition_inverse_smooth g D5 hS hAb hPositive anchor D20 A).contDiffAt
      (A.base.open_source.mem_nhds hu)).differentiableAt (by simp)
  have hE : DifferentiableAt ℝ E u :=
    ((transition_smooth g D5 hS hAb hPositive anchor D20 A).contDiffAt
      (A.base.open_source.mem_nhds hu)).differentiableAt (by simp)
  apply P026MixedOperatorCalculus.inverse_parallel A.base.open_source u hu F E hF hE
  · intro y hy v
    exact (transition g D5 hS hAb hPositive anchor D20 A y).apply_symm_apply v
  · intro v
    exact (transition g D5 hS hAb hPositive anchor D20 A u).symm_apply_apply v
  · intro w v
    exact inverse_parallel g D5 hS hAb hPositive anchor D20 A u hu w v

/-- Literal cap target zero, actual full source reference, and the genuine
fixed arrow derivative in every tangent slot. -/
theorem connection_change (u : E4) (hu : u ∈ A.base.source) (w : E4) (a : AdjointModel) :
    (0 : LocalCoefficients (V S hS hAb anchor)) (A.base u) (fderiv ℝ A.base u w)
        (transition g D5 hS hAb hPositive anchor D20 A u a) =
      transition g D5 hS hAb hPositive anchor D20 A u
        (retained809Coefficients x d S hS p bp u w a) -
      fderiv ℝ (fun y => (transition g D5 hS hAb hPositive anchor D20 A y
        ).toContinuousLinearEquiv.toContinuousLinearMap) u w a := by
  rw [transition_derivative g D5 hS hAb hPositive anchor D20 A u hu w a,sub_self]
  rfl

#print axioms inverse_parallel
#print axioms connection_change
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOutgoingConnection
