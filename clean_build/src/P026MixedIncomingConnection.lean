import P026MixedIncomingReadback
import P026MixedIncomingParameter
import P026MixedIncomingParallel
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedIncomingConnection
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

open P026MixedIncomingBase P026GG28ArrowLocality P026GG28IncomingDeck
open ASDCharacteristicNumbers Filter
open Geometry.GG02.Incoming809

open P026GG28RetainedGlobal GG08Reentry1035
open SourceActualTwoCapEndFrame SourceActualTwoCapEndFrameSmooth



open Geometry.GG26CanonicalFibre
open P026MixedIncomingData P026MixedIncomingOperators P026MixedIncomingAxisRead
open P026MixedIncomingRegular P026MixedIncomingReference P026GG28MixedPhysical GG28Construction
variable {x d n S} {hn : 0 < n} {β : ℝ} {p : Completion.Surface d.disk}
  {bp : retained949Domain x d n S p} {center : incomingCapBall}
  (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
  (D5 : GG05Data x d n S hn g β)
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hPositive : PositiveNormalConvention S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D20 : GG20Data x d S anchor)
  (A : FixedArrow x d n S hn β p bp center)

variable [NeZero n]
local instance : NormedAddCommGroup (V S hS hAb anchor →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (V S hS hAb anchor →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (AdjointModel →L[ℝ] V S hS hAb anchor) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (AdjointModel →L[ℝ] V S hS hAb anchor) :=
  ContinuousLinearMap.toNormedSpace


open P026MixedIncomingGlue


open P026MixedIncomingReadback P026MixedIncomingParameter P026Connection
open KnotHolonomy.ContractRevision20261020.NativeOrbifoldBaseDifferential

theorem inverse_parallel_regular (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet)
    (w : E4) (v : V S hS hAb anchor) :
    fderiv ℝ (fun y => (transition g D5 hS hAb hPositive anchor hR D20 A y).symm v) u w +
      retained809Coefficients x d S hS p bp u w
        ((transition g D5 hS hAb hPositive anchor hR D20 A u).symm v) = 0 := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  obtain ⟨U,R,oU,uU,sub,reg,hs,capread,baseread⟩ := local_parameter_exists A u hu hr
  let aEnd : physicalEndOpen S.completion false :=
    ⟨coverPoint n (S.atlas.charts p).chart (A.sourcePoint u hu hr), A.sourcePoint_in_end u hu hr⟩
  have he : (Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting x d n S.completion ∘ R)
      =ᶠ[𝓝 u] (coverBaseExtension S.bundle (S.atlas.charts p) aEnd.val ∘ A.gauge.symm) := by
    filter_upwards [oU.mem_nhds uU] with y hy
    exact (baseread y hy (sub hy) (reg hy)).trans
      (coverBaseExtension_apply S.bundle (S.atlas.charts p) aEnd.val (A.sourcePoint y (sub hy) (reg hy))).symm
  have hp := regularOperator_parallel x d S hS hAb anchor hR p aEnd A.gauge.symm R u
    (A.sourcePoint u hu hr).property (A.sourcePoint_in_end u hu hr) (regularParameter_time A u hu hr)
    A.gauge.symm.contDiff.contDiffAt (hs.contMDiffAt (oU.mem_nhds uU)) w v he
  have hf : (fun y => (transition g D5 hS hAb hPositive anchor hR D20 A y).symm v)
      =ᶠ[𝓝 u] (fun y => regularOperator x d S hS hAb anchor hR p (A.gauge.symm y)
        (SourceActualIncomingRadialProjection001.incomingAttachmentComplementPoint x d (R y)) v) := by
    filter_upwards [oU.mem_nhds uU] with y hy
    rw [transition_inverse_regular g D5 hS hAb hPositive anchor hR D20 A y (sub hy) (reg hy),
      capread y hy (sub hy) (reg hy)]
  have hv := hf.self_of_nhds
  dsimp only at hv
  rw [← hf.fderiv_eq,← hv] at hp
  rw [retained809Coefficients_readback]
  have hd : fderiv ℝ A.gauge.symm u = A.gauge.symm.toContinuousLinearMap := A.gauge.symm.fderiv
  rw [hd] at hp
  exact hp

/-- Parallelism in every tangent slot on the full unchanged arrow source,
including its divisor, by actual regular physical readback and continuity. -/
theorem inverse_parallel (u : E4) (hu : u ∈ A.base.source)
    (w : E4) (v : V S hS hAb anchor) :
    fderiv ℝ (fun y => (transition g D5 hS hAb hPositive anchor hR D20 A y).symm v) u w +
      retained809Coefficients x d S hS p bp u w
        ((transition g D5 hS hAb hPositive anchor hR D20 A u).symm v) = 0 := by
  let F := fun y => (transition g D5 hS hAb hPositive anchor hR D20 A y).symm v
  have hF : ContDiffOn ℝ ∞ F A.base.source :=
    (transition_inverse_smooth g D5 hS hAb hPositive anchor hR D20 A).clm_apply contDiffOn_const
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
    exact inverse_parallel_regular g D5 hS hAb hPositive anchor hR D20 A y hy.1 hy.2 w v
  have den : A.base.source ⊆ closure (A.base.source ∩ A.regularSet) :=
    fun y hy => A.base.open_source.inter_closure ⟨hy,A.regularSet_dense y⟩
  exact he.of_subset_closure (hd.add hb) continuousOn_const inter_subset_left den hu

theorem transition_derivative (u : E4) (hu : u ∈ A.base.source) (w : E4) (a : AdjointModel) :
    fderiv ℝ (fun y => (transition g D5 hS hAb hPositive anchor hR D20 A y
        ).toContinuousLinearEquiv.toContinuousLinearMap) u w a =
      transition g D5 hS hAb hPositive anchor hR D20 A u
        (retained809Coefficients x d S hS p bp u w a) := by
  let F := fun y => (transition g D5 hS hAb hPositive anchor hR D20 A y
    ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let E := fun y => (transition g D5 hS hAb hPositive anchor hR D20 A y
    ).toContinuousLinearEquiv.toContinuousLinearMap
  have hF : DifferentiableAt ℝ F u :=
    ((transition_inverse_smooth g D5 hS hAb hPositive anchor hR D20 A).contDiffAt
      (A.base.open_source.mem_nhds hu)).differentiableAt (by simp)
  have hE : DifferentiableAt ℝ E u :=
    ((transition_smooth g D5 hS hAb hPositive anchor hR D20 A).contDiffAt
      (A.base.open_source.mem_nhds hu)).differentiableAt (by simp)
  apply P026MixedOperatorCalculus.inverse_parallel A.base.open_source u hu F E hF hE
  · intro y hy v
    exact (transition g D5 hS hAb hPositive anchor hR D20 A y).apply_symm_apply v
  · intro v
    exact (transition g D5 hS hAb hPositive anchor hR D20 A u).symm_apply_apply v
  · intro w v
    exact inverse_parallel g D5 hS hAb hPositive anchor hR D20 A u hu w v

/-- Literal cap target coefficient zero with the actual full source
reference and actual derivative of the completed transition. -/
theorem connection_change (u : E4) (hu : u ∈ A.base.source) (w : E4) (a : AdjointModel) :
    (0 : LocalCoefficients (V S hS hAb anchor)) (A.base u) (fderiv ℝ A.base u w)
        (transition g D5 hS hAb hPositive anchor hR D20 A u a) =
      transition g D5 hS hAb hPositive anchor hR D20 A u
        (retained809Coefficients x d S hS p bp u w a) -
      fderiv ℝ (fun y => (transition g D5 hS hAb hPositive anchor hR D20 A y
        ).toContinuousLinearEquiv.toContinuousLinearMap) u w a := by
  rw [transition_derivative g D5 hS hAb hPositive anchor hR D20 A u hu w a,sub_self]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedIncomingConnection
