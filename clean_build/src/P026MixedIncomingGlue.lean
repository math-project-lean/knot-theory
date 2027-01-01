import P026MixedIncomingRegular
import P026MixedIncomingAxisRead
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedIncomingGlue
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

include g D5 hPositive D20

theorem local_axis_exists (z : E4) (hz : z ∈ A.base.source)
    (axis : (retained809NormalizedChart x d n S hn β p bp).projection z ∈
      actualTwoCapDivisor x d S.completion) :
    ∃ G : LocalFibreExtension A.base.source A.regularSet (raw hS hAb anchor hR A) z,
      ContDiffOn ℝ ∞ (fun u => (G.equiv u).symm.toContinuousLinearEquiv.toContinuousLinearMap)
        G.domain := by
  classical
  obtain ⟨a,N,D,k,U,oU,zU,sub,bounds,reads⟩ := incoming_axis_local_reference
    x d n S hn g β D5 hS hAb hPositive anchor hR p bp center A.base A.smooth
      A.source A.target A.projection z hz axis
  let rho : V S hS hAb anchor ≃ₗᵢ[ℝ] V S hS hAb anchor :=
    Additive.toMul ((GG26Data.ofActual x d S hS hAb hPositive anchor D20).action k)
  let E : E4 → AdjointModel ≃ₗᵢ[ℝ] V S hS hAb anchor := fun u =>
    if ht : A.gauge.symm u ∈ Metric.ball (a : Model 4) D.radius then
      (incomingIsometry x d S hS hAb anchor hR p D (A.gauge.symm u) ht).symm.trans rho
    else initialFrame S hS hAb anchor
  have Eread (u : E4) (hu : u ∈ U) :
      (E u).toContinuousLinearEquiv.toContinuousLinearMap =
        rho.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (incomingInverseOperator x d S hS hAb anchor hR p D (A.gauge.symm u)) := by
    apply ContinuousLinearMap.ext
    intro v
    change E u v = _
    dsimp only [E]
    rw [dite_eq_left (bounds u hu), LinearIsometryEquiv.trans_apply,
      ← incomingInverseOperator_apply x d S hS hAb anchor hR p D (A.gauge.symm u) (bounds u hu)]
    rfl
  have Iread (u : E4) (hu : u ∈ U) :
      (E u).symm.toContinuousLinearEquiv.toContinuousLinearMap =
        (incomingOperator x d S hS hAb anchor hR p D (A.gauge.symm u)).comp
          rho.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    change (E u).symm v = _
    dsimp only [E]
    rw [dite_eq_left (bounds u hu)]
    change incomingIsometry x d S hS hAb anchor hR p D (A.gauge.symm u) (bounds u hu)
      (rho.symm v) = _
    exact incomingIsometry_apply x d S hS hAb anchor hR p D (A.gauge.symm u) (bounds u hu) _
  have smooth : ContDiffOn ℝ ∞
      (fun u => (E u).toContinuousLinearEquiv.toContinuousLinearMap) U :=
    (contDiffOn_const.clm_comp
      ((incomingInverseOperator_smooth x d S hS hAb anchor hR p D).comp
        A.gauge.symm.contDiff.contDiffOn bounds)).congr Eread
  have inverse : ContDiffOn ℝ ∞
      (fun u => (E u).symm.toContinuousLinearEquiv.toContinuousLinearMap) U :=
    (((incomingOperator_smooth x d S hS hAb anchor hR p D).comp
      A.gauge.symm.contDiff.contDiffOn bounds).clm_comp contDiffOn_const).congr Iread
  refine ⟨⟨U,oU,zU,sub,E,smooth,?_⟩,inverse⟩
  intro u hu hr
  rw [raw_regular hS hAb anchor hR A u (sub hu) hr, Eread u hu]
  apply ContinuousLinearMap.ext
  intro v
  change rho (incomingInverseOperator x d S hS hAb anchor hR p D (A.gauge.symm u) v) = _
  exact (axis_inverse_read x d S hS hAb anchor hR p D hn hPositive D20
    (A.gauge.symm u) (bounds u hu) hr (A.capPoint u (sub hu) hr) k
      ((A.capPoint_value u (sub hu) hr).trans (reads u hu (bounds u hu))) v).symm

theorem local_exists (z : E4) (hz : z ∈ A.base.source) :
    ∃ G : LocalFibreExtension A.base.source A.regularSet (raw hS hAb anchor hR A) z,
      ContDiffOn ℝ ∞ (fun u => (G.equiv u).symm.toContinuousLinearEquiv.toContinuousLinearMap)
        G.domain := by
  by_cases hr : z ∈ A.regularSet
  · exact local_regular_exists hS hAb anchor hR A z hz hr
  · apply local_axis_exists g D5 hS hAb hPositive anchor hR D20 A z hz
    apply (retained996_axis x d n S hn β p bp z (A.source hz)).mpr
    apply (GG13.normalProjection_eq_zero_iff _).mp
    exact not_not.mp hr

theorem germs (z : E4) (hz : z ∈ A.base.source) :
    Nonempty (LocalFibreExtension A.base.source A.regularSet (raw hS hAb anchor hR A) z) :=
  ⟨(local_exists g D5 hS hAb hPositive anchor hR D20 A z hz).choose⟩

/-- The transition on the entire unchanged incoming mixed arrow, forced by
its actual original regular fibre readings. -/
def transition (u : E4) : AdjointModel ≃ₗᵢ[ℝ] V S hS hAb anchor :=
  glueFibreExtension A.base.source A.regularSet (raw hS hAb anchor hR A)
    (initialFrame S hS hAb anchor) (germs g D5 hS hAb hPositive anchor hR D20 A) u

theorem transition_eq_local {z : E4}
    (G : LocalFibreExtension A.base.source A.regularSet (raw hS hAb anchor hR A) z)
    (u : E4) (hu : u ∈ G.domain) :
    transition g D5 hS hAb hPositive anchor hR D20 A u = G.equiv u :=
  glueFibreExtension_eq_local _ _ _ _ _ (fun _ _ => A.regularSet_dense _) G u hu

theorem transition_smooth :
    ContDiffOn ℝ ∞ (fun u => (transition g D5 hS hAb hPositive anchor hR D20 A u
      ).toContinuousLinearEquiv.toContinuousLinearMap) A.base.source :=
  glueFibreExtension_smooth _ _ _ _ _ (fun _ _ => A.regularSet_dense _)

theorem transition_inverse_smooth :
    ContDiffOn ℝ ∞ (fun u => (transition g D5 hS hAb hPositive anchor hR D20 A u
      ).symm.toContinuousLinearEquiv.toContinuousLinearMap) A.base.source := by
  intro z hz
  obtain ⟨G,inv⟩ := local_exists g D5 hS hAb hPositive anchor hR D20 A z hz
  have eqnear : (fun u => (transition g D5 hS hAb hPositive anchor hR D20 A u
      ).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      =ᶠ[𝓝 z] (fun u => (G.equiv u).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
    filter_upwards [G.open_domain.mem_nhds G.mem_domain] with u hu
    rw [transition_eq_local g D5 hS hAb hPositive anchor hR D20 A G u hu]
  exact ((inv.contDiffAt (G.open_domain.mem_nhds G.mem_domain)).congr_of_eventuallyEq
    eqnear).contDiffWithinAt

theorem transition_regular (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet) :
    transition g D5 hS hAb hPositive anchor hR D20 A u =
      regularEquiv hS hAb anchor hR A u hu hr := by
  have he := glueFibreExtension_regular A.base.source A.regularSet (raw hS hAb anchor hR A)
    (initialFrame S hS hAb anchor) (germs g D5 hS hAb hPositive anchor hR D20 A) u hu hr
  rw [raw_regular hS hAb anchor hR A u hu hr] at he
  apply LinearIsometryEquiv.ext
  intro v
  exact (congrArg (fun f : AdjointModel →L[ℝ] V S hS hAb anchor => f v) he).trans
    (regularEquiv_apply hS hAb anchor hR A u hu hr v).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedIncomingGlue
