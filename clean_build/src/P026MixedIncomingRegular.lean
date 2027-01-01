import P026MixedIncomingData
import P026MixedIncomingOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedIncomingRegular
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
open P026MixedIncomingData P026MixedIncomingOperators GG28Construction
variable {x d n S} {hn : 0 < n} {β : ℝ} {p : Completion.Surface d.disk}
  {bp : retained949Domain x d n S p} {center : incomingCapBall}
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (A : FixedArrow x d n S hn β p bp center)

local instance : NormedAddCommGroup (V S hS hAb anchor →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (V S hS hAb anchor →L[ℝ] AdjointModel) :=
  ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (AdjointModel →L[ℝ] V S hS hAb anchor) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (AdjointModel →L[ℝ] V S hS hAb anchor) :=
  ContinuousLinearMap.toNormedSpace

def regularEquiv (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet) :
    AdjointModel ≃ₗᵢ[ℝ] V S hS hAb anchor :=
  (regularIsometry x d S hS hAb anchor hR p (A.sourcePoint u hu hr)
    (A.sourcePoint_in_end u hu hr) (A.capPoint u hu hr)).symm

theorem regularEquiv_apply (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet)
    (v : AdjointModel) :
    regularEquiv hS hAb anchor hR A u hu hr v =
      regularInverseOperator x d S hS hAb anchor hR p (A.gauge.symm u) (A.capPoint u hu hr) v :=
  (regularInverseOperator_apply x d S hS hAb anchor hR p (A.sourcePoint u hu hr)
    (A.sourcePoint_in_end u hu hr) (A.capPoint u hu hr) v).symm

theorem regularEquiv_inverse_apply (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet)
    (v : V S hS hAb anchor) :
    (regularEquiv hS hAb anchor hR A u hu hr).symm v =
      regularOperator x d S hS hAb anchor hR p (A.gauge.symm u) (A.capPoint u hu hr) v :=
  regularIsometry_apply x d S hS hAb anchor hR p (A.sourcePoint u hu hr)
    (A.sourcePoint_in_end u hu hr) (A.capPoint u hu hr) v

def raw (u : E4) : AdjointModel →L[ℝ] V S hS hAb anchor := by
  classical
  exact if h : u ∈ A.base.source ∧ u ∈ A.regularSet then
    (regularEquiv hS hAb anchor hR A u h.1 h.2).toContinuousLinearEquiv.toContinuousLinearMap
    else (initialFrame S hS hAb anchor).toContinuousLinearEquiv.toContinuousLinearMap

theorem raw_regular (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet) :
    raw hS hAb anchor hR A u =
      regularInverseOperator x d S hS hAb anchor hR p (A.gauge.symm u) (A.capPoint u hu hr) := by
  classical
  rw [raw, dite_eq_left ⟨hu,hr⟩]
  apply ContinuousLinearMap.ext
  intro v
  exact regularEquiv_apply hS hAb anchor hR A u hu hr v

theorem regularSet_open : IsOpen A.regularSet :=
  isOpen_ne.preimage (normalProjection.continuous.comp A.gauge.symm.continuous)

theorem parameter_cap_eq (b : incomingComplementOpen) (u : E4)
    (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet)
    (hq : A.base u ∈ (incoming1035RegularParameter center b).source) :
    incoming1035RegularParameter center b (A.base u) = A.capPoint u hu hr := by
  apply Subtype.ext
  exact (incoming1035_parameter_slots center b (A.base u) hq).1

theorem local_regular_exists (z : E4) (hz : z ∈ A.base.source) (hr : z ∈ A.regularSet) :
    ∃ G : LocalFibreExtension A.base.source A.regularSet (raw hS hAb anchor hR A) z,
      ContDiffOn ℝ ∞ (fun u => (G.equiv u).symm.toContinuousLinearEquiv.toContinuousLinearMap)
        G.domain := by
  classical
  obtain ⟨b,hb⟩ := incoming1035_regular_source center (A.base z)
    (A.target (A.base.map_source hz)) (A.capPoint z hz hr).property
  let Q := incoming1035RegularParameter center b
  have nearP : ∀ᶠ u in 𝓝 z, u ∈ A.base.source := A.base.open_source.mem_nhds hz
  have nearR : ∀ᶠ u in 𝓝 z, u ∈ A.regularSet := (regularSet_open A).mem_nhds hr
  have nearQ : ∀ᶠ u in 𝓝 z, A.base u ∈ Q.source :=
    (A.base.continuousAt hz).preimage_mem_nhds (Q.open_source.mem_nhds hb)
  obtain ⟨U,sub,oU,zU⟩ := mem_nhds_iff.mp (nearP.and (nearR.and nearQ))
  let E : E4 → AdjointModel ≃ₗᵢ[ℝ] V S hS hAb anchor := fun u =>
    if h : u ∈ U then regularEquiv hS hAb anchor hR A u (sub h).1 (sub h).2.1
    else initialFrame S hS hAb anchor
  have Eread (u : E4) (hu : u ∈ U) :
      (E u).toContinuousLinearEquiv.toContinuousLinearMap =
        regularInverseOperator x d S hS hAb anchor hR p (A.gauge.symm u) (Q (A.base u)) := by
    apply ContinuousLinearMap.ext
    intro v
    change E u v = _
    dsimp only [E]
    rw [dite_eq_left hu, regularEquiv_apply, parameter_cap_eq A b u (sub hu).1 (sub hu).2.1 (sub hu).2.2]
  have Iread (u : E4) (hu : u ∈ U) :
      (E u).symm.toContinuousLinearEquiv.toContinuousLinearMap =
        regularOperator x d S hS hAb anchor hR p (A.gauge.symm u) (Q (A.base u)) := by
    apply ContinuousLinearMap.ext
    intro v
    change (E u).symm v = _
    dsimp only [E]
    rw [dite_eq_left hu, regularEquiv_inverse_apply,
      parameter_cap_eq A b u (sub hu).1 (sub hu).2.1 (sub hu).2.2]
  have Qsmooth (u : E4) (hu : u ∈ U) :
      ContMDiffAt (𝓡 4) (𝓡 4) ∞ (fun y => Q (A.base y)) u :=
    (Q.contMDiffOn_toFun.contMDiffAt (Q.open_source.mem_nhds (sub hu).2.2)).comp u
      ((A.smooth.contDiffAt (A.base.open_source.mem_nhds (sub hu).1)).contMDiffAt)
  have smooth : ContDiffOn ℝ ∞
      (fun u => (E u).toContinuousLinearEquiv.toContinuousLinearMap) U := by
    intro u hu
    have hs := regularInverseOperator_contDiffAt x d S hS hAb anchor hR p
      A.gauge.symm (fun y => Q (A.base y)) u (A.sourcePoint u (sub hu).1 (sub hu).2.1).property
      (A.sourcePoint_in_end u (sub hu).1 (sub hu).2.1) A.gauge.symm.contDiff.contDiffAt (Qsmooth u hu)
    have he : (fun y => (E y).toContinuousLinearEquiv.toContinuousLinearMap) =ᶠ[𝓝 u]
        (fun y => regularInverseOperator x d S hS hAb anchor hR p (A.gauge.symm y) (Q (A.base y))) := by
      filter_upwards [oU.mem_nhds hu] with y hy
      exact Eread y hy
    exact (hs.congr_of_eventuallyEq he).contDiffWithinAt
  have inverse : ContDiffOn ℝ ∞
      (fun u => (E u).symm.toContinuousLinearEquiv.toContinuousLinearMap) U := by
    intro u hu
    have hs := regularOperator_contDiffAt x d S hS hAb anchor hR p
      A.gauge.symm (fun y => Q (A.base y)) u (A.sourcePoint u (sub hu).1 (sub hu).2.1).property
      (A.sourcePoint_in_end u (sub hu).1 (sub hu).2.1) A.gauge.symm.contDiff.contDiffAt (Qsmooth u hu)
    have he : (fun y => (E y).symm.toContinuousLinearEquiv.toContinuousLinearMap) =ᶠ[𝓝 u]
        (fun y => regularOperator x d S hS hAb anchor hR p (A.gauge.symm y) (Q (A.base y))) := by
      filter_upwards [oU.mem_nhds hu] with y hy
      exact Iread y hy
    exact (hs.congr_of_eventuallyEq he).contDiffWithinAt
  refine ⟨⟨U,oU,zU,fun _ hu => (sub hu).1,E,smooth,?_⟩,inverse⟩
  intro u hu hreg
  rw [raw_regular hS hAb anchor hR A u (sub hu).1 hreg, Eread u hu,
    parameter_cap_eq A b u (sub hu).1 hreg (sub hu).2.2]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedIncomingRegular
