import P026MixedOutgoingBase
import P026MixedOutgoingSelection
import P026MixedOutgoingRegularSmooth
import P026MixedOutgoingAxisGlue

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOutgoingGlue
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


include g D5 hPositive D20

theorem local_exists (z : E4) (hz : z ∈ A.base.source) :
    ∃ G : LocalFibreExtension A.base.source A.regularSet (raw hS hAb anchor A) z,
      ContDiffOn ℝ ∞ (fun u => (G.equiv u).symm.toContinuousLinearEquiv.toContinuousLinearMap)
        G.domain := by
  by_cases hr : z ∈ A.regularSet
  · exact P026MixedOutgoingRegularSmooth.local_regular_exists hS hAb anchor hPositive D20 A z hz hr
  · apply P026MixedOutgoingAxisGlue.local_axis_exists g D5 hS hAb hPositive anchor D20 A z hz
    apply (retained996_axis x d n S hn β p bp z (A.source hz)).mpr
    apply (GG13.normalProjection_eq_zero_iff _).mp
    exact not_not.mp hr

theorem germs (z : E4) (hz : z ∈ A.base.source) :
    Nonempty (LocalFibreExtension A.base.source A.regularSet (raw hS hAb anchor A) z) :=
  ⟨(local_exists g D5 hS hAb hPositive anchor D20 A z hz).choose⟩

/-- The entire actual retained–outgoing arrow, uniquely forced by its
original physical fibre readback on the dense ordinary locus. -/
def transition (u : E4) : AdjointModel ≃ₗᵢ[ℝ] V S hS hAb anchor :=
  glueFibreExtension A.base.source A.regularSet (raw hS hAb anchor A)
    (initialFrame S hS hAb anchor) (germs g D5 hS hAb hPositive anchor D20 A) u

theorem transition_eq_local {z : E4}
    (G : LocalFibreExtension A.base.source A.regularSet (raw hS hAb anchor A) z)
    (u : E4) (hu : u ∈ G.domain) :
    transition g D5 hS hAb hPositive anchor D20 A u = G.equiv u :=
  glueFibreExtension_eq_local _ _ _ _ _ (fun _ _ => A.regularSet_dense _) G u hu

theorem transition_smooth :
    ContDiffOn ℝ ∞ (fun u => (transition g D5 hS hAb hPositive anchor D20 A u
      ).toContinuousLinearEquiv.toContinuousLinearMap) A.base.source :=
  glueFibreExtension_smooth _ _ _ _ _ (fun _ _ => A.regularSet_dense _)

theorem transition_inverse_smooth :
    ContDiffOn ℝ ∞ (fun u => (transition g D5 hS hAb hPositive anchor D20 A u
      ).symm.toContinuousLinearEquiv.toContinuousLinearMap) A.base.source := by
  intro z hz
  obtain ⟨G,inv⟩ := local_exists g D5 hS hAb hPositive anchor D20 A z hz
  have eqnear : (fun u => (transition g D5 hS hAb hPositive anchor D20 A u
      ).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      =ᶠ[𝓝 z] (fun u => (G.equiv u).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
    filter_upwards [G.open_domain.mem_nhds G.mem_domain] with u hu
    rw [transition_eq_local g D5 hS hAb hPositive anchor D20 A G u hu]
  exact ((inv.contDiffAt (G.open_domain.mem_nhds G.mem_domain)).congr_of_eventuallyEq
    eqnear).contDiffWithinAt

theorem transition_regular (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet) :
    transition g D5 hS hAb hPositive anchor D20 A u = regularEquiv hS hAb anchor A u hu hr := by
  have he := glueFibreExtension_regular A.base.source A.regularSet (raw hS hAb anchor A)
    (initialFrame S hS hAb anchor) (germs g D5 hS hAb hPositive anchor D20 A) u hu hr
  rw [raw_regular hS hAb anchor A u hu hr] at he
  apply LinearIsometryEquiv.ext
  intro v
  exact congrArg (fun f : AdjointModel →L[ℝ] V S hS hAb anchor => f v) he

theorem transition_inverse_physical (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet)
    (r : A.RegularPair u) (v : V S hS hAb anchor) :
    HEq (regularFrame x d n S hS hAb anchor r.seam v)
      (((S.atlas.charts p).fiberIsometry r.source).symm
        ((transition g D5 hS hAb hPositive anchor D20 A u).symm v)) := by
  have eqr : r = A.regularPair u hu hr := A.regularPair_unique u r (A.regularPair u hu hr)
  subst r
  rw [transition_regular g D5 hS hAb hPositive anchor D20 A u hu hr]
  exact regularEquiv_read hS hAb anchor A u hu hr v

#print axioms transition_smooth
#print axioms transition_inverse_smooth
#print axioms transition_inverse_physical
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOutgoingGlue
