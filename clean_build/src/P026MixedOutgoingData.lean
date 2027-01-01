import P026MixedOutgoingDataBase

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOutgoingData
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

open P026GG28RetainedGlobal Filter

/-- A generic incidence record; its specialization below retains the exact
original source, seam, coordinates and physical point maps. -/
structure RegularIncidence {Z W B C : Type*}
    (sourceCoordinate : Z → E4) (capCoordinate : W → C)
    (sourceBase : Z → B) (targetBase : W → B) (s : E4) (t : C) where
  source : Z
  seam : W
  source_value : sourceCoordinate source = s
  target_value : capCoordinate seam = t
  base_eq : targetBase seam = sourceBase source

namespace FixedArrow
variable {x d n S} {hn : 0 < n} {β : ℝ} {p : Completion.Surface d.disk}
  {bp : retained949Domain x d n S p} {q : actual962FullPiece x d n}
  (A : FixedArrow x d n S hn β p bp q)

abbrev RegularPair (u : E4) :=
  RegularIncidence (fun z : OffAxisSource n (S.atlas.charts p).chart => z.val)
    (fun b : regularInterior x d n => b.val.val.2)
    (coverPoint n (S.atlas.charts p).chart)
    (fun b : regularInterior x d n => (actualGG24FromRegularSeam x d n S.completion b).val.2.val)
    (A.gauge.symm u) (A.capPoint u)


theorem regularPair_exists (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet) :
    Nonempty (A.RegularPair u) := by
  obtain ⟨b, hc, hb, _below⟩ := A.parameter_exists u hu
  let s : ActualOutgoingFilledSeam x d n := ⟨(b, A.capPoint u), hc⟩
  have reg : b.1 ∉ range d.representative := by
    intro knot
    have branch : s.val.2 ∈ range (capBranchInclusion x d n) :=
      (capBranchedProjection_divisor_iff x d n _).mp (by
        rw [s.property]
        exact (collarKnot_divisor x d _).mpr knot)
    have old := (actualOutgoingFilledOriginal_axis_iff x d S.completion n s).mpr branch
    change originalCollarAmbient x d S.completion true b ∈ range (Completion.surfaceMap d.disk) at old
    rw [← hb] at old
    exact (coverPoint n (S.atlas.charts p).chart (A.sourcePoint u hu hr)).property old
  refine ⟨⟨A.sourcePoint u hu hr, ⟨s, reg⟩, rfl, rfl, ?_⟩⟩
  apply Subtype.ext
  exact hb.symm


theorem regularPair_unique (u : E4) (r t : A.RegularPair u) : r = t := by
  cases r with
  | mk zr sr hzr hsr her =>
    cases t with
    | mk zt st hzt hst het =>
      have ez : zr = zt := Subtype.ext (hzr.trans hzt.symm)
      have es : sr = st := Subtype.ext
        (outgoing779_original_cap_component_injective x d n (hsr.trans hst.symm))
      subst zt
      subst st
      rfl

def regularPair (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ A.regularSet) : A.RegularPair u :=
  Classical.choice (A.regularPair_exists u hu hr)

end FixedArrow
#print axioms FixedArrow.regularPair_exists
#print axioms FixedArrow.regularPair_unique
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOutgoingData
