import P026GG29OrdinaryBundle
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option linter.style.haveILetI false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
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
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G


open Geometry.GG02 SourceActualCapEvenlyCovered
open scoped ENNReal
open SourceActualIncomingBallNative001
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩


open GG09Selected1061
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809

open SourceCornerChartMeasure

open GG08Reentry1031

open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry987
open Geometry.GG02.OriginalBeta809 GG08Reentry1029

open Geometry.GG02.Reentry996 Geometry.GG13 Geometry.GG17
open KnotHolonomy.ContractRevision20261109 SourceFiniteFourier SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)





set_option maxRecDepth 4096





namespace P026GG29Ordinary
open P026FullBundle P026FullFamilyGroupoid Geometry.GG02.NormalizedFamily809 GG28Construction
variable {x d n S} {hn : 0 < n} {D7 : GG07Data x d n S hn}
  (D : Family x d n S hn D7.charts.beta)

namespace Patch
variable (P Q : Patch D7)

theorem point_read (y : ActualTwoCapComplement x d S.completion) (hy : y ∈ P.map.target) :
    D7.native.projection P.index (P.map.symm y) = y.val := by
  exact (P.projection _ (P.map.map_target hy)).symm.trans
    (congrArg (fun t : ActualTwoCapComplement x d S.completion => t.val)
      (show P.map (P.map.symm y) = y from P.map.right_inv hy))

theorem arrow_same_point
    (A : Arrow x d n S hn D7.charts.beta
      (D7.charts.finite.index P.index) (D7.charts.finite.index Q.index))
    (u : E4) (hu : u ∈ A.base.source) (hP : u ∈ P.map.source)
    (hQ : A.base u ∈ Q.map.source) : Q.map (A.base u) = P.map u := by
  apply Subtype.ext
  have h : D7.native.projection Q.index (A.base u) = D7.native.projection P.index u :=
    A.projection u hu
  exact (Q.projection _ hQ).trans (h.trans (P.projection u hP).symm)

/-- The ordinary transition on a local dictionary overlap is exactly any
actual full arrow through these branches; this is proved from genuine
projection readback and the already established full groupoid equations. -/
theorem overlap_transition
    (A : Arrow x d n S hn D7.charts.beta
      (D7.charts.finite.index P.index) (D7.charts.finite.index Q.index))
    (u : E4) (hu : u ∈ A.base.source) (hP : u ∈ P.map.source)
    (hQ : A.base u ∈ Q.map.source) :
    D.E (P.overlap Q) u = D.E A u := by
  have hsame := P.arrow_same_point Q A u hu hP hQ
  have hPQ : u ∈ (P.overlap Q).base.source := by
    refine ⟨hP, ?_⟩
    change P.map u ∈ Q.map.target
    rw [← hsame]
    exact Q.map.map_source hQ
  have hQQ : A.base u ∈ (Q.overlap Q).base.source := ⟨hQ,Q.map.map_source hQ⟩
  have hc : BaseComp x d n S A (Q.overlap Q) (P.overlap Q) := by
    intro t hC hA hB
    have hQt : A.base t ∈ Q.map.source := hB.1
    have he := P.arrow_same_point Q A t hA hC.1 hQt
    have he' : (P.overlap Q).base t = A.base t := by
      change Q.map.symm (P.map t) = A.base t
      exact (congrArg (fun y => Q.map.symm y) he).symm.trans (Q.map.left_inv hQt)
    exact he'.trans (Q.overlap_self (A.base t) hB).symm
  have he := D.compose A (Q.overlap Q) (P.overlap Q) hc u hPQ hu hQQ
  rw [D.identity (Q.overlap Q) Q.overlap_self (A.base u) hQQ] at he
  exact he.trans (by ext v; rfl)

theorem coordinateChange_arrow
    (A : Arrow x d n S hn D7.charts.beta
      (D7.charts.finite.index P.index) (D7.charts.finite.index Q.index))
    (u : E4) (hu : u ∈ A.base.source) (hP : u ∈ P.map.source)
    (hQ : A.base u ∈ Q.map.source) :
    coordinateChange D P Q (P.map u) = D.E A u := by
  change D.E (P.overlap Q) (P.map.symm (P.map u)) = _
  have he : P.map.symm (P.map u) = u := P.map.left_inv hP
  rw [he]
  exact P.overlap_transition D Q A u hu hP hQ
end Patch

variable (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle)

theorem fibreReadout_actual_arrow (P Q : Patch D7)
    (A : Arrow x d n S hn D7.charts.beta
      (D7.charts.finite.index P.index) (D7.charts.finite.index Q.index))
    (u : E4) (hu : u ∈ A.base.source) (hP : u ∈ P.map.source)
    (hQ : A.base u ∈ Q.map.source)
    (v : selectedFibre x d n S hS hAb anchor hn D7 P.index) :
    fibreReadout D hS hAb anchor Q (P.map u)
      ((selectedCoordinates x d n S hS hAb anchor hn D7 Q.index).symm
        (D.E A u (selectedCoordinates x d n S hS hAb anchor hn D7 P.index v))) =
      fibreReadout D hS hAb anchor P (P.map u) v := by
  have hyQ : P.map u ∈ Q.map.target := by
    rw [← P.arrow_same_point Q A u hu hP hQ]
    exact Q.map.map_source hQ
  have h := fibreReadout_compatible D hS hAb anchor P Q (P.map u)
    (P.map.map_source hP) hyQ v
  change fibreReadout D hS hAb anchor Q (P.map u)
    ((selectedCoordinates x d n S hS hAb anchor hn D7 Q.index).symm
      (coordinateChange D P Q (P.map u)
        (selectedCoordinates x d n S hS hAb anchor hn D7 P.index v))) = _ at h
  rw [P.coordinateChange_arrow D Q A u hu hP hQ] at h
  exact h

#print axioms Patch.overlap_transition
#print axioms fibreReadout_actual_arrow
end P026GG29Ordinary
end KnotHolonomy.ContractRevision20261117.SourceForward0306
