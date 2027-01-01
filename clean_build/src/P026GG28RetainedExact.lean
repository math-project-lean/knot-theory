import P026GG28RetainedGlue

noncomputable section
set_option autoImplicit false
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




namespace P026GG28RetainedExact
open P026GG28RetainedGlobal P026GG28RetainedGlue P026GG28RetainedFibre
open P026GG28RetainedExtension GG28Construction

variable {x d n S} {hn : 0 < n} {β : ℝ} {p q : Completion.Surface d.disk}
  {bp : retained949Domain x d n S p} {bq : retained949Domain x d n S q}

/-- The glued global transition is locally the SAME original native overlap
followed by the SAME original target isotropy that lifts the base arrow. -/
theorem locally_original (A : FixedArrow x d n S hn β p q bp bq)
    (z : E4) (hz : z ∈ A.base.source) :
    ∃ (F : OrbifoldTransition S.bundle (S.atlas.charts p) (S.atlas.charts q))
      (k : ZMod n) (U : Set E4),
      IsOpen U ∧ z ∈ U ∧ U ⊆ A.base.source ∧
      (∀ u ∈ U, A.sourceGauge.symm u ∈ F.change.source) ∧
      (∀ u ∈ U, A.targetGauge.symm (A.base u) =
        deckCoordinates n (k.val : ℤ) (F.change (A.sourceGauge.symm u))) ∧
      (∀ u ∈ U, A.transition u = representative x d n S p q F k A.sourceGauge u) := by
  obtain ⟨F,k,U,oU,zU,sub,src,base⟩ := retained_local_original_reference
    x d n S hn β p q bp bq A.base A.smooth A.source A.target A.projection z hz
  let E := representative x d n S p q F k A.sourceGauge
  have sm := (representative_smooth x d n S p q F k A.sourceGauge U src).1
  have read : ∀ u ∈ U, u ∈ A.regularSet →
      (E u).toContinuousLinearEquiv.toContinuousLinearMap = A.raw u := by
    intro u hu hr
    let r := A.regularPair u (sub hu) hr
    rw [A.raw_regular u (sub hu) hr r]
    apply ContinuousLinearMap.ext
    intro a
    change E u a = physicalComparison x d n S p q A.sourceGauge A.targetGauge A.base u r a
    rw [physicalComparison_apply]
    have h := representative_actual x d n S p q F k A.sourceGauge A.targetGauge A.base
      U src base u hu r.source r.target r.source_value r.target_value r.base_eq
      (((S.atlas.charts p).fiberIsometry r.source).symm a)
    simpa only [LinearIsometryEquiv.apply_symm_apply] using h
  let G : LocalFibreExtension A.base.source A.regularSet A.raw z :=
    ⟨U,oU,zU,sub,E,sm,read⟩
  exact ⟨F,k,U,oU,zU,sub,src,base,fun u hu => A.transition_eq_local G u hu⟩

#print axioms locally_original
end P026GG28RetainedExact
end KnotHolonomy.ContractRevision20261117.SourceForward0306
