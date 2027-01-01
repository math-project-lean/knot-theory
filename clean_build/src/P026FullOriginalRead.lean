import P026FullArrow
noncomputable section
set_option autoImplicit false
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


namespace P026FullOriginalRead
open P026Ordinary Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre

/-- An original complement point read through the actual original-piece
inclusion into the unchanged coarse two-cap carrier. -/
def OriginalLift (y : ActualTwoCapAttachment x d S.completion)
    (q : Complement S.completion) : Prop :=
  ∃ r : capAttachmentOriginalPiece x d S.completion,
    r.val = q.val ∧ rightInclusion (actualTwoCapOverlap x d S.completion) r = y

theorem originalLift_unique {y : ActualTwoCapAttachment x d S.completion}
    {q r : Complement S.completion}
    (hq : OriginalLift x d n S y q) (hr : OriginalLift x d n S y r) : q = r := by
  obtain ⟨q', hq', pq⟩ := hq
  obtain ⟨r', hr', pr⟩ := hr
  have eq : q' = r' := rightInclusion_injective _ (pq.trans pr.symm)
  apply Subtype.ext
  exact hq'.symm.trans ((congrArg Subtype.val eq).trans hr')

/-- The original point is chosen from the coarse carrier alone.  The default
is the fixed original initial point and is irrelevant wherever OriginalLift
holds. -/
def originalPoint (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
    (y : ActualTwoCapAttachment x d S.completion) : Complement S.completion := by
  classical
  exact if h : ∃ q, OriginalLift x d n S y q then Classical.choose h
  else initialPoint S hS hAb anchor

theorem originalPoint_eq (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
    {y : ActualTwoCapAttachment x d S.completion} {q : Complement S.completion}
    (hq : OriginalLift x d n S y q) : originalPoint x d n S hS hAb anchor y = q := by
  classical
  have h : ∃ q, OriginalLift x d n S y q := ⟨q,hq⟩
  rw [originalPoint, dite_eq_left h]
  exact originalLift_unique x d n S (Classical.choose_spec h) hq

theorem originalPoint_lift (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
    {y : ActualTwoCapAttachment x d S.completion}
    (hy : ∃ q, OriginalLift x d n S y q) :
    OriginalLift x d n S y (originalPoint x d n S hS hAb anchor y) := by
  classical
  rw [originalPoint, dite_eq_left hy]
  exact Classical.choose_spec hy

theorem originalPoint_arrow (hS : S.GeometryConditions)
    (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle)
    {hn : 0 < n} {β : ℝ} {i j : Normalized809Index x d n S}
    (A : P026FullBundle.Arrow x d n S hn β i j) (u : E4) (hu : u ∈ A.base.source) :
    originalPoint x d n S hS hAb anchor ((normalized809Family x d n S hn β j).projection (A.base u)) =
      originalPoint x d n S hS hAb anchor ((normalized809Family x d n S hn β i).projection u) :=
  congrArg (originalPoint x d n S hS hAb anchor) (A.projection u hu)

theorem retained_lift (hn : 0 < n) (β : ℝ)
    (p : Completion.Surface d.disk) (a : retained949Domain x d n S p)
    (u : E4) (hu : u ∈ (retained809NormalizedChart x d n S hn β p a).domain)
    (z : OffAxisSource n (S.atlas.charts p).chart)
    (hz : z.val = (retained950NativeGauge (retained984Weight x d n S p a.val)).symm u) :
    OriginalLift x d n S ((retained809NormalizedChart x d n S hn β p a).projection u)
      (coverPoint n (S.atlas.charts p).chart z) := by
  obtain ⟨h, hπ, _inside, _gauge⟩ := retained996_readback x d n S hn β p a u hu
  refine ⟨⟨uniformizingMap S.completion n (S.atlas.charts p).chart
    ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm u), h.2⟩, ?_, ?_⟩
  · change uniformizingMap _ _ _ _ = uniformizingMap _ _ _ z.val
    rw [hz]
  · exact hπ.symm

theorem ordinary_lift (β : ℝ)
    (q : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain)
    (u : E4) (hu : u ∈ (retained809OrdinaryNormalizedChart x d n S β q a).domain) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    OriginalLift x d n S ((retained809OrdinaryNormalizedChart x d n S β q a).projection u)
      (ordinaryPoint x d S q a u) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  obtain ⟨_hs,r,hr,hπ⟩ := retained949_ordinary_parameter_readback x d n S q
    ((retained950NativeGauge (retained809OrdinaryWeight x d n S q a.val)).symm u) hu.1
  refine ⟨r, ?_, ?_⟩
  · exact hr.symm.trans (ordinaryPoint_val x d S β q a u hu).symm
  · exact hπ.symm

theorem noncap_lift (hn : 0 < n) (β : ℝ) (i : P026NoncapBundle.Index x d n S)
    (u : E4) (hu : u ∈ (P026NoncapBundle.chart x d n S hn β i).domain)
    (hr : u ∈ P026NoncapBundle.regularSet x d n S i) :
    ∃ q, OriginalLift x d n S ((P026NoncapBundle.chart x d n S hn β i).projection u) q := by
  rcases i with ⟨p,a⟩ | ⟨p,a⟩
  · obtain ⟨h, _hπ, _inside, _gauge⟩ := retained996_readback x d n S hn β p a u hu
    let z : OffAxisSource n (S.atlas.charts p).chart :=
      ⟨(retained950NativeGauge (retained984Weight x d n S p a.val)).symm u,
        by rw [GG13.actualOffAxisSource_eq]; exact ⟨h.1,hr⟩⟩
    exact ⟨coverPoint n (S.atlas.charts p).chart z, retained_lift x d n S hn β p a u hu z rfl⟩
  · letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    exact ⟨ordinaryPoint x d S p a u, ordinary_lift x d n S β p a u hu⟩

#print axioms originalPoint_eq
#print axioms noncap_lift
end P026FullOriginalRead
end KnotHolonomy.ContractRevision20261117.SourceForward0306
