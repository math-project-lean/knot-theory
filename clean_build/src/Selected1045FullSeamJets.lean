import Selected1043FullCovariance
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


open SourceActualIncomingMetricRestriction001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapDescent001 SourceActualIncomingNativeCapGauge001
namespace GG08Reentry1045
open SourceActualCapProjectionMetric001
open Filter SourceCapPuncturedProjection SourceActualCapEvenlyCovered

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983
open Geometry.GG02.Reentry1002 Geometry.GG02.OutgoingFields809

open GG08Reentry1031

open GG08Reentry1034 Geometry.GG02.NormalizedFamily809


set_option allowUnsafeReducibility true in
attribute [local reducible] GG07Data.native GG07Data.charts

open GG08Reentry1042

open GG08Reentry1029 GG08Reentry1043

def selected1045ArrowPullback (hn : 0 < n)
 (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
 (D : GG07Data x d n S hn) (a : D.native.Arrow) (z : E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
 bilinear1029Pullback (D.native.derivative a z).toContinuousLinearMap
  (selected1034Tensor x d n S hn g D (D.native.targetChart a) (D.native.arrow a z))

theorem selected1045_full_seam_jets (hn : 0 < n) (hS : S.GeometryConditions) (k : Circle)
 (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
 (σ : Measure (CapFilledCarrier x d n)) (ν : Measure ClosedBall4)
 (W : TopologicalSpace.Opens (CapFilledCarrier x d n)) (V : TopologicalSpace.Opens ClosedBall4)
 (phys : ActualOutgoingPhysicalTuple x d n S hn k g σ ν W V)
 (D : GG07Data x d n S hn) :
 let := S.completion.ambientCharts
 let := S.completion.ambientManifold
 let := S.completion.ambientT2
 let := capFilledChartedSpace x d n hn
 let := capFilledIsManifold x d n hn
 ∀ gX : SmoothMetric (n := 4) (ActualTwoCapComplement x d S.completion),
 ActualSameCapMetricRestrictions x d n S hn g D.charts.beta gX →
 ∀ a : D.native.Arrow,
 ContDiffOn ℝ ∞ (selected1045ArrowPullback x d n S hn g D a) (D.native.arrowDomain a) ∧
 ∀ z ∈ D.native.arrowDomain a, ∀ r : ℕ,
 iteratedFDeriv ℝ r (selected1045ArrowPullback x d n S hn g D a) z =
 iteratedFDeriv ℝ r (selected1034Tensor x d n S hn g D (D.native.sourceChart a)) z := by
 let := S.completion.ambientCharts
 let := S.completion.ambientManifold
 let := S.completion.ambientT2
 let := capFilledChartedSpace x d n hn
 let := capFilledIsManifold x d n hn
 dsimp only
 intro gX res a
 have eq : Set.EqOn (selected1045ArrowPullback x d n S hn g D a)
   (selected1034Tensor x d n S hn g D (D.native.sourceChart a)) (D.native.arrowDomain a) := by
  intro z hz
  ext u v
  exact selected1043_full_arrow_covariance x d n S hn hS k g σ ν W V phys D gX res a z hz u v
 refine ⟨((selected1034_full_metric x d n S hn hS k g σ ν W V phys D (D.native.sourceChart a)).1.mono
   (D.native.arrowDomain_subset a)).congr eq, ?_⟩
 intro z hz r
 have germ : selected1045ArrowPullback x d n S hn g D a =ᶠ[𝓝 z]
   selected1034Tensor x d n S hn g D (D.native.sourceChart a) := by
  filter_upwards [(D.native.arrowDomain_open a).mem_nhds hz] with y hy
  exact eq hy
 exact (germ.iteratedFDeriv ℝ r).self_of_nhds
#print axioms selected1045ArrowPullback
#print axioms selected1045_full_seam_jets
end GG08Reentry1045
end KnotHolonomy.ContractRevision20261117.SourceForward0306
