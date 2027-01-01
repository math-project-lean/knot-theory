import Selected1042AllRegularDictionary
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
namespace GG08Reentry1042
open SourceActualCapProjectionMetric001
open GG08Reentry1033 Filter SourceCapPuncturedProjection SourceActualCapEvenlyCovered

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983
open Geometry.GG02.Reentry1002 Geometry.GG02.OutgoingFields809

open GG08Reentry1031 GG08Reentry1039

open GG08Reentry1034 Geometry.GG02.NormalizedFamily809

open GG08Reentry1037 GG08Reentry1038 GG08Reentry1040 GG08Reentry1041

open Geometry.GG02.Reentry1025
set_option allowUnsafeReducibility true in
attribute [local reducible] GG07Data.native GG07Data.charts

theorem selected1042_arrow_regular_covariance (hn : 0 < n) (hS : S.GeometryConditions) (k : Circle)
 (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
 (σ : Measure (CapFilledCarrier x d n)) (ν : Measure ClosedBall4)
 (W : TopologicalSpace.Opens (CapFilledCarrier x d n)) (V : TopologicalSpace.Opens ClosedBall4)
 (phys : ActualOutgoingPhysicalTuple x d n S hn k g σ ν W V)
 (D : GG07Data x d n S hn) (a : D.native.Arrow) (z : E4)
 (hz : z ∈ D.native.arrowDomain a)
 (reg : D.native.projection (D.native.sourceChart a) z ∉ actualTwoCapDivisor x d S.completion) :
 let := S.completion.ambientCharts
 let := S.completion.ambientManifold
 let := S.completion.ambientT2
 let := capFilledChartedSpace x d n hn
 let := capFilledIsManifold x d n hn
 ∀ gX : SmoothMetric (n := 4) (ActualTwoCapComplement x d S.completion),
 ActualSameCapMetricRestrictions x d n S hn g D.charts.beta gX → ∀ u v : E4,
 selected1034Tensor x d n S hn g D (D.native.targetChart a) (D.native.arrow a z)
  (D.native.derivative a z u) (D.native.derivative a z v) =
 selected1034Tensor x d n S hn g D (D.native.sourceChart a) z u v := by
 let := S.completion.ambientCharts
 let := S.completion.ambientManifold
 let := S.completion.ambientT2
 let := capFilledChartedSpace x d n hn
 let := capFilledIsManifold x d n hn
 dsimp only
 intro gX res u v
 have src := D.native.arrowDomain_subset a hz
 have tgt := D.native.arrow_mem a z hz
 have rg : D.native.projection (D.native.targetChart a) (D.native.arrow a z) ∉ actualTwoCapDivisor x d S.completion := by
  rw [D.native.arrow_projection a z hz]
  exact reg
 obtain ⟨P,Q,zP,zQ,rP,rQ,germ,chain⟩ := gg08_1025_actual_regular_dictionary x d n S hn D a z hz reg
 have source := selected1042_all_regular_dictionary x d n S hn hS k g σ ν W V phys D
  (D.native.sourceChart a) z src reg gX res P zP rP u v
 have target := selected1042_all_regular_dictionary x d n S hn hS k g σ ν W V phys D
  (D.native.targetChart a) (D.native.arrow a z) tgt rg gX res Q zQ rQ
  (D.native.derivative a z u) (D.native.derivative a z v)
 have same : gX.tensor (P z) (mfderiv (𝓡 4) (𝓡 4) P z u) (mfderiv (𝓡 4) (𝓡 4) P z v) =
  gX.tensor (Q (D.native.arrow a z))
   (mfderiv (𝓡 4) (𝓡 4) Q (D.native.arrow a z) (D.native.derivative a z u))
   (mfderiv (𝓡 4) (𝓡 4) Q (D.native.arrow a z) (D.native.derivative a z v)) := by
  rw [germ.self_of_nhds,chain]
  rfl
 exact target.symm.trans (same.symm.trans source)
#print axioms selected1042_arrow_regular_covariance
end GG08Reentry1042
end KnotHolonomy.ContractRevision20261117.SourceForward0306
