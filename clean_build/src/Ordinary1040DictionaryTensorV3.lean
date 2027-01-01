import Ordinary1040LocalMetricV2

set_option maxHeartbeats 8000000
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
namespace GG08Reentry1040
open GG08Reentry1030 Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Repair809 SourceSmoothMetricQuadratic

open GG08Reentry1031 Geometry.GG02.Reentry983

open Geometry.GG02.NormalizedFamily809

open GG08Reentry1032 GG08Reentry1033 Geometry.GG02.Reentry984

open Filter

theorem ordinary1040_dictionary_tensor (hn : 0 < n) (β : ℝ)
 (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
 (q : capAttachmentOriginalPiece x d S.completion)
 (v : (retained949RegularChart x d n S q).domain) (z : E4)
 (hz : z ∈ (retained809OrdinaryNormalizedChart x d n S β q v).domain) :
 let := S.completion.ambientCharts
 let := S.completion.ambientManifold
 let := S.completion.ambientT2
 let := capFilledChartedSpace x d n hn
 let := capFilledIsManifold x d n hn
 ∀ gX : SmoothMetric (n := 4) (ActualTwoCapComplement x d S.completion),
 ActualSameCapMetricRestrictions x d n S hn g β gX →
 ∀ P : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 (ActualTwoCapComplement x d S.completion) ∞,
 z ∈ P.source →
 (∀ t ∈ P.source, t ∈ (retained809OrdinaryNormalizedChart x d n S β q v).domain →
  (P t).val = (retained809OrdinaryNormalizedChart x d n S β q v).projection t) →
 ∀ u w : E4, gX.tensor (P z) (mfderiv (𝓡 4) (𝓡 4) P z u) (mfderiv (𝓡 4) (𝓡 4) P z w) =
 ordinary1032NormalizedTensor x d n S q v z u w := by
 let := S.completion.ambientCharts
 let := S.completion.ambientManifold
 let := S.completion.ambientT2
 let := capFilledChartedSpace x d n hn
 let := capFilledIsManifold x d n hn
 dsimp only
 intro gX res P zp post u w
 obtain ⟨l,U,oU,zU,hl,postl,eq⟩ := ordinary1040_dictionary_lift x d n S β q v z hz P zp post
 let I := retainedOriginalComplementInclusion x d S.completion β
 let C := retainedPieceDiffeomorph x d S.completion β (l z)
 have ce : (C : retainedOriginalComplementOpen x d S.completion β → ActualTwoCapComplement x d S.completion) = I :=
  funext (retainedPieceDiffeomorph_apply x d S.completion β (l z))
 have hi : MDifferentiableAt (𝓡 4) (𝓡 4) I (l z) := by
  rw [←ce]
  exact (C.contMDiffOn_toFun.contMDiffAt (C.open_source.mem_nhds
   (retainedPieceDiffeomorph_mem_source x d S.completion β (l z) (l z)))).mdifferentiableAt (by simp)
 have germ : (P : E4 → ActualTwoCapComplement x d S.completion) =ᶠ[𝓝 z] I ∘ l := by
  filter_upwards [oU.mem_nhds zU] with t ht
  exact eq t ht
 have der := germ.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
 rw [mfderiv_comp z hi hl] at der
 rw [germ.self_of_nhds,der]
 exact ordinary1040_local_metric x d n S hn β g q v z l U oU zU hz.1 postl hl gX res u w
#print axioms ordinary1040_dictionary_tensor
end GG08Reentry1040
end KnotHolonomy.ContractRevision20261117.SourceForward0306
