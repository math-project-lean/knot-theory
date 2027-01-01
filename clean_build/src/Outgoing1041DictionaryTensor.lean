import Outgoing1041DictionaryLift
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
namespace GG08Reentry1041
open SourceActualCapProjectionMetric001
open GG08Reentry1033 Filter SourceCapPuncturedProjection SourceActualCapEvenlyCovered

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983
open Geometry.GG02.Reentry1002 Geometry.GG02.OutgoingFields809

open GG08Reentry1031 GG08Reentry1039

theorem outgoing1041_dictionary_tensor (hn : 0 < n) (β : ℝ) (k : Circle)
 (g : ∀ _z : CapFilledCarrier x d n, E4 →L[ℝ] E4 →L[ℝ] ℝ)
 (σ : Measure (CapFilledCarrier x d n)) (ν : Measure ClosedBall4)
 (W : TopologicalSpace.Opens (CapFilledCarrier x d n)) (V : TopologicalSpace.Opens ClosedBall4)
 (phys : ActualOutgoingPhysicalTuple x d n S hn k g σ ν W V)
 (q : actual962FullPiece x d n) (z : E4)
 (hz : z ∈ (outgoing809NormalizedChart x d n S hn q).domain)
 (reg : (outgoing809NormalizedChart x d n S hn q).projection z ∉ actualTwoCapDivisor x d S.completion) :
 let := S.completion.ambientCharts
 let := S.completion.ambientManifold
 let := capFilledChartedSpace x d n hn
 let := capFilledIsManifold x d n hn
 ∀ gX : SmoothMetric (n := 4) (ActualTwoCapComplement x d S.completion),
 ActualSameCapMetricRestrictions x d n S hn g β gX →
 ∀ P : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 (ActualTwoCapComplement x d S.completion) ∞,
 z ∈ P.source →
 (∀ t ∈ P.source, t ∈ (outgoing809NormalizedChart x d n S hn q).domain →
  (P t).val = (outgoing809NormalizedChart x d n S hn q).projection t) →
 ∀ u v : E4, gX.tensor (P z) (mfderiv (𝓡 4) (𝓡 4) P z u) (mfderiv (𝓡 4) (𝓡 4) P z v) =
 outgoing1031Tensor x d n S hn g q z u v := by
 let := S.completion.ambientCharts
 let := S.completion.ambientManifold
 let := capFilledChartedSpace x d n hn
 let := capFilledIsManifold x d n hn
 dsimp only
 intro gX res P zp post u v
 let a := actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center
 let r := (retained950NativeGauge a).symm
 let j := actual962Chart x d n hn q
 let c := j ∘ r
 obtain ⟨l,U,oU,zU,hl,postl,eq⟩ := outgoing1041_dictionary_lift x d n S hn q z hz reg P zp post
 let I := outgoingComplementInclusion x d S.completion
 let C := outgoingPieceDiffeomorph x d S.completion (l z)
 have ce : (C : outgoingComplementOpen x d → ActualTwoCapComplement x d S.completion) = I :=
  funext (outgoingPieceDiffeomorph_apply x d S.completion (l z))
 have hi : MDifferentiableAt (𝓡 4) (𝓡 4) I (l z) := by
  rw [←ce]
  exact (C.contMDiffOn_toFun.contMDiffAt (C.open_source.mem_nhds
   (outgoingPieceDiffeomorph_mem_source x d S.completion (l z) (l z)))).mdifferentiableAt (by simp)
 have germ : (P : E4 → ActualTwoCapComplement x d S.completion) =ᶠ[𝓝 z] I ∘ l := by
  filter_upwards [oU.mem_nhds zU] with t ht
  exact eq t ht
 have der := germ.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
 rw [mfderiv_comp z hi hl] at der
 let e := Geometry.GG02.Repair809.outgoing870InverseChartPartial x d n hn (actual962Interior x d n hn q)
 have js : r z ∈ e.source := raw1031_source x d n S hn q (r z) hz.1
 have hj : MDifferentiableAt (𝓡 4) (𝓡∂4) j (r z) :=
  (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds js)).mdifferentiableAt (by simp)
 have hr : MDifferentiableAt (𝓡 4) (𝓡 4) r z := r.differentiableAt.mdifferentiableAt
 have hc : MDifferentiableAt (𝓡 4) (𝓡∂4) c z := hj.comp z hr
 have rc : c z ∈ range (capCoverInclusion x d n) := (outgoing1041_actual_regular_piece x d n S hn q z hz reg).1
 have original := outgoing1039_actual_local_slots x d n S hn β k g σ ν W V phys c l U oU z zU rc postl
   gX res hc hl u v
 have dc := mfderiv_comp z hj hr
 have dr : mfderiv (𝓡 4) (𝓡 4) r z = r.toContinuousLinearMap := by
  rw [mfderiv_eq_fderiv]
  exact r.hasFDerivAt.fderiv
 rw [dc,dr] at original
 rw [germ.self_of_nhds,der]
 exact original.trans (outgoing1031Tensor_apply x d n S hn g q z u v).symm
#print axioms outgoing1041_dictionary_tensor
end GG08Reentry1041
end KnotHolonomy.ContractRevision20261117.SourceForward0306
