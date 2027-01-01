import Ordinary1040RegularPiece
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

theorem ordinary1040_dictionary_lift (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
 (v : (retained949RegularChart x d n S q).domain) (z : E4)
 (hz : z ∈ (retained809OrdinaryNormalizedChart x d n S β q v).domain) :
 let := S.completion.ambientCharts
 let := S.completion.ambientManifold
 let := S.completion.ambientT2
 ∀ P : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 (ActualTwoCapComplement x d S.completion) ∞,
 z ∈ P.source →
 (∀ t ∈ P.source, t ∈ (retained809OrdinaryNormalizedChart x d n S β q v).domain →
  (P t).val = (retained809OrdinaryNormalizedChart x d n S β q v).projection t) →
 let r := (retained950NativeGauge (retained809OrdinaryWeight x d n S q v.val)).symm
 ∃ (l : E4 → retainedOriginalComplementOpen x d S.completion β) (U : Set E4),
 IsOpen U ∧ z ∈ U ∧ MDifferentiableAt (𝓡 4) (𝓡 4) l z ∧
 (∀ t ∈ U, actualRetainedOriginalPoint x d n S β (l t) = ordinary1032Parameter x d n S q v (r t)) ∧
 (∀ t ∈ U, P t = retainedOriginalComplementInclusion x d S.completion β (l t)) := by
 let := S.completion.ambientCharts
 let := S.completion.ambientManifold
 let := S.completion.ambientT2
 dsimp only
 intro P zp post
 let r := (retained950NativeGauge (retained809OrdinaryWeight x d n S q v.val)).symm
 let A := retained809OrdinaryNormalizedChart x d n S β q v
 obtain ⟨b,bπ,_⟩ := ordinary1040_actual_regular_piece x d n S β q v z hz
 let C := retainedPieceDiffeomorph x d S.completion β b
 have ce : (C : retainedOriginalComplementOpen x d S.completion β → ActualTwoCapComplement x d S.completion) =
  retainedOriginalComplementInclusion x d S.completion β := funext (retainedPieceDiffeomorph_apply x d S.completion β b)
 have pb : P z = C b := by
  rw [ce]
  exact Subtype.ext ((post z zp hz).trans bπ.symm)
 have pc : P z ∈ C.target := pb.symm ▸ C.map_source (retainedPieceDiffeomorph_mem_source x d S.completion β b b)
 have cont : ContinuousAt P z := P.contMDiffOn_toFun.continuousOn.continuousAt (P.open_source.mem_nhds zp)
 have nb : (P.source ∩ A.domain ∩ P ⁻¹' C.target) ∈ 𝓝 z :=
  inter_mem (inter_mem (P.open_source.mem_nhds zp) (A.domain_open.mem_nhds hz))
   (cont.preimage_mem_nhds (C.open_target.mem_nhds pc))
 obtain ⟨U,sub,oU,zU⟩ := mem_nhds_iff.mp nb
 let l := C.symm ∘ P
 have hl : MDifferentiableAt (𝓡 4) (𝓡 4) l z :=
  ((C.contMDiffOn_invFun.contMDiffAt (C.open_target.mem_nhds pc)).mdifferentiableAt (by simp)).comp z
   ((P.contMDiffOn_toFun.contMDiffAt (P.open_source.mem_nhds zp)).mdifferentiableAt (by simp))
 have eq : ∀ t ∈ U, P t = retainedOriginalComplementInclusion x d S.completion β (l t) := by
  intro t ht
  rw [←ce]
  exact (C.right_inv (sub ht).2).symm
 refine ⟨l,U,oU,zU,hl,?_,eq⟩
 intro t ht
 obtain ⟨bt,btπ,btp⟩ := ordinary1040_actual_regular_piece x d n S β q v t (sub ht).1.2
 have same : l t = bt := C.injOn (retainedPieceDiffeomorph_mem_source x d S.completion β b (l t))
  (retainedPieceDiffeomorph_mem_source x d S.completion β b bt) (by
   rw [ce]
   exact (eq t ht).symm.trans (Subtype.ext ((post t (sub ht).1.1 (sub ht).1.2).trans btπ.symm)))
 rw [same]
 exact btp
#print axioms ordinary1040_dictionary_lift
end GG08Reentry1040
end KnotHolonomy.ContractRevision20261117.SourceForward0306
