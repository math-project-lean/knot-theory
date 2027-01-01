import Outgoing1033SameSlotsV2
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
namespace GG08Reentry1039
open SourceActualCapProjectionMetric001
open GG08Reentry1033 Filter SourceCapPuncturedProjection SourceActualCapEvenlyCovered

theorem outgoing1039_actual_local_slots (hn:0<n) (β:ℝ) (k:Circle)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
 (σ:Measure (CapFilledCarrier x d n)) (ν:Measure ClosedBall4)
 (W:TopologicalSpace.Opens (CapFilledCarrier x d n)) (V:TopologicalSpace.Opens ClosedBall4)
 (phys:ActualOutgoingPhysicalTuple x d n S hn k g σ ν W V)
 (c:E4→CapFilledCarrier x d n) (l:E4 → outgoingComplementOpen x d)
 (U:Set E4) (oU:IsOpen U) (t:E4) (ht:t∈U)
 (reg:c t∈range (capCoverInclusion x d n))
 (post:∀s∈U,actualOutgoingClosedBallPoint x d (l s)=capBranchedProjection x d n (c s)) :
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let :=capFilledChartedSpace x d n hn
 let :=capFilledIsManifold x d n hn
 ∀gX:SmoothMetric (n:=4) (ActualTwoCapComplement x d S.completion),
 ActualSameCapMetricRestrictions x d n S hn g β gX →
 MDifferentiableAt (𝓡 4) (𝓡∂4) c t → MDifferentiableAt (𝓡 4) (𝓡 4) l t →∀u v:E4,
 gX.tensor (outgoingComplementInclusion x d S.completion (l t))
  (mfderiv (𝓡 4) (𝓡 4) (outgoingComplementInclusion x d S.completion) (l t)
    (mfderiv (𝓡 4) (𝓡 4) l t u))
  (mfderiv (𝓡 4) (𝓡 4) (outgoingComplementInclusion x d S.completion) (l t)
    (mfderiv (𝓡 4) (𝓡 4) l t v)) =
 g (c t) (mfderiv (𝓡 4) (𝓡∂4) c t u) (mfderiv (𝓡 4) (𝓡∂4) c t v) :=by
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let :=capFilledChartedSpace x d n hn
 let :=capFilledIsManifold x d n hn
 dsimp only
 intro gX res hc hl u v
 obtain ⟨e,he⟩:=reg
 have hp:=capBranchedProjection_smoothAt_cover x d n hn e
 rw [he] at hp
 have germ:(actualOutgoingClosedBallPoint x d ∘ l)=ᶠ[𝓝 t] capBranchedProjection x d n ∘ c:=by
  filter_upwards [oU.mem_nhds ht] with s hs
  exact post s hs
 have der:=germ.mfderiv_eq (I:=𝓡 4) (I':=𝓡∂4)
 rw [mfderiv_comp t ((actualOutgoingClosedBallPoint_smooth x d).contMDiffAt.mdifferentiableAt (by simp)) hl,
  mfderiv_comp t (hp.mdifferentiableAt (by simp)) hc] at der
 have du:=congrArg (fun L=>L u) der
 have dv:=congrArg (fun L=>L v) der
 have orig:=capDownstairsMetric_actual_pullback x d n hn g phys.2.2.2.1 e
   (mfderiv (𝓡 4) (𝓡∂4) c t u) (mfderiv (𝓡 4) (𝓡∂4) c t v)
 rw [he] at orig
 apply (outgoing1033_same_gX_two_slots x d n S hn β g gX res (l t)
  (mfderiv (𝓡 4) (𝓡 4) l t u) (mfderiv (𝓡 4) (𝓡 4) l t v)).trans
 apply Eq.trans _ orig
 rw [post t ht]
 exact congrArg₂ (fun (a b:E4)=>capDownstairsMetric x d n hn g (capBranchedProjection x d n (c t)) a b) du dv
#print axioms outgoing1039_actual_local_slots
end GG08Reentry1039
end KnotHolonomy.ContractRevision20261117.SourceForward0306
