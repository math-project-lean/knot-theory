import Original1090SameC0NativeIncoming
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

theorem outgoing1091_full_patch (hn:0<n) (k:Circle)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
 (sigma:Measure (CapFilledCarrier x d n)) (nu:Measure ClosedBall4)
 (W:TopologicalSpace.Opens (CapFilledCarrier x d n)) (V:TopologicalSpace.Opens ClosedBall4)
 (phys:ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V)
 (beta:ℝ) (mu:Measure (ActualTwoCapAttachment x d S.completion))
 (original:mu=actualDirectPhysicalMeasure x d S beta nu (incomingActualPhysicalMeasure x d S hn)) :
 mu.restrict (actualMeasureOutgoing x d S.completion)=
 actualOutgoingMeasureOnX x d S.completion
  ((n:ℝ≥0∞)⁻¹ • Measure.map (capBranchedProjection x d n) sigma) :=by
 have scale:(n:ℝ≥0∞) • nu=Measure.map (capBranchedProjection x d n) sigma :=
  phys.2.2.2.2.2.2.2.2.2.1
 have norm:nu=(n:ℝ≥0∞)⁻¹ • Measure.map (capBranchedProjection x d n) sigma :=by
  rw [←scale,smul_smul,ENNReal.inv_mul_cancel (by exact_mod_cast Nat.ne_of_gt hn) (by simp),one_smul]
 rw [original,actualDirectPhysicalMeasure_restrict_outgoing,norm]
#print axioms outgoing1091_full_patch

/-- Original positive deck, all iterates, and genuine Borel restricted transport. -/
theorem outgoing1091_deck_restricted_transport (hn:0<n) (k:Circle)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
 (sigma:Measure (CapFilledCarrier x d n)) (nu:Measure ClosedBall4)
 (W:TopologicalSpace.Opens (CapFilledCarrier x d n)) (V:TopologicalSpace.Opens ClosedBall4)
 (phys:ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V)
 (r:ℕ) (E:Set (CapFilledCarrier x d n)) (hE:MeasurableSet E) :
 Measure.map ((capFilledPositiveDeck x d n)^[r])
   (sigma.restrict (((capFilledPositiveDeck x d n)^[r]) ⁻¹' E))=sigma.restrict E :=by
 let :=capFilledChartedSpace x d n hn
 let :=capFilledIsManifold x d n hn
 have mp:MeasurePreserving (capFilledPositiveDeck x d n) sigma sigma :=
  ⟨(capFilledPositiveDeck_smooth x d n hn).continuous.measurable,phys.2.2.2.2.2.1⟩
 exact ((mp.iterate r).restrict_preimage hE).map_eq
#print axioms outgoing1091_deck_restricted_transport
end KnotHolonomy.ContractRevision20261117.SourceForward0306
