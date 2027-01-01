import Native1073OrbitBump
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


open scoped BigOperators
open Registry809

noncomputable def native1073Average {X:Type*} [TopologicalSpace X]
 (C:Native949ChartData X) (f:E4→ℝ) (y:E4) : ℝ :=
 let :NeZero C.order:=⟨C.order_pos.ne'⟩
 (∑a:ZMod C.order,f (C.deck a y))/(C.order:ℝ)

theorem native1073_average_invariant {X:Type*} [TopologicalSpace X]
 (C:Native949ChartData X) (f:E4→ℝ) (b:ZMod C.order) (y:E4) (hy:y∈C.domain) :
 native1073Average C f (C.deck b y)=native1073Average C f y :=by
 let :NeZero C.order:=⟨C.order_pos.ne'⟩
 have sums:(∑a:ZMod C.order,f (C.deck a (C.deck b y)))=(∑a:ZMod C.order,f (C.deck a y)):=by
  have eq:∀a:ZMod C.order,f (C.deck a (C.deck b y))=f (C.deck (a+b) y):=by
   intro a
   rw [C.deck_add a b y hy]
  simp_rw [eq]
  classical
  refine Finset.sum_bij (fun a _=>a+b) (fun _ _=>Finset.mem_univ _) ?_ ?_ ?_
  · intro a _ c _ h
    exact add_right_cancel h
  · intro c _
    exact ⟨c-b,Finset.mem_univ _,sub_add_cancel c b⟩
  · intro a _
    rfl
 exact congrArg (fun v:ℝ=>v/(C.order:ℝ)) sums

theorem native1073_average_one {X:Type*} [TopologicalSpace X]
 (C:Native949ChartData X) (f:E4→ℝ) (y:E4)
 (hf:∀a:ZMod C.order,f (C.deck a y)=1) : native1073Average C f y=1 :=by
 let :NeZero C.order:=⟨C.order_pos.ne'⟩
 unfold native1073Average
 simp only [hf,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one]
 exact div_self (Nat.cast_ne_zero.mpr C.order_pos.ne')
#print axioms native1073_average_invariant
#print axioms native1073_average_one
end KnotHolonomy.ContractRevision20261117.SourceForward0306
