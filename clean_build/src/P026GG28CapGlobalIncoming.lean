import Incoming809Group
import P026GG28OutgoingLocality
import P026GG28CapLocality
import P026GG28CapFreeness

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

namespace P026GG28CapGlobalIncoming
open Geometry.GG02.Incoming809 Geometry.GG26CanonicalFibre
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open P026GG28CapLocality P026GG28CapFreeness
open Filter

structure FixedArrow (hn : 0 < n) (a b : incomingCapBall) where
  base : OpenPartialHomeomorph E4 E4
  smooth : ContDiffOn ℝ ∞ base base.source
  source : base.source ⊆ (incoming949Chart x d n S hn a).domain
  target : base.target ⊆ (incoming949Chart x d n S hn b).domain
  projection : ∀ u ∈ base.source,
    (incoming949Chart x d n S hn b).projection (base u) =
      (incoming949Chart x d n S hn a).projection u

namespace FixedArrow
variable {x d n S} {hn : 0 < n} {a b c : incomingCapBall}

theorem local_index_exists (A : FixedArrow x d n S hn a b)
    (z : E4) (hz : z ∈ A.base.source) :
    ∃ k : ZMod n, A.base =ᶠ[𝓝 z] actual958AmbientCLE n k :=
  incoming_pair_locally_deck x d n S hn a b A.base A.smooth A.source A.target A.projection z hz

def index (A : FixedArrow x d n S hn a b) (z : E4) : ZMod n := by
  classical
  exact if hz : z ∈ A.base.source then (A.local_index_exists z hz).choose else 0

theorem index_spec (A : FixedArrow x d n S hn a b) (z : E4)
    (hz : z ∈ A.base.source) : A.base =ᶠ[𝓝 z] actual958AmbientCLE n (A.index z) := by
  classical
  rw [index, dite_eq_left hz]
  exact (A.local_index_exists z hz).choose_spec

theorem index_unique (A : FixedArrow x d n S hn a b) (z : E4)
    (hz : z ∈ A.base.source) (k : ZMod n)
    (hk : A.base =ᶠ[𝓝 z] actual958AmbientCLE n k) : A.index z = k :=
  incoming_deck_germ_unique n hn (A.index z) k z ((A.index_spec z hz).symm.trans hk)

theorem index_locally_constant (A : FixedArrow x d n S hn a b) (z : E4)
    (hz : z ∈ A.base.source) : A.index =ᶠ[𝓝 z] (fun _ => A.index z) := by
  have h := Filter.inter_mem (A.base.open_source.mem_nhds hz) (A.index_spec z hz)
  obtain ⟨U, hU, oU, zU⟩ := mem_nhds_iff.mp h
  filter_upwards [oU.mem_nhds zU] with v hv
  apply A.index_unique v (hU hv).1 (A.index z)
  filter_upwards [oU.mem_nhds hv] with w hw
  exact (hU hw).2

theorem index_base_readback (A : FixedArrow x d n S hn a b) (z : E4)
    (hz : z ∈ A.base.source) : A.base z = actual958AmbientCLE n (A.index z) z :=
  (A.index_spec z hz).self_of_nhds

theorem index_identity (A : FixedArrow x d n S hn a a)
    (hid : ∀ z ∈ A.base.source, A.base z = z) (z : E4) (hz : z ∈ A.base.source) :
    A.index z = 0 := by
  apply A.index_unique z hz 0
  filter_upwards [A.base.open_source.mem_nhds hz] with v hv
  exact (hid v hv).trans (actual958_zero_apply n v).symm

theorem index_comp (A : FixedArrow x d n S hn a b)
    (B : FixedArrow x d n S hn b c) (C : FixedArrow x d n S hn a c)
    (hcomp : ∀ z ∈ C.base.source, z ∈ A.base.source → A.base z ∈ B.base.source →
      C.base z = B.base (A.base z))
    (z : E4) (hzC : z ∈ C.base.source) (hzA : z ∈ A.base.source)
    (hzB : A.base z ∈ B.base.source) :
    C.index z = B.index (A.base z) + A.index z := by
  apply C.index_unique z hzC
  have ca := A.base.continuousAt hzA
  have hb := (B.index_spec (A.base z) hzB).comp_tendsto ca.tendsto
  have hbS := ca.preimage_mem_nhds (B.base.open_source.mem_nhds hzB)
  filter_upwards [C.base.open_source.mem_nhds hzC, A.base.open_source.mem_nhds hzA,
    hbS, A.index_spec z hzA, hb] with v hvC hvA hvB hA hB
  dsimp only [Function.comp_def] at hB
  rw [hcomp v hvC hvA hvB, hB, hA]
  exact (actual958_add_apply n hn (B.index (A.base z)) (A.index z) v).symm

variable [NeZero n] (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hPositive : PositiveNormalConvention S) (anchor : Circle) (D20 : GG20Data x d S anchor)

def transition (A : FixedArrow x d n S hn a b) (z : E4) :
    V S hS hAb anchor ≃ₗᵢ[ℝ] V S hS hAb anchor :=
  Additive.toMul ((GG26Data.ofActual x d S hS hAb hPositive anchor D20).action (A.index z))

theorem transition_smooth (A : FixedArrow x d n S hn a b) :
    ContDiffOn ℝ ∞ (fun z => (A.transition hS hAb hPositive anchor D20 z
      ).toContinuousLinearEquiv.toContinuousLinearMap) A.base.source := by
  intro z hz
  have hc : (fun v => (A.transition hS hAb hPositive anchor D20 v
      ).toContinuousLinearEquiv.toContinuousLinearMap) =ᶠ[𝓝 z]
      (fun _ => (A.transition hS hAb hPositive anchor D20 z
      ).toContinuousLinearEquiv.toContinuousLinearMap) := by
    filter_upwards [A.index_locally_constant z hz] with v hv
    simp only [transition, hv]
  exact (contDiffAt_const.congr_of_eventuallyEq hc).contDiffWithinAt

theorem transition_inverse_smooth (A : FixedArrow x d n S hn a b) :
    ContDiffOn ℝ ∞ (fun z => (A.transition hS hAb hPositive anchor D20 z
      ).symm.toContinuousLinearEquiv.toContinuousLinearMap) A.base.source := by
  intro z hz
  have hc : (fun v => (A.transition hS hAb hPositive anchor D20 v
      ).symm.toContinuousLinearEquiv.toContinuousLinearMap) =ᶠ[𝓝 z]
      (fun _ => (A.transition hS hAb hPositive anchor D20 z
      ).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
    filter_upwards [A.index_locally_constant z hz] with v hv
    simp only [transition, hv]
  exact (contDiffAt_const.congr_of_eventuallyEq hc).contDiffWithinAt

theorem transition_identity (A : FixedArrow x d n S hn a a)
    (hid : ∀ z ∈ A.base.source, A.base z = z) (z : E4) (hz : z ∈ A.base.source) :
    A.transition hS hAb hPositive anchor D20 z = LinearIsometryEquiv.refl ℝ _ := by
  simp only [transition, A.index_identity hid z hz, map_zero]
  rfl

theorem transition_comp (A : FixedArrow x d n S hn a b)
    (B : FixedArrow x d n S hn b c) (C : FixedArrow x d n S hn a c)
    (hcomp : ∀ z ∈ C.base.source, z ∈ A.base.source → A.base z ∈ B.base.source →
      C.base z = B.base (A.base z))
    (z : E4) (hzC : z ∈ C.base.source) (hzA : z ∈ A.base.source)
    (hzB : A.base z ∈ B.base.source) (v : V S hS hAb anchor) :
    C.transition hS hAb hPositive anchor D20 z v =
      B.transition hS hAb hPositive anchor D20 (A.base z)
        (A.transition hS hAb hPositive anchor D20 z v) := by
  simp only [transition, A.index_comp B C hcomp z hzC hzA hzB, map_add]
  rfl

#print axioms index_comp
#print axioms transition_smooth
#print axioms transition_comp
end FixedArrow
end P026GG28CapGlobalIncoming
end KnotHolonomy.ContractRevision20261117.SourceForward0306
