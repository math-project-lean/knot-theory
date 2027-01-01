import P026GG28CapGlobalIncoming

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

namespace P026GG28CapGlobalIncoming.FixedArrow
open Geometry.GG02.Incoming809 Geometry.GG26CanonicalFibre
open P026GG28CapFreeness Filter
variable {x d n S} {hn : 0 < n} {a b : incomingCapBall}

theorem index_inverse (A : FixedArrow x d n S hn a b)
    (B : FixedArrow x d n S hn b a)
    (hinv : ∀ z ∈ A.base.source, A.base z ∈ B.base.source → B.base (A.base z) = z)
    (z : E4) (hzA : z ∈ A.base.source) (hzB : A.base z ∈ B.base.source) :
    B.index (A.base z) = - A.index z := by
  have ca := A.base.continuousAt hzA
  have hb := (B.index_spec (A.base z) hzB).comp_tendsto ca.tendsto
  have hbS := ca.preimage_mem_nhds (B.base.open_source.mem_nhds hzB)
  have hg : actual958AmbientCLE n (B.index (A.base z) + A.index z)
      =ᶠ[𝓝 z] actual958AmbientCLE n 0 := by
    filter_upwards [A.base.open_source.mem_nhds hzA, hbS, A.index_spec z hzA, hb]
      with v hvA hvB hA hB
    dsimp only [Function.comp_def] at hB
    calc
      actual958AmbientCLE n (B.index (A.base z) + A.index z) v =
          actual958AmbientCLE n (B.index (A.base z)) (actual958AmbientCLE n (A.index z) v) :=
        actual958_add_apply n hn _ _ v
      _ = B.base (A.base v) := by rw [← hA, ← hB]
      _ = v := hinv v hvA hvB
      _ = actual958AmbientCLE n 0 v := (actual958_zero_apply n v).symm
  have he := incoming_deck_germ_unique n hn _ _ z hg
  exact eq_neg_iff_add_eq_zero.mpr he

theorem index_deck (A : FixedArrow x d n S hn a b) (k : ZMod n)
    (hdeck : ∀ z ∈ A.base.source, A.base z = actual958AmbientCLE n k z)
    (z : E4) (hz : z ∈ A.base.source) : A.index z = k := by
  apply A.index_unique z hz k
  filter_upwards [A.base.open_source.mem_nhds hz] with v hv
  exact hdeck v hv

variable [NeZero n] (hS : S.GeometryConditions) (hAb : AbelianBoundary S)
  (hPositive : PositiveNormalConvention S) (anchor : Circle) (D20 : GG20Data x d S anchor)

theorem transition_inverse (A : FixedArrow x d n S hn a b)
    (B : FixedArrow x d n S hn b a)
    (hinv : ∀ z ∈ A.base.source, A.base z ∈ B.base.source → B.base (A.base z) = z)
    (z : E4) (hzA : z ∈ A.base.source) (hzB : A.base z ∈ B.base.source) :
    B.transition hS hAb hPositive anchor D20 (A.base z) =
      (A.transition hS hAb hPositive anchor D20 z).symm := by
  simp only [transition, A.index_inverse B hinv z hzA hzB, map_neg]
  rfl

theorem transition_deck (A : FixedArrow x d n S hn a b) (k : ZMod n)
    (hdeck : ∀ z ∈ A.base.source, A.base z = actual958AmbientCLE n k z)
    (z : E4) (hz : z ∈ A.base.source) :
    A.transition hS hAb hPositive anchor D20 z =
      Additive.toMul ((GG26Data.ofActual x d S hS hAb hPositive anchor D20).action k) := by
  rw [transition, A.index_deck k hdeck z hz]

theorem transition_bracket (A : FixedArrow x d n S hn a b)
    (z : E4) (v w : V S hS hAb anchor) :
    A.transition hS hAb hPositive anchor D20 z (originalFibreBracket v w) =
      originalFibreBracket (A.transition hS hAb hPositive anchor D20 z v)
        (A.transition hS hAb hPositive anchor D20 z w) :=
  (GG26Data.ofActual x d S hS hAb hPositive anchor D20).bracket (A.index z) v w

theorem transition_orientation (A : FixedArrow x d n S hn a b)
    (z : E4) (v w t : V S hS hAb anchor) :
    fibreVolume S hS hAb anchor (A.transition hS hAb hPositive anchor D20 z v)
      (A.transition hS hAb hPositive anchor D20 z w) (A.transition hS hAb hPositive anchor D20 z t) =
      fibreVolume S hS hAb anchor v w t :=
  (GG26Data.ofActual x d S hS hAb hPositive anchor D20).orientation (A.index z) v w t

theorem transition_fderiv_zero (A : FixedArrow x d n S hn a b)
    (z : E4) (hz : z ∈ A.base.source) :
    fderiv ℝ (fun v => (A.transition hS hAb hPositive anchor D20 v
      ).toContinuousLinearEquiv.toContinuousLinearMap) z = 0 := by
  have hc : (fun v => (A.transition hS hAb hPositive anchor D20 v
      ).toContinuousLinearEquiv.toContinuousLinearMap) =ᶠ[𝓝 z]
      (fun _ => (A.transition hS hAb hPositive anchor D20 z
      ).toContinuousLinearEquiv.toContinuousLinearMap) := by
    filter_upwards [A.index_locally_constant z hz] with v hv
    simp only [transition, hv]
  rw [hc.fderiv_eq]
  exact fderiv_const_apply _

#print axioms transition_inverse
#print axioms transition_bracket
#print axioms transition_fderiv_zero
end P026GG28CapGlobalIncoming.FixedArrow
end KnotHolonomy.ContractRevision20261117.SourceForward0306
