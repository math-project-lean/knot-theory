import P026GG28DeckLinear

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



namespace P026GG28IncomingDeck
open Geometry.GG02.Incoming809
open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001
open P026GG28DeckLinear

private theorem phase_power (n k : ℕ) :
    (deckCircle n (k : ℤ) : ℂ) = deckRoot n ^ k := by
  rw [← retained1103_cp1196_current_positive_phase n]
  unfold deckCircle
  change Complex.exp _ = Complex.exp _ ^ k
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Faithfulness is read from the actual incoming normal coordinate, preserving
its original positive-circle convention. -/
theorem incoming_deck_regular_injective (n : ℕ) (hn : 0 < n) (z : E4)
    (hz : incomingNormalCoordinate z ≠ 0) :
    Function.Injective (fun k : ZMod n => actual958AmbientCLE n k z) := by
  let : NeZero n := ⟨hn.ne'⟩
  intro a b hab
  change incomingNormalRotation (deckCircle n (a.val : ℤ)) z =
    incomingNormalRotation (deckCircle n (b.val : ℤ)) z at hab
  have h := congrArg incomingNormalCoordinate hab
  rw [incomingNormalRotation_normal, incomingNormalRotation_normal] at h
  have eq := mul_right_cancel₀ hz h
  rw [phase_power, phase_power] at eq
  have vals := (deckRoot_isPrimitiveRoot hn).pow_inj a.val_lt b.val_lt eq
  simpa only [ZMod.natCast_zmod_val] using congrArg (fun j : ℕ => (j : ZMod n)) vals

theorem incoming_deck_linear_injective (n : ℕ) (hn : 0 < n) :
    Function.Injective (fun k : ZMod n => (actual958AmbientCLE n k).toContinuousLinearMap) := by
  intro a b hab
  apply incoming_deck_regular_injective n hn (incomingNormalEmbedding 1)
    (by rw [incomingNormalCoordinate_embedding]; exact one_ne_zero)
  exact congrArg (fun f : E4 →L[ℝ] E4 => f (incomingNormalEmbedding 1)) hab

theorem incoming_normal_regular_dense : Dense {z : E4 | incomingNormalCoordinate z ≠ 0} := by
  apply Geometry.GG02.Reentry981.retained950_normal_complement_dense.mono
  intro z hz hzero
  exact hz ((GG13.normalProjection_eq_zero_iff z).mpr
    ((incomingNormalCoordinate_zero_iff z).mp hzero))

theorem incoming_rotation_branch_locality (n : ℕ) (hn : 0 < n)
    (U : Set E4) (oU : IsOpen U) (f : E4 → E4) (hf : ContDiffOn ℝ ∞ f U)
    (orbit : ∀ z ∈ U, ∃ k : ZMod n, f z = actual958AmbientCLE n k z)
    (z : E4) (hz : z ∈ U) :
    ∃ k : ZMod n, f =ᶠ[𝓝 z] actual958AmbientCLE n k := by
  let : NeZero n := ⟨hn.ne'⟩
  apply P026GG28Locality.smooth_finite_branch_locality U oU f
    (fun k => actual958AmbientCLE n k) hf
    (fun k => (actual958AmbientCLE n k).contDiff.contDiffOn) orbit
    ((Subtype.val : U → E4) ⁻¹' {z | incomingNormalCoordinate z ≠ 0})
    (incoming_normal_regular_dense.preimage oU.isOpenEmbedding_subtypeVal.isOpenMap)
    (fun w hw => incoming_deck_regular_injective n hn w.val hw) z hz
  intro a b hab
  apply incoming_deck_linear_injective n hn
  have he := congrArg Prod.snd hab
  simpa only [ContinuousLinearEquiv.fderiv] using he

/-- Full-axis all-lift locality for the original incoming native chart. -/
theorem incoming_self_lift_locally_deck
    (hn : 0 < n) (center : incomingCapBall)
    (U : Set E4) (oU : IsOpen U) (f : E4 → E4)
    (hf : ContDiffOn ℝ ∞ f U)
    (source : U ⊆ (Incoming809.incoming949Chart x d n S hn center).domain)
    (target : MapsTo f U (Incoming809.incoming949Chart x d n S hn center).domain)
    (projection : ∀ z ∈ U,
      (Incoming809.incoming949Chart x d n S hn center).projection (f z) =
      (Incoming809.incoming949Chart x d n S hn center).projection z)
    (z : E4) (hz : z ∈ U) :
    ∃ k : ZMod n, f =ᶠ[𝓝 z]
      (Incoming809.incoming949Chart x d n S hn center).deck k := by
  let C := Incoming809.incoming949Chart x d n S hn center
  have orbit : ∀ w ∈ U, ∃ k : ZMod n, f w = actual958AmbientCLE n k w := by
    intro w hw
    obtain ⟨k, hk⟩ := (C.projection_fibres w (f w) (source hw) (target hw)).mp
      (projection w hw).symm
    exact ⟨k, hk.symm⟩
  exact incoming_rotation_branch_locality n hn U oU f hf orbit z hz

#print axioms incoming_self_lift_locally_deck
end P026GG28IncomingDeck
end KnotHolonomy.ContractRevision20261117.SourceForward0306
