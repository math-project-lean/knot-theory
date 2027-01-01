import P026FullModelPieces
import P026FullFamilyGroupoid
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 15000
set_option linter.style.haveILetI false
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


namespace P026FullModelPieces
open Filter ASDCharacteristicNumbers
open GG28Construction P026Connection Geometry.GG26CanonicalFibre P026FullBundle
variable {x d n S} {hn : 0 < n} {β : ℝ}

theorem capAction_zero (anchor : Circle) : capAction (S := S) anchor 0 = LinearIsometryEquiv.refl ℝ _ :=
  Geometry.GG26.originalFiniteIsometry_zero _ _

theorem capAction_add (anchor : Circle) (k l : ZMod n) :
    capAction (S := S) anchor (k+l) = (capAction (S := S) anchor l).trans (capAction (S := S) anchor k) := by
  apply LinearIsometryEquiv.ext
  intro a
  exact Geometry.GG26.originalFiniteIsometry_add _ _ k l a

theorem incoming_inverse_smooth (anchor : Circle) {a b : incomingCapBall}
    (A : Arrow x d n S hn β (.inr (.inl a)) (.inr (.inl b))) :
    ContDiffOn ℝ ∞ (fun u => (incoming anchor A u).symm.toContinuousLinearEquiv.toContinuousLinearMap) A.base.source := by
  intro u hu
  have he : (fun v => (incoming anchor A v).symm.toContinuousLinearEquiv.toContinuousLinearMap) =ᶠ[𝓝 u]
      (fun _ => (incoming anchor A u).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
    filter_upwards [A.incoming.index_locally_constant u hu] with v hv
    simp only [incoming, hv]
  exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt

theorem incoming_derivative_zero (anchor : Circle) {a b : incomingCapBall}
    (A : Arrow x d n S hn β (.inr (.inl a)) (.inr (.inl b))) (u : E4) (hu : u ∈ A.base.source) :
    fderiv ℝ (fun v => (incoming anchor A v).toContinuousLinearEquiv.toContinuousLinearMap) u = 0 := by
  have he : (fun v => (incoming anchor A v).toContinuousLinearEquiv.toContinuousLinearMap) =ᶠ[𝓝 u]
      (fun _ => (incoming anchor A u).toContinuousLinearEquiv.toContinuousLinearMap) := by
    filter_upwards [A.incoming.index_locally_constant u hu] with v hv
    simp only [incoming, hv]
  rw [he.fderiv_eq]
  exact fderiv_const_apply _

theorem incoming_identity (anchor : Circle) {a : incomingCapBall}
    (A : Arrow x d n S hn β (.inr (.inl a)) (.inr (.inl a)))
    (hid : ∀ u ∈ A.base.source, A.base u = u) (u : E4) (hu : u ∈ A.base.source) :
    incoming anchor A u = LinearIsometryEquiv.refl ℝ _ := by
  rw [incoming, A.incoming.index_identity hid u hu, capAction_zero]

theorem incoming_compose (anchor : Circle) {a b c : incomingCapBall}
    (A : Arrow x d n S hn β (.inr (.inl a)) (.inr (.inl b)))
    (B : Arrow x d n S hn β (.inr (.inl b)) (.inr (.inl c)))
    (C : Arrow x d n S hn β (.inr (.inl a)) (.inr (.inl c)))
    (hcomp : P026FullFamilyGroupoid.BaseComp x d n S A B C)
    (u : E4) (huC : u ∈ C.base.source) (huA : u ∈ A.base.source)
    (huB : A.base u ∈ B.base.source) :
    incoming anchor C u = (incoming anchor A u).trans (incoming anchor B (A.base u)) := by
  unfold incoming
  rw [A.incoming.index_comp B.incoming C.incoming hcomp u huC huA huB]
  exact capAction_add anchor _ _

theorem outgoing_inverse_smooth (anchor : Circle) {a b : actual962FullPiece x d n}
    (A : Arrow x d n S hn β (.inl a) (.inl b)) :
    ContDiffOn ℝ ∞ (fun u => (outgoing anchor A u).symm.toContinuousLinearEquiv.toContinuousLinearMap) A.base.source := by
  intro u hu
  have he : (fun v => (outgoing anchor A v).symm.toContinuousLinearEquiv.toContinuousLinearMap) =ᶠ[𝓝 u]
      (fun _ => (outgoing anchor A u).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
    filter_upwards [A.outgoing.index_locally_constant u hu] with v hv
    simp only [outgoing, hv]
  exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt

theorem outgoing_derivative_zero (anchor : Circle) {a b : actual962FullPiece x d n}
    (A : Arrow x d n S hn β (.inl a) (.inl b)) (u : E4) (hu : u ∈ A.base.source) :
    fderiv ℝ (fun v => (outgoing anchor A v).toContinuousLinearEquiv.toContinuousLinearMap) u = 0 := by
  have he : (fun v => (outgoing anchor A v).toContinuousLinearEquiv.toContinuousLinearMap) =ᶠ[𝓝 u]
      (fun _ => (outgoing anchor A u).toContinuousLinearEquiv.toContinuousLinearMap) := by
    filter_upwards [A.outgoing.index_locally_constant u hu] with v hv
    simp only [outgoing, hv]
  rw [he.fderiv_eq]
  exact fderiv_const_apply _

theorem outgoing_identity (anchor : Circle) {a : actual962FullPiece x d n}
    (A : Arrow x d n S hn β (.inl a) (.inl a))
    (hid : ∀ u ∈ A.base.source, A.base u = u) (u : E4) (hu : u ∈ A.base.source) :
    outgoing anchor A u = LinearIsometryEquiv.refl ℝ _ := by
  rw [outgoing, A.outgoing.index_identity hid u hu, capAction_zero]

theorem outgoing_compose (anchor : Circle) {a b c : actual962FullPiece x d n}
    (A : Arrow x d n S hn β (.inl a) (.inl b))
    (B : Arrow x d n S hn β (.inl b) (.inl c))
    (C : Arrow x d n S hn β (.inl a) (.inl c))
    (hcomp : P026FullFamilyGroupoid.BaseComp x d n S A B C)
    (u : E4) (huC : u ∈ C.base.source) (huA : u ∈ A.base.source)
    (huB : A.base u ∈ B.base.source) :
    outgoing anchor C u = (outgoing anchor A u).trans (outgoing anchor B (A.base u)) := by
  unfold outgoing
  rw [A.outgoing.index_comp B.outgoing C.outgoing hcomp u huC huA huB]
  exact capAction_add anchor _ _

end P026FullModelPieces
end KnotHolonomy.ContractRevision20261117.SourceForward0306
