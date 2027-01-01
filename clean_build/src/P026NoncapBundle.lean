import P026RetainedGlobalFrameCompatibility

noncomputable section
set_option autoImplicit false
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


namespace P026NoncapBundle
open P026Ordinary GG28Construction Geometry.GG02.NormalizedFamily809

abbrev Index :=
  (Σ p : Completion.Surface d.disk, retained949Domain x d n S p) ⊕
  (Σ q : capAttachmentOriginalPiece x d S.completion, (retained949RegularChart x d n S q).domain)

def chart (hn : 0 < n) (β : ℝ) (i : Index x d n S) :=
  normalized809Family x d n S hn β (.inr (.inr i))

def frame (i : Index x d n S) (u : E4) : AdjointModel ≃ₗᵢ[ℝ] AdjointModel :=
  match i with
  | .inl ⟨p,a⟩ => actualRetainedFrame S.bundle (S.atlas.charts p)
      ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm u)
  | .inr _ => LinearIsometryEquiv.refl ℝ _

def regularSet (i : Index x d n S) : Set E4 :=
  match i with
  | .inl ⟨p,a⟩ => {u | normalProjection
      ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm u) ≠ 0}
  | .inr _ => univ

theorem regularSet_dense (i : Index x d n S) : Dense (regularSet x d n S i) := by
  rcases i with ⟨p,a⟩ | ⟨q,b⟩
  · exact Geometry.GG02.Reentry981.retained950_normal_complement_dense.preimage
      (retained950NativeGauge (retained984Weight x d n S p a.val)).symm.toHomeomorph.isOpenMap
  · exact dense_univ

structure Arrow (hn : 0 < n) (β : ℝ) (i j : Index x d n S) where
  base : OpenPartialHomeomorph E4 E4
  smooth : ContDiffOn ℝ ∞ base base.source
  smooth_inverse : ContDiffOn ℝ ∞ base.symm base.target
  source : base.source ⊆ (chart x d n S hn β i).domain
  target : base.target ⊆ (chart x d n S hn β j).domain
  projection : ∀ u ∈ base.source,
    (chart x d n S hn β j).projection (base u) = (chart x d n S hn β i).projection u

namespace Arrow
variable {x d n S} {hn : 0 < n} {β : ℝ}

def rrArrow {p q : Completion.Surface d.disk}
    {a : retained949Domain x d n S p} {b : retained949Domain x d n S q}
    (A : Arrow x d n S hn β (.inl ⟨p,a⟩) (.inl ⟨q,b⟩)) :
    P026GG28RetainedGlue.FixedArrow x d n S hn β p q a b where
  base := A.base
  smooth := A.smooth
  source := A.source
  target := A.target
  projection := A.projection

def roArrow {p : Completion.Surface d.disk} {a : retained949Domain x d n S p}
    {q : capAttachmentOriginalPiece x d S.completion}
    {b : (retained949RegularChart x d n S q).domain}
    (A : Arrow x d n S hn β (.inl ⟨p,a⟩) (.inr ⟨q,b⟩)) :
    P026GG28RetainedOrdinary.FixedArrow x d n S hn β p a q b where
  base := A.base
  smooth := A.smooth
  source := A.source
  target := A.target
  projection := A.projection

def orArrow {q : capAttachmentOriginalPiece x d S.completion}
    {b : (retained949RegularChart x d n S q).domain}
    {p : Completion.Surface d.disk} {a : retained949Domain x d n S p}
    (A : Arrow x d n S hn β (.inr ⟨q,b⟩) (.inl ⟨p,a⟩)) :
    P026GG28OrdinaryRetained.FixedArrow x d n S hn β q b p a where
  base := A.base
  smooth := A.smooth
  smooth_inverse := A.smooth_inverse
  source := A.source
  target := A.target
  projection := A.projection

def ooArrow {q r : capAttachmentOriginalPiece x d S.completion}
    {a : (retained949RegularChart x d n S q).domain}
    {b : (retained949RegularChart x d n S r).domain}
    (A : Arrow x d n S hn β (.inr ⟨q,a⟩) (.inr ⟨r,b⟩)) :
    P026GG28OrdinaryTransitions.FixedArrow x d n S β q r a b where
  base := A.base
  smooth := A.smooth
  source := A.source
  target := A.target
  projection := A.projection

variable {i j k : Index x d n S}

def transition (A : Arrow x d n S hn β i j) (u : E4) : AdjointModel ≃ₗᵢ[ℝ] AdjointModel := by
  rcases i with ⟨p,a⟩ | ⟨p,a⟩ <;> rcases j with ⟨q,b⟩ | ⟨q,b⟩
  · exact A.rrArrow.transition u
  · exact A.roArrow.transition u
  · exact A.orArrow.transition u
  · exact A.ooArrow.transition u

theorem transition_smooth (A : Arrow x d n S hn β i j) :
    ContDiffOn ℝ ∞ (fun u => (A.transition u).toContinuousLinearEquiv.toContinuousLinearMap)
      A.base.source := by
  rcases i with ⟨p,a⟩ | ⟨p,a⟩ <;> rcases j with ⟨q,b⟩ | ⟨q,b⟩
  · exact A.rrArrow.transition_smooth
  · exact A.roArrow.transition_smooth
  · exact A.orArrow.transition_smooth
  · exact A.ooArrow.transition_smooth.contDiffOn

theorem transition_inverse_smooth (A : Arrow x d n S hn β i j) :
    ContDiffOn ℝ ∞ (fun u => (A.transition u).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      A.base.source := by
  rcases i with ⟨p,a⟩ | ⟨p,a⟩ <;> rcases j with ⟨q,b⟩ | ⟨q,b⟩
  · exact A.rrArrow.transition_inverse_smooth
  · exact A.roArrow.transition_inverse_smooth
  · exact A.orArrow.transition_inverse_smooth
  · exact (contDiff_const : ContDiff ℝ ∞ (fun _ : E4 =>
      (LinearIsometryEquiv.refl ℝ AdjointModel).toContinuousLinearEquiv.toContinuousLinearMap)).contDiffOn

theorem regular_target (A : Arrow x d n S hn β i j)
    (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ regularSet x d n S i) :
    A.base u ∈ regularSet x d n S j := by
  rcases i with ⟨p,a⟩ | ⟨p,a⟩ <;> rcases j with ⟨q,b⟩ | ⟨q,b⟩
  · exact P026RetainedGlobalFrameCompatibility.regular_target A.rrArrow u hu hr
  · trivial
  · have h := (A.orArrow.targetPoint u hu).property
    simp only [GG13.actualOffAxisSource_eq, Set.mem_inter_iff, Set.mem_ofPred_eq] at h
    exact h.2
  · trivial

theorem transition_frame (A : Arrow x d n S hn β i j)
    (u : E4) (hu : u ∈ A.base.source) (hr : u ∈ regularSet x d n S i) (T : AdjointModel) :
    A.transition u (frame x d n S i u T) = frame x d n S j (A.base u) T := by
  rcases i with ⟨p,a⟩ | ⟨p,a⟩ <;> rcases j with ⟨q,b⟩ | ⟨q,b⟩
  · exact P026RetainedGlobalFrameCompatibility.transition_frame A.rrArrow u hu hr T
  · exact LinearIsometryEquiv.symm_apply_apply _ T
  · rfl
  · rfl

theorem transition_bracket (A : Arrow x d n S hn β i j)
    (u : E4) (hu : u ∈ A.base.source) (v w : AdjointModel) :
    A.transition u (nativeBracket v w) = nativeBracket (A.transition u v) (A.transition u w) := by
  rcases i with ⟨p,a⟩ | ⟨p,a⟩ <;> rcases j with ⟨q,b⟩ | ⟨q,b⟩
  · exact P026GG28RetainedLaws.transition_bracket A.rrArrow u hu v w
  · exact A.roArrow.transition_bracket u v w
  · exact A.orArrow.transition_bracket u v w
  · rfl

theorem transition_orientation (A : Arrow x d n S hn β i j)
    (u : E4) (hu : u ∈ A.base.source) (v : Fin 3 → AdjointModel) :
    nativeOrientation (fun t => A.transition u (v t)) = nativeOrientation v :=
  nativeOrientation_isometry_bracket _ (A.transition_bracket u hu) v

end Arrow
end P026NoncapBundle
end KnotHolonomy.ContractRevision20261117.SourceForward0306
