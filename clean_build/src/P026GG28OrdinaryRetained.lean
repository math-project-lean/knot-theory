import P026RetainedOrdinaryConnection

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


namespace P026GG28OrdinaryRetained
open P026Ordinary P026GG28OrdinaryPair P026GG28RetainedGlobal
open P026GG28OrdinaryTransitions GG28Construction P026Connection

structure FixedArrow (hn : 0 < n) (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
    (b : (retained949RegularChart x d n S q).domain) (p : Completion.Surface d.disk)
    (a : retained949Domain x d n S p) where
  base : OpenPartialHomeomorph E4 E4
  smooth : ContDiffOn ℝ ∞ base base.source
  smooth_inverse : ContDiffOn ℝ ∞ base.symm base.target
  source : base.source ⊆ (retained809OrdinaryNormalizedChart x d n S β q b).domain
  target : base.target ⊆ (retained809NormalizedChart x d n S hn β p a).domain
  projection : ∀ u ∈ base.source,
    (retained809NormalizedChart x d n S hn β p a).projection (base u) =
      (retained809OrdinaryNormalizedChart x d n S β q b).projection u

namespace FixedArrow
variable {x d n S} {hn : 0 < n} {β : ℝ} {p : Completion.Surface d.disk}
  {a : retained949Domain x d n S p} {q : capAttachmentOriginalPiece x d S.completion}
  {b : (retained949RegularChart x d n S q).domain}

def reversed (A : FixedArrow x d n S hn β q b p a) :
    P026GG28RetainedOrdinary.FixedArrow x d n S hn β p a q b where
  base := A.base.symm
  smooth := A.smooth_inverse
  source := A.target
  target := A.source
  projection := by
    intro y hy
    have h := A.projection (A.base.symm y) (A.base.map_target hy)
    rw [A.base.right_inv hy] at h
    exact h.symm

def transition (A : FixedArrow x d n S hn β q b p a) (u : E4) :
    AdjointModel ≃ₗᵢ[ℝ] AdjointModel := (A.reversed.transition (A.base u)).symm

theorem transition_smooth (A : FixedArrow x d n S hn β q b p a) :
    ContDiffOn ℝ ∞ (fun u => (A.transition u).toContinuousLinearEquiv.toContinuousLinearMap)
      A.base.source :=
  A.reversed.transition_inverse_smooth.comp A.smooth (fun _ h => A.base.map_source h)

theorem transition_inverse_smooth (A : FixedArrow x d n S hn β q b p a) :
    ContDiffOn ℝ ∞ (fun u => (A.transition u).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      A.base.source :=
  A.reversed.transition_smooth.comp A.smooth (fun _ h => A.base.map_source h)

theorem transition_bracket (A : FixedArrow x d n S hn β q b p a)
    (u : E4) (v w : AdjointModel) : A.transition u (nativeBracket v w) =
      nativeBracket (A.transition u v) (A.transition u w) :=
  actualRetainedFrame_bracket S.bundle (S.atlas.charts p)
    (A.reversed.sourceGauge.symm (A.base u)) v w

theorem transition_orientation (A : FixedArrow x d n S hn β q b p a)
    (u : E4) (v : Fin 3 → AdjointModel) :
    nativeOrientation (fun i => A.transition u (v i)) = nativeOrientation v :=
  nativeOrientation_isometry_bracket _ (A.transition_bracket u) v

def targetPoint (A : FixedArrow x d n S hn β q b p a) (u : E4)
    (hu : u ∈ A.base.source) : OffAxisSource n (S.atlas.charts p).chart :=
  A.reversed.sourcePoint (A.base u) (A.base.map_source hu)

theorem point_eq (A : FixedArrow x d n S hn β q b p a) (u : E4)
    (hu : u ∈ A.base.source) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    coverPoint n (S.atlas.charts p).chart (A.targetPoint u hu) =
      ordinaryPoint x d S q b u := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  have h := A.reversed.point_eq (A.base u) (A.base.map_source hu)
  change coverPoint n (S.atlas.charts p).chart (A.targetPoint u hu) =
    ordinaryPoint x d S q b (A.base.symm (A.base u)) at h
  simpa only [A.base.left_inv hu] using h

theorem transition_actual (A : FixedArrow x d n S hn β q b p a)
    (u : E4) (hu : u ∈ A.base.source) (v : AdjointModel) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    equalityIsometry (Fiber S.bundle) (A.point_eq u hu)
      (((S.atlas.charts p).fiberIsometry (A.targetPoint u hu)).symm (A.transition u v)) =
    actualOrdinaryAdjointFrame x d S β q b u (A.source hu) v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  rw [actualOrdinaryAdjointFrame_eq]
  have hr := actualRetainedFrame_read S.bundle (S.atlas.charts p) (A.targetPoint u hu) v
  change A.transition u v = _ at hr
  rw [hr, LinearIsometryEquiv.symm_apply_apply]
  exact actualOriginalFrame_transport x d n S (A.point_eq u hu) v

theorem coefficients_transition (hS : S.GeometryConditions)
    (A : FixedArrow x d n S hn β q b p a)
    (u : E4) (hu : u ∈ A.base.source) (v : E4) (T : AdjointModel) :
    retained809Coefficients x d S hS p a (A.base u) (fderiv ℝ A.base u v)
      (A.transition u T) =
    A.transition u (actualOrdinaryCoefficients x d S β q b ⟨u,A.source hu⟩ v T) -
      fderiv ℝ (fun w => (A.transition w).toContinuousLinearEquiv.toContinuousLinearMap) u v T := by
  have hp := P026RetainedOrdinaryConnection.forward_coefficients hS A.reversed
    (A.base u) (A.base.map_source hu) (fderiv ℝ A.base u v) T
  have hA := (A.smooth.contDiffAt (A.base.open_source.mem_nhds hu)).differentiableAt (by simp)
  have hInv := (A.smooth_inverse.contDiffAt
    (A.base.open_target.mem_nhds (A.base.map_source hu))).differentiableAt (by simp)
  have hi : (fderiv ℝ A.base.symm (A.base u)).comp (fderiv ℝ A.base u) = ContinuousLinearMap.id ℝ E4 := by
    have heq : (A.base.symm ∘ A.base) =ᶠ[𝓝 u] id := by
      filter_upwards [A.base.open_source.mem_nhds hu] with z hz
      exact A.base.left_inv hz
    have he := heq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp u hInv hA, fderiv_id] at he
    exact he
  have hiv : fderiv ℝ A.base.symm (A.base u) (fderiv ℝ A.base u v) = v :=
    congrArg (fun L : E4 →L[ℝ] E4 => L v) hi
  have hF := (A.reversed.transition_inverse_smooth.contDiffAt
    (A.base.open_target.mem_nhds (A.base.map_source hu))).differentiableAt (by simp)
  have hcol := hF.clm_apply (differentiableAt_const T)
  have hdf := (hcol.hasFDerivAt.comp u hA.hasFDerivAt).fderiv
  have hE := (A.transition_smooth.contDiffAt (A.base.open_source.mem_nhds hu)).differentiableAt (by simp)
  have hde := fderiv_clm_apply hE (differentiableAt_const T)
  have hder : fderiv ℝ (fun w => (A.reversed.transition w).symm T) (A.base u)
      (fderiv ℝ A.base u v) =
      fderiv ℝ (fun w => (A.transition w).toContinuousLinearEquiv.toContinuousLinearMap) u v T := by
    have hh := congrArg (fun L : E4 →L[ℝ] AdjointModel => L v) hdf
    change fderiv ℝ (fun w => (A.transition w).toContinuousLinearEquiv.toContinuousLinearMap T) u v = _ at hh
    rw [hde] at hh
    simpa using hh.symm
  change fderiv ℝ (fun w => (A.reversed.transition w).symm T) (A.base u)
    (fderiv ℝ A.base u v) +
    retained809Coefficients x d S hS p a (A.base u) (fderiv ℝ A.base u v) (A.transition u T) =
    A.transition u (actualOrdinaryCoefficients x d S β q b
      ⟨A.base.symm (A.base u), A.source (A.base.map_target (A.base.map_source hu))⟩
      (fderiv ℝ A.base.symm (A.base u) (fderiv ℝ A.base u v)) T) at hp
  rw [hder, hiv] at hp
  have heq : (⟨A.base.symm (A.base u), A.source (A.base.map_target (A.base.map_source hu))⟩ :
      ordinarySource x d S β q b) = ⟨u,A.source hu⟩ := Subtype.ext (A.base.left_inv hu)
  rw [heq] at hp
  exact eq_sub_of_add_eq' hp

end FixedArrow
end P026GG28OrdinaryRetained
end KnotHolonomy.ContractRevision20261117.SourceForward0306
