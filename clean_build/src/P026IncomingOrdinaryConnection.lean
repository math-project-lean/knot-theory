import P026IncomingOrdinaryData
import P026OrdinaryCurvature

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


set_option maxHeartbeats 350000

namespace P026IncomingOrdinary
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open P026Ordinary P026IncomingCollarParameter P026MixedIncomingIncidence
open Geometry.GG02.Incoming809 GG08Reentry1035 SourceActualIncomingRadialProjection001 Filter
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
open GG28Construction P026Connection P026OrdinaryCurvature

namespace FixedArrow
variable {x d n S} {hn : 0 < n} {β : ℝ} {center : incomingCapBall}
  {q : capAttachmentOriginalPiece x d S.completion}
  {a : (retained949RegularChart x d n S q).domain}
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hR : ASDCharacteristicNumbers.ReductionEndCondition S.bundle S.normalReduction)
  (A : FixedArrow x d n S hn β center q a)

def transition (u : E4) : AdjointModel ≃ₗᵢ[ℝ] AdjointModel := by
  classical
  exact if hu : u ∈ A.base.source then
    P026IncomingGlobal.isometry x d S hS hAb anchor hR (A.point u) (A.capPoint u hu)
  else LinearIsometryEquiv.refl ℝ _

theorem transition_on (u : E4) (hu : u ∈ A.base.source) :
    transition hS hAb anchor hR A u =
      P026IncomingGlobal.isometry x d S hS hAb anchor hR (A.point u) (A.capPoint u hu) := by
  simp only [transition, dite_eq_left hu]

theorem transition_bracket (u : E4) (v w : AdjointModel) :
    transition hS hAb anchor hR A u (nativeBracket v w) =
      nativeBracket (transition hS hAb anchor hR A u v) (transition hS hAb anchor hR A u w) := by
  classical
  by_cases hu : u ∈ A.base.source
  · rw [transition_on hS hAb anchor hR A u hu]
    exact P026IncomingGlobal.isometry_bracket x d S hS hAb anchor hR _ _ v w
  · simp only [transition, dite_eq_right hu]
    rfl

theorem transition_orientation (u : E4) (v : Fin 3 → AdjointModel) :
    nativeOrientation (fun j => transition hS hAb anchor hR A u (v j)) = nativeOrientation v :=
  nativeOrientation_isometry_bracket _ (transition_bracket hS hAb anchor hR A u) v

theorem transition_smooth :
    ContDiffOn ℝ ∞ (fun u => (transition hS hAb anchor hR A u).toContinuousLinearEquiv.toContinuousLinearMap)
      A.base.source := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro z hz
  obtain ⟨U,R,oU,zU,hU,hRmap,hpost⟩ := A.local_parameter_exists z hz
  have hQ := (Geometry.P012IncomingFrame.incomingWholePuncturedCapPosting_smooth x d).contMDiffAt.comp z
    (hRmap.contMDiffAt (oU.mem_nhds zU))
  have hs := P026IncomingGlobal.isometry_smoothAt x d S hS hAb anchor hR A.point
    (fun y => incomingAttachmentComplementPoint x d (R y)) z
    (A.point_in_end z hz) (A.point_smoothAt z hz) hQ
  have he : (fun y => (transition hS hAb anchor hR A y).toContinuousLinearEquiv.toContinuousLinearMap) =ᶠ[𝓝 z]
      (fun y => (P026IncomingGlobal.isometry x d S hS hAb anchor hR (A.point y)
        (incomingAttachmentComplementPoint x d (R y))).toContinuousLinearEquiv.toContinuousLinearMap) := by
    filter_upwards [oU.mem_nhds zU] with y hy
    rw [transition_on hS hAb anchor hR A y (hU hy), (hpost y hy).1]
  exact (hs.congr_of_eventuallyEq he).contDiffWithinAt

theorem transition_inverse_smooth :
    ContDiffOn ℝ ∞ (fun u => (transition hS hAb anchor hR A u).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      A.base.source := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro z hz
  obtain ⟨U,R,oU,zU,hU,hRmap,hpost⟩ := A.local_parameter_exists z hz
  have hQ := (Geometry.P012IncomingFrame.incomingWholePuncturedCapPosting_smooth x d).contMDiffAt.comp z
    (hRmap.contMDiffAt (oU.mem_nhds zU))
  have hs := P026IncomingGlobal.inverse_smoothAt x d S hS hAb anchor hR A.point
    (fun y => incomingAttachmentComplementPoint x d (R y)) z
    (A.point_in_end z hz) (A.point_smoothAt z hz) hQ
  have he : (fun y => (transition hS hAb anchor hR A y).symm.toContinuousLinearEquiv.toContinuousLinearMap) =ᶠ[𝓝 z]
      (fun y => (P026IncomingGlobal.isometry x d S hS hAb anchor hR (A.point y)
        (incomingAttachmentComplementPoint x d (R y))).symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
    filter_upwards [oU.mem_nhds zU] with y hy
    rw [transition_on hS hAb anchor hR A y (hU hy), (hpost y hy).1]
  exact (hs.congr_of_eventuallyEq he).contDiffWithinAt

theorem coefficients_pullback (z : E4) (hz : z ∈ A.base.source) (v : E4) (T : AdjointModel) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    actualCoefficients x d S β q a (A.base z) (fderiv ℝ A.base z v) T =
      actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint (A.point z)
        (mfderiv (𝓡 4) (𝓡 4) A.point z v) T := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  have ht := A.target (A.base.map_source hz)
  have hP := (ordinaryPoint_contMDiffAt x d S β q a (A.base z) ht).mdifferentiableAt (by simp)
  have hA := (A.smooth.contDiffAt (A.base.open_source.mem_nhds hz)).differentiableAt (by simp)
  have hd : mfderiv (𝓡 4) (𝓡 4) A.point z =
      (mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) (A.base z)).comp (fderiv ℝ A.base z) := by
    change mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a ∘ A.base) z = _
    rw [mfderiv_comp z hP hA.mdifferentiableAt, mfderiv_eq_fderiv]
    rfl
  rw [actualCoefficients_on x d S β q a ⟨A.base z,ht⟩, hd]
  rfl

theorem transition_parallel (z : E4) (hz : z ∈ A.base.source) (v : E4) (T : AdjointModel) :
    fderiv ℝ (fun y => transition hS hAb anchor hR A y T) z v +
      actualCoefficients x d S β q a (A.base z) (fderiv ℝ A.base z v)
        (transition hS hAb anchor hR A z T) = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  obtain ⟨U,R,oU,zU,hU,hRmap,hpost⟩ := A.local_parameter_exists z hz
  have he : (Geometry.P012IncomingFrame.incomingWholePuncturedRetainedPosting x d n S.completion ∘ R) =ᶠ[𝓝 z] A.point := by
    filter_upwards [oU.mem_nhds zU] with y hy using (hpost y hy).2
  have hp := P026IncomingGlobal.parallel_along x d S hS hAb anchor hR A.point R z
    (hRmap.contMDiffAt (oU.mem_nhds zU)) (A.point_smoothAt z hz) he v T
  have heF : (fun y => transition hS hAb anchor hR A y T) =ᶠ[𝓝 z]
      (fun y => P026IncomingGlobal.isometry x d S hS hAb anchor hR (A.point y)
        (incomingAttachmentComplementPoint x d (R y)) T) := by
    filter_upwards [oU.mem_nhds zU] with y hy
    rw [transition_on hS hAb anchor hR A y (hU hy), (hpost y hy).1]
  rw [heF.fderiv_eq, coefficients_pullback A z hz v]
  have hv : transition hS hAb anchor hR A z T =
      P026IncomingGlobal.isometry x d S hS hAb anchor hR (A.point z)
        (incomingAttachmentComplementPoint x d (R z)) T := heF.self_of_nhds
  exact (congrArg (fun w : AdjointModel =>
    fderiv ℝ (fun y => P026IncomingGlobal.isometry x d S hS hAb anchor hR (A.point y)
      (incomingAttachmentComplementPoint x d (R y)) T) z v +
    actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint (A.point z)
      (mfderiv (𝓡 4) (𝓡 4) A.point z v) w) hv).trans hp

theorem coefficient_change (z : E4) (hz : z ∈ A.base.source) (v : E4) (T : AdjointModel) :
    actualCoefficients x d S β q a (A.base z) (fderiv ℝ A.base z v)
      (transition hS hAb anchor hR A z T) =
    transition hS hAb anchor hR A z ((0 : CoverCoefficients) z v T) -
      fderiv ℝ (fun y => (transition hS hAb anchor hR A y).toContinuousLinearEquiv.toContinuousLinearMap) z v T := by
  let F := fun y => (transition hS hAb anchor hR A y).toContinuousLinearEquiv.toContinuousLinearMap
  have hF : DifferentiableAt ℝ F z :=
    ((transition_smooth hS hAb anchor hR A).contDiffAt (A.base.open_source.mem_nhds hz)).differentiableAt (by simp)
  have heval := fderiv_clm_apply hF (differentiableAt_const T)
  have hv : fderiv ℝ (fun y => F y T) z v = fderiv ℝ F z v T := by
    simpa only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
      using congrArg (fun L : E4 →L[ℝ] AdjointModel => L v) heval
  have hp := transition_parallel hS hAb anchor hR A z hz v T
  change fderiv ℝ (fun y => F y T) z v + _ = 0 at hp
  rw [hv] at hp
  change _ = F z 0 - _
  rw [map_zero, zero_sub]
  apply eq_neg_iff_add_eq_zero.mpr
  exact (add_comm _ _).trans hp

end FixedArrow
end P026IncomingOrdinary
end KnotHolonomy.ContractRevision20261117.SourceForward0306
