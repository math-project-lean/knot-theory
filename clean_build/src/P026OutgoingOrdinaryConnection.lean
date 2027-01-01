import P026OutgoingOrdinaryData
import P026OutgoingGlobalParallel
import P026OrdinaryCurvature

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 15000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026OutgoingOrdinary
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open Geometry.GG02 Window812
open GG02.G5R812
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
attribute [local reducible] axisBox fullDisk punctBox axisPlane
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam ActualOutgoingFilledSeam
open KnotHolonomy.ContractRevision20261029.ActualNormalChartThomIntegral
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open GC03
open SourceActualIncomingBallNative001
open GG02.Reentry994 GG02.Reentry992 GG02.Reentry993 GG02.Reentry983 GG02.Reentry990
open GG06.Rescue809 GG02.OriginalFrame809 GG02.OriginalBeta809 GG02.Reentry984
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open GG02.Reentry996 GG02.Reentry993
open GG02.Reentry999 GG02.Reentry997
open GG02.Reentry995 GG02.G5R812
open GG02.Reentry1000

open GG02.Reentry1002 GG02.Reentry1007 GG02.Outgoing809 GG02.OriginalWeight809
open GG02.Reentry1008 GG02.Reentry995 P012Original

open P026Ordinary GG06.Reentry981 GG02.Reentry1012 Filter

set_option maxHeartbeats 350000

open P026MixedOutgoingOrdinaryIncidence P026OutgoingGlobal
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
open GG28Construction P026Connection P026OrdinaryCurvature

namespace FixedArrow
variable {x d n S} {hn : 0 < n} {β : ℝ} {center : actual962FullPiece x d n}
  {q : capAttachmentOriginalPiece x d S.completion}
  {a : (retained949RegularChart x d n S q).domain}
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hPositive : PositiveNormalConvention S) (D20 : GG20Data x d S anchor)
  (A : FixedArrow x d n S hn β center q a)

def transition (u : E4) : AdjointModel ≃ₗᵢ[ℝ] AdjointModel := by
  classical
  exact if hu : u ∈ A.base.source then
    P026OutgoingGlobal.isometry x d S hS hAb anchor (actualGG24FromRegularSeam x d n S.completion (A.seam u hu))
  else LinearIsometryEquiv.refl ℝ _

theorem transition_on (u : E4) (hu : u ∈ A.base.source) :
    transition hS hAb anchor A u =
      P026OutgoingGlobal.isometry x d S hS hAb anchor (actualGG24FromRegularSeam x d n S.completion (A.seam u hu)) := by
  simp only [transition, dite_eq_left hu]

theorem transition_bracket (u : E4) (v w : AdjointModel) :
    transition hS hAb anchor A u (nativeBracket v w) =
      nativeBracket (transition hS hAb anchor A u v) (transition hS hAb anchor A u w) := by
  classical
  by_cases hu : u ∈ A.base.source
  · rw [transition_on hS hAb anchor A u hu]
    exact P026OutgoingGlobal.isometry_bracket x d S hS hAb anchor _ v w
  · simp only [transition, dite_eq_right hu]
    rfl

theorem transition_orientation (u : E4) (v : Fin 3 → AdjointModel) :
    nativeOrientation (fun j => transition hS hAb anchor A u (v j)) = nativeOrientation v :=
  nativeOrientation_isometry_bracket _ (transition_bracket hS hAb anchor A u) v

theorem transition_germ (z : E4) (hz : z ∈ A.base.source) :
    (fun y => transition hS hAb anchor A y) =ᶠ[𝓝 z]
      (fun y => P026OutgoingGlobal.isometry x d S hS hAb anchor (A.reader z hz y)) := by
  filter_upwards [A.base.open_source.mem_nhds hz] with y hy
  rw [transition_on hS hAb anchor A y hy, A.reader_on z hz y hy]

include hPositive D20 in
theorem transition_smooth :
    ContDiffOn ℝ ∞ (fun u => (transition hS hAb anchor A u).toContinuousLinearEquiv.toContinuousLinearMap) A.base.source := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro z hz
  have hs := P026OutgoingGlobal.isometry_smoothAt x d S hS hAb anchor hPositive D20 (A.reader z hz) z
    (A.reader_continuousAt z hz z hz) (A.reader_point_smoothAt z hz z hz)
  have he := (transition_germ hS hAb anchor A z hz).mono
    (fun _ h => congrArg (fun E : AdjointModel ≃ₗᵢ[ℝ] AdjointModel => E.toContinuousLinearEquiv.toContinuousLinearMap) h)
  exact (hs.congr_of_eventuallyEq he).contDiffWithinAt

include hPositive D20 in
theorem transition_inverse_smooth :
    ContDiffOn ℝ ∞ (fun u => (transition hS hAb anchor A u).symm.toContinuousLinearEquiv.toContinuousLinearMap) A.base.source := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro z hz
  have hs := P026OutgoingGlobal.inverse_smoothAt x d S hS hAb anchor hPositive D20 (A.reader z hz) z
    (A.reader_continuousAt z hz z hz) (A.reader_point_smoothAt z hz z hz)
  have he := (transition_germ hS hAb anchor A z hz).mono
    (fun _ h => congrArg (fun E : AdjointModel ≃ₗᵢ[ℝ] AdjointModel => E.symm.toContinuousLinearEquiv.toContinuousLinearMap) h)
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

include hPositive D20 in
theorem transition_parallel (z : E4) (hz : z ∈ A.base.source) (v : E4) (T : AdjointModel) :
    fderiv ℝ (fun y => transition hS hAb anchor A y T) z v +
      actualCoefficients x d S β q a (A.base z) (fderiv ℝ A.base z v)
        (transition hS hAb anchor A z T) = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let e := A.reader z hz
  let P := fun y => P026OutgoingGlobal.point x d S (e y)
  have hp := P026OutgoingGlobal.parallel_along x d S hS hAb anchor hPositive D20 e z
    (A.reader_continuousAt z hz z hz) (A.reader_deep z hz z) T (A.reader_point_smoothAt z hz z hz) v
  have heF : (fun y => transition hS hAb anchor A y T) =ᶠ[𝓝 z]
      (fun y => P026OutgoingGlobal.isometry x d S hS hAb anchor (e y) T) :=
    (transition_germ hS hAb anchor A z hz).mono (fun _ h => congrArg (fun E : AdjointModel ≃ₗᵢ[ℝ] AdjointModel => E T) h)
  have heP : P =ᶠ[𝓝 z] A.point := A.reader_point_germ z hz z hz
  have hd : (mfderiv (𝓡 4) (𝓡 4) P z : E4 →L[ℝ] E4) = mfderiv (𝓡 4) (𝓡 4) A.point z :=
    heP.mfderiv_eq
  let C : Complement S.completion → (E4 →L[ℝ] E4) → (AdjointModel → AdjointModel) :=
    fun p L R => actualOriginalCoefficients S.bundle S.adjoint S.reference S.nativeAdjoint p (L v) R
  have hc : C (P z) (mfderiv (𝓡 4) (𝓡 4) P z) = C (A.point z) (mfderiv (𝓡 4) (𝓡 4) A.point z) :=
    congrArg₂ C heP.self_of_nhds hd
  have hp' : fderiv ℝ (fun y => P026OutgoingGlobal.isometry x d S hS hAb anchor (e y) T) z v +
      C (A.point z) (mfderiv (𝓡 4) (𝓡 4) A.point z)
        (P026OutgoingGlobal.isometry x d S hS hAb anchor (e z) T) = 0 := by
    change fderiv ℝ (fun y => P026OutgoingGlobal.isometry x d S hS hAb anchor (e y) T) z v +
      C (P z) (mfderiv (𝓡 4) (𝓡 4) P z) (P026OutgoingGlobal.isometry x d S hS hAb anchor (e z) T) = 0 at hp
    rw [hc] at hp
    exact hp
  rw [heF.fderiv_eq, coefficients_pullback A z hz v]
  have hv : transition hS hAb anchor A z T = P026OutgoingGlobal.isometry x d S hS hAb anchor (e z) T :=
    heF.self_of_nhds
  exact (congrArg (fun R : AdjointModel =>
    fderiv ℝ (fun y => P026OutgoingGlobal.isometry x d S hS hAb anchor (e y) T) z v +
      C (A.point z) (mfderiv (𝓡 4) (𝓡 4) A.point z) R) hv).trans hp'

include hPositive D20 in
theorem coefficient_change (z : E4) (hz : z ∈ A.base.source) (v : E4) (T : AdjointModel) :
    actualCoefficients x d S β q a (A.base z) (fderiv ℝ A.base z v)
      (transition hS hAb anchor A z T) =
    transition hS hAb anchor A z ((0 : CoverCoefficients) z v T) -
      fderiv ℝ (fun y => (transition hS hAb anchor A y).toContinuousLinearEquiv.toContinuousLinearMap) z v T := by
  let F := fun y => (transition hS hAb anchor A y).toContinuousLinearEquiv.toContinuousLinearMap
  have hF : DifferentiableAt ℝ F z :=
    ((transition_smooth hS hAb anchor hPositive D20 A).contDiffAt (A.base.open_source.mem_nhds hz)).differentiableAt (by simp)
  have heval := fderiv_clm_apply hF (differentiableAt_const T)
  have hv : fderiv ℝ (fun y => F y T) z v = fderiv ℝ F z v T := by
    simpa only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
      using congrArg (fun L : E4 →L[ℝ] AdjointModel => L v) heval
  have hp := transition_parallel hS hAb anchor hPositive D20 A z hz v T
  change fderiv ℝ (fun y => F y T) z v + _ = 0 at hp
  rw [hv] at hp
  change _ = F z 0 - _
  rw [map_zero, zero_sub]
  apply eq_neg_iff_add_eq_zero.mpr
  exact (add_comm _ _).trans hp

end FixedArrow
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026OutgoingOrdinary
