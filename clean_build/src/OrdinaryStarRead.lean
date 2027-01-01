import WeightedMass
import SevenErrors
import TwoEndTests
import OutgoingMassRead
import RetainedMassRead
import NeckPieces
import AddedStar
import LeftCapRead
import PhysicalSlots
import RightIntegral
import LocalTargetBack
import OutputRoundtrip
import SelectedKeys
import OrdinaryReverse
import CylinderToNativeCap
import CapVanishing
import GlobalTargetBack
import PostedDualRead
import CutBySlots
import RawProjection

set_option linter.unusedSectionVars false

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 12288

open Set Bundle Manifold
open scoped Manifold

namespace Knot036.Added

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
  SourceActualTwoCapCompact001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261109.SourceActualEndHodgeTransport
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG41Original GG28Construction
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809 Geometry.GG02.Reentry983
open P026Ordinary P030ExactHodge P037Hodge P037BandFields

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0 < n) (w : P037SameWitness.Paired x d n S hn anchor)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion

variable (q : capAttachmentOriginalPiece x d S.completion)
  (a : (retained949RegularChart x d n S q).domain) (z : E4)

local notation "addIndex" => (Sum.inr (Sum.inr (Sum.inr ⟨q, a⟩)) : Normalized809Index x d n S)
local notation "D" => P037PairedNative.atlas x d n S hn anchor w addIndex
local notation "M" => P043GlobalAddedChartData.D8 x d n S hn anchor w hS addIndex
local notation "i₀" => (0 : Fin (w.Q.D7.charts.finite.size + 1))
local notation "V" => selectedFibre x d n S hS hAb anchor hn (D)
local notation "L" => selectedCoordinates x d n S hS hAb anchor hn (D) i₀
local notation "H" => P030ExactHodge.selectedHodgeTwo x d n S hn w.Q.g (D) (M) (V)
local notation "P" => P026Ordinary.ordinaryPoint x d S q a
local notation "T" => mfderiv (𝓡 4) (𝓡 4) (P) z
local notation "frame" => P026Ordinary.actualOriginalFrame S.bundle ((P) z)
local notation "J" => (frame).symm.trans (L).symm


theorem ordinary_metric (hz : z ∈ (D).native.domain i₀) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    ∀ v u : E4, (M).metric.tensor i₀ z v u =
      S.metricData.metric.tensor ((P) z) ((T) v) ((T) u) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro v u
  k036_done P043OrdinaryMetricReadback.metric_physical x d n S hn (D) w.Q.g (M)
    i₀ q a rfl z v u hz


theorem ordinary_star_read (hz : z ∈ (D).native.domain i₀) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    Knot036.Cutoff.StarRead S (H) i₀ z ((P) z) (T) (J) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro B U hRead v
  have ht : (retained950NativeGauge (retained809OrdinaryWeight x d n S q a.val)).symm z ∈
      (retained949RegularChart x d n S q).domain :=
    (P043OrdinaryMetricReadback.domain_read x d n S hn (D) i₀ q a rfl z hz).1
  let pull := P043OriginalOrdinaryHodge.pull x d n S q a z ht
  let toC := P030GG42Retained.alternatingPullbackEquiv 2 (ContinuousLinearEquiv.refl ℝ E4) (L).symm
  let tensor := (M).metric.tensor i₀ z
  have hPull (A : TangentSpace (𝓡 4) ((P) z) [⋀^Fin 2]→L[ℝ] Fiber S.bundle ((P) z))
      (b : Fin 2 → E4) : toC (pull A) b = (J) (A (fun k => (T) (b k))) := by
    have hDirections : (fun k : Fin 2 => ordinaryOriginalTangent x d n S q a z ht (b k)) =
        (fun k : Fin 2 => (T) (b k)) :=
      funext (fun k => P043OriginalOrdinaryHodge.tangent_read x d n S q a z ht (b k))
    have hApplied := congrArg (fun args => (J) (A args)) hDirections
    k036_done hApplied
  have hU : U = toC (pull B) := by
    apply ContinuousAlternatingMap.ext
    intro b
    exact (hRead b).trans (hPull B b).symm
  have hCopy : calibratedHodge nativeBasis tensor 1 (toC (pull B)) = toC (calibratedHodge nativeBasis tensor 1 (pull B)) := by
    have hDet : 0 < (ContinuousLinearEquiv.refl ℝ E4).toLinearMap.det := by
      change 0 < LinearMap.det (LinearMap.id : E4 →ₗ[ℝ] E4)
      simp
    k036_done Knot036.Cutoff.calibrated_copy tensor tensor (ContinuousLinearEquiv.refl ℝ E4)
      (L).symm hDet (fun _ _ => rfl) (pull B)
  have hPhysical : calibratedHodge nativeBasis tensor 1 (pull B) =
      pull (hodgeAt S.completion S.metricData.metric ((P) z) B) := by
    k036_done P043OriginalOrdinaryHodge.hodge_pullback x d n S q a z ht hn (D) w.Q.g (M)
      i₀ rfl hz B
  have hSelected := selected_star x d n S hn w.Q.g (D) (M) (V) i₀ z U
  have hTotal : (H).star i₀ z U = toC (pull (hodgeAt S.completion S.metricData.metric ((P) z) B)) :=
    hSelected.trans ((congrArg (fun A : E4 [⋀^Fin 2]→L[ℝ] (V) i₀ => calibratedHodge nativeBasis tensor 1 A) hU).trans (hCopy.trans (congrArg toC hPhysical)))
  k036_done (congrArg (fun A : E4 [⋀^Fin 2]→L[ℝ] (V) i₀ => A v) hTotal).trans
    (hPull (hodgeAt S.completion S.metricData.metric ((P) z) B) v)

#print axioms ordinary_metric
#print axioms ordinary_star_read


end Knot036.Added
end
