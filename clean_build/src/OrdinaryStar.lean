import P053KernelApplication
import FrameTransfer
import CalibratedInverse
import AlignedCharts
import RecoverAlternating
import NativePairNorm
import K036SourceInverse
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators Matrix
namespace Knot036.SelectedOutput
open KnotHolonomy.ContractRevision20261117.SourceForward0306 P043OriginalOrdinaryHodge
open P037PairedSourceMetric P037SameWitness P043RotationOrdinaryDescent
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.Reentry983
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809 GG08Reentry1032
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261114.IntrinsicHodgeCoefficients067
open KnotHolonomy.ContractRevision20261109.SourceActualEndHodgeTransport
open KnotHolonomy.ContractRevision20261109.SourceOrientedHodgeModel
open P026Hodge P037Hodge P037BandFields P030ExactHodge P026Ordinary
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (q : capAttachmentOriginalPiece x d S.completion)
  (a : (retained949RegularChart x d n S q).domain) (z : E4)
  (hz : (retained950NativeGauge (retained809OrdinaryWeight x d n S q a.val)).symm z∈
    (retained949RegularChart x d n S q).domain)
local notation "P" => ordinaryPoint x d S q a z
local notation "T" => ordinaryOriginalTangent x d n S q a z hz

theorem pull_injective : Function.Injective (pull x d n S q a z hz) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro A B h
  apply ContinuousAlternatingMap.ext
  intro v
  have hh := congrArg (fun C : E4 [⋀^Fin 2]→L[ℝ]AdjointModel=>C (fun j=>(T).symm (v j))) h
  change (actualOriginalFrame S.bundle P).symm (A (fun j=>T ((T).symm (v j))))=
    (actualOriginalFrame S.bundle P).symm (B (fun j=>T ((T).symm (v j)))) at hh
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hh
  exact (actualOriginalFrame S.bundle P).symm.injective hh


variable (hn : 0<n) (hS : S.GeometryConditions) (anchor : Circle)
  (w : Paired x d n S hn anchor)
local notation "jᵒ" => P043RotationOrdinaryDescent.index x d n S q a
local notation "g₀" => sourceTensor x d n S hn anchor w hS (jᵒ) z

set_option maxHeartbeats 2400000 in
theorem prescribed_ordinary : (g₀) = GG08Reentry1032.ordinary1032NormalizedTensor x d n S q a z := by
  have h := congrArg (fun f => f (0 : Fin (w.Q.D7.charts.finite.size + 1)) z)
    (P037PairedNative.nativeMetricView_actualTensor x d n S hn anchor w hS (jᵒ))
  p053_kernel_application (h) []

theorem ordinary_star (hv : z ∈ (retained809OrdinaryNormalizedChart x d n S w.B.D.charts.beta q a).domain)
    (A : TangentSpace (𝓡 4) P [⋀^Fin 2]→L[ℝ]Fiber S.bundle P) :
    calibratedHodge nativeBasis (g₀) 1 (pull x d n S q a z hz A) =
      pull x d n S q a z hz (hodgeAt S.completion S.metricData.metric P A) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let B := ordinaryOriginalBasis x d n S q a z hz
  let G := P026Hodge.metricGram nativeBasis (g₀)
  have hG : (actualMetricBilinear S.metricData.metric P).toMatrix B=G := by
    ext j k
    simp only [G,P026Hodge.metricGram,LinearMap.BilinForm.toMatrix_apply]
    change S.metricData.metric.tensor P (T (nativeBasis j)) (T (nativeBasis k))=_
    rw [ordinaryOriginalTangent_apply,ordinaryOriginalTangent_apply,prescribed_ordinary x d n S q a z hn hS anchor w]
    rfl
  have hpos : nativeScalarOrientationSign (orientationForm S.completion P B)=1 := by
    rw [ordinaryOriginalOrientationCoefficient]
    exact if_pos (retained809_ordinary_normalized_positive x d n S w.B.D.charts.beta q a z hv)
  have hOld : actualTwoFormFrameCoefficient (hodgeAt S.completion S.metricData.metric P A) B=
      inverseGramHodge G (actualTwoFormFrameCoefficient A B) := by
    rw [nativeHodgeAt_basisCoefficients,nativeHodgeBasisVolume_eq_signedDensity,hG,hpos]
    simp only [one_mul]
    rfl
  apply actualTwoFormFrameCoefficient_injective nativeBasis
  rw [calibratedHodge_coefficients,pull_coefficients,pull_coefficients,hOld]
  change calibratedCoefficients G 1
    (fun k=>(actualOriginalFrame S.bundle P).symm (actualTwoFormFrameCoefficient A B k))=
      fun k=>(actualOriginalFrame S.bundle P).symm (inverseGramHodge G (actualTwoFormFrameCoefficient A B) k)
  unfold P037Hodge.calibratedCoefficients
  simp only [one_mul]
  exact P026Hodge.inverseGramHodge_map
    (actualOriginalFrame S.bundle P).symm.toContinuousLinearEquiv.toContinuousLinearMap
    G (actualTwoFormFrameCoefficient A B)


theorem ordinary_inverse (hv : z ∈ (retained809OrdinaryNormalizedChart x d n S w.B.D.charts.beta q a).domain)
    (A : TangentSpace (𝓡 4) P [⋀^Fin 2]→L[ℝ]Fiber S.bundle P)
    (h : calibratedHodge nativeBasis (g₀) 1 (pull x d n S q a z hz A) =
        pull x d n S q a z hz A) :
    hodgeAt S.completion S.metricData.metric P A = A :=
  pull_injective x d n S q a z hz
    ((ordinary_star x d n S q a z hz hn hS anchor w hv A).symm.trans h)

#print axioms pull_injective
#print axioms prescribed_ordinary
#print axioms ordinary_star
#print axioms ordinary_inverse
end Knot036.SelectedOutput
end
