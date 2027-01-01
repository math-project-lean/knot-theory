import P030RetainedFullNativeHodge
import P037BandFieldBase

/-! The literal historical full normal-cover Hodge of ORIGINAL A, including
its branch axis. The source operator is reconstructed from the unchanged
actualNormalCoverHodgeCoefficient matrix; it is not a product-coordinate
self-duality condition. The calibrated formula below is proved equal. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFullNative
open P026Hodge P030ExactHodge P037Hodge P037BandFields
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceOrientedHodgeModel SourceActualEndHodgeTransport
open KnotHolonomy.ContractRevision20261020 NativeCovariantCalculus NativeMetricCoordinates
open NativeNormalFullCoverOrientation NativeEuclideanMetricTensor NativeNormalCoverLeviCivita
open NativeNormalCoverHodge NativeNormalCoverMetricGram NativeNormalCoverSignedDensity
open NativeNormalCoverMetricRegularity NativeSmoothNormalCoverMetric

universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The original full native metric of A in its original normal chart. -/
def sourceTensor (p : Completion.Surface d.disk) (t : E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  actualEuclideanMetricTensor (actualAtlasCoverSmoothMetric S hS p) t

/-- The prescribed original ambient orientation on the full cover. -/
def sourceSign (p : Completion.Surface d.disk) (t : E4) : ℝ :=
  actualNormalFullCoverOrientationSign S.completion n (S.atlas.charts p).chart t

/-- Reconstruct the actual original full-cover matrix on all two-form slots. -/
def historicalHodge (p : Completion.Surface d.disk) (t : E4)
    (A : E4 [⋀^Fin 2]→L[ℝ] V) : E4 [⋀^Fin 2]→L[ℝ] V :=
  formOfCoefficients nativeBasis (fun k => ∑ l : Fin 6,
    actualNormalCoverHodgeCoefficient S p t k l • actualTwoFormFrameCoefficient A nativeBasis l)

theorem historicalHodge_coefficients (p : Completion.Surface d.disk) (t : E4)
    (A : E4 [⋀^Fin 2]→L[ℝ] V) :
    actualTwoFormFrameCoefficient (historicalHodge x d n S p t A) nativeBasis =
      fun k => ∑ l : Fin 6,
        actualNormalCoverHodgeCoefficient S p t k l • actualTwoFormFrameCoefficient A nativeBasis l :=
  formOfCoefficients_readback nativeBasis _

theorem sourceGram (p : Completion.Surface d.disk) (t : E4) :
    P026Hodge.metricGram nativeBasis (sourceTensor x d n S hS p t) =
      actualCoverMetricGram n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p) t := by
  ext j k
  simp only [P026Hodge.metricGram,LinearMap.BilinForm.toMatrix_apply]
  change actualEuclideanMetricTensor (actualAtlasCoverSmoothMetric S hS p) t
      (nativeBasis j) (nativeBasis k) = _
  change (actualAtlasCoverSmoothMetric S hS p).tensor t
    ((NormedSpace.fromTangentSpace t).symm (nativeBasis j))
    ((NormedSpace.fromTangentSpace t).symm (nativeBasis k)) = _
  rw [actualAtlasCoverSmoothMetric,actualSmoothNormalCoverMetric_tensor]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem historicalHodge_eq_calibrated (p : Completion.Surface d.disk) (t : E4)
    (A : E4 [⋀^Fin 2]→L[ℝ] V) :
    historicalHodge x d n S p t A =
      calibratedHodge nativeBasis (sourceTensor x d n S hS p t) (sourceSign x d n S p t) A := by
  apply actualTwoFormFrameCoefficient_injective nativeBasis
  rw [historicalHodge_coefficients,calibratedHodge_coefficients,sourceGram]
  have h := retainedOriginalFullCoefficients_inverseGram x d n S p t
    (actualTwoFormFrameCoefficient A nativeBasis)
  funext k
  simpa only [sourceSign,P037Hodge.calibratedCoefficients,P026Hodge.inverseGramHodge,
    Pi.smul_apply,smul_smul] using congrFun h k

/-- Scalar, source-one-form and genuine ORIGINAL A full-native self-dual
form, at the unchanged original normal-cover point. -/
abbrev OriginalFullPacket (p : Completion.Surface d.disk) (t : E4) :=
  V × (E4 →L[ℝ] V) × {A : E4 [⋀^Fin 2]→L[ℝ] V // historicalHodge x d n S p t A=A}

/-- This equivalence only uses the proved actual Hodge formula; every
scalar and independent tangent slot remains literally identical. -/
def calibratedPacket (p : Completion.Surface d.disk) (t : E4) :
    OriginalFullPacket (V:=V) x d n S p t ≃
      Packet (V:=V) (sourceTensor x d n S hS p t) (sourceSign x d n S p t) where
  toFun s := (s.1,s.2.1,⟨s.2.2.val,by
    rw [←historicalHodge_eq_calibrated x d n S hS p t]
    exact s.2.2.property⟩)
  invFun s := (s.1,s.2.1,⟨s.2.2.val,by
    rw [historicalHodge_eq_calibrated x d n S hS p t]
    exact s.2.2.property⟩)
  left_inv s := by rfl
  right_inv s := by rfl

theorem calibratedPacket_scalar (p : Completion.Surface d.disk) (t : E4)
    (s : OriginalFullPacket (V:=V) x d n S p t) :
    (calibratedPacket x d n S hS p t s).1=s.1 := rfl

theorem calibratedPacket_one_slot (p : Completion.Surface d.disk) (t : E4)
    (s : OriginalFullPacket (V:=V) x d n S p t) (v : E4) :
    (calibratedPacket x d n S hS p t s).2.1 v=s.2.1 v := rfl

theorem calibratedPacket_two_slots (p : Completion.Surface d.disk) (t : E4)
    (s : OriginalFullPacket (V:=V) x d n S p t) (v : Fin 2 → E4) :
    (calibratedPacket x d n S hS p t s).2.2.val v=s.2.2.val v := rfl

#print axioms historicalHodge_eq_calibrated
#print axioms calibratedPacket
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFullNative
