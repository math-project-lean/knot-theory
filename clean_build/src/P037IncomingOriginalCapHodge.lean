import P037AuxiliaryBandFieldEquiv
import P037IncomingOriented

/-! Literal old full incoming ball Hodge in the actual auxiliary cap chart.
This includes the native ramification axis. No derivative of the coarse
branched projection occurs, and the old metric/orientation are read exactly. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingOriginalCap
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceMetricHodgeNaturality SourceOrientedHodgeModel SourceActualEndHodgeTransport
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open P030ExactHodge P037Hodge P037BandFields P037IncomingGeometry P037MetricGluing
open Geometry.GG41Original
universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (hn : 0<n)
  (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem original_volume_basis (p : incomingCapBall) :
    incomingOriginalNativeOrientation p nativeBasis = 1 := by
  unfold incomingOriginalNativeOrientation
  rw [GC01.openSubtype_mfderiv_identity]
  change physicalFourVolume (fun j => (ContinuousLinearMap.id ℝ E4) (nativeBasis j))=1
  exact originalStandardPhysicalVolume

theorem original_hodge_formula (p : incomingCapBall) (A : E4 [⋀^Fin 2]→L[ℝ] F) :
    metricHodge (incomingGlobalMetric x d S hS hn) p (incomingOriginalNativeOrientation p) A =
      calibratedHodge nativeBasis (incomingGlobalTensor x d S hn p) 1 A := by
  have ho : incomingOriginalNativeOrientation p ≠ 0 := by
    intro h
    have he := original_volume_basis p
    rw [h] at he
    exact zero_ne_one he
  have H := metricHodge_eq_in_actual_basis (incomingGlobalMetric x d S hS hn) p
    (incomingOriginalNativeOrientation p) ho nativeBasis A
  have hs : (1 : ℝ) = nativeScalarOrientationSign
      (incomingOriginalNativeOrientation p nativeBasis) := by
    have h1 : nativeScalarOrientationSign (1 : ℝ)=1 := by norm_num [nativeScalarOrientationSign]
    exact h1.symm.trans (congrArg nativeScalarOrientationSign (original_volume_basis p)).symm
  have hc := calibratedHodge_is_orientedHodge nativeBasis
    (incomingGlobalTensor x d S hn p) (incomingOriginalNativeOrientation p) 1 hs A
  exact H.trans hc.symm

#print axioms original_hodge_formula

/-- The true inverse of the open ball chart has identity derivative. -/
theorem ball_inverse_tangent (z : E4) (hz : z ∈ ballChart.target) :
    mfderiv (𝓡 4) (𝓡 4) ballChart.symm z = ContinuousLinearMap.id ℝ E4 := by
  have H := P037MetricGluing.partial_right_tangent (𝓡 4) (𝓡 4) ballChart z hz
  have hd : mfderiv (𝓡 4) (𝓡 4) ballChart (ballChart.symm z)=ContinuousLinearMap.id ℝ E4 := by
    change mfderiv (𝓡 4) (𝓡 4) (Subtype.val : incomingCapBall→E4) _ = _
    exact GC01.openSubtype_mfderiv_identity (𝓡 4) incomingCapBall (ballChart.symm z)
  apply ContinuousLinearMap.ext
  intro v
  have hv:=H v
  rw [hd] at hv
  exact hv

theorem actual_cap_tensor (z : E4) (hz : z ∈ ballChart.target) (v t : E4) :
    (P037IncomingMetric.nativeMetric x d n hn S anchor B hS).tensor
      (.inl () : P037IncomingGeometry.ChartIndex) z v t =
      incomingGlobalTensor x d S hn (ballChart.symm z) v t := by
  change incomingGlobalTensor x d S hn (ballChart.symm z)
    (mfderiv (𝓡 4) (𝓡 4) ballChart.symm z v)
    (mfderiv (𝓡 4) (𝓡 4) ballChart.symm z t)=_
  rw [ball_inverse_tangent z hz]
  rfl

#print axioms actual_cap_tensor

/-- Old native metricHodge is exactly the stored auxiliary cap Hodge. -/
def actual_cap_hodge (z : E4) (hz : z ∈ ballChart.target)
    (A : E4 [⋀^Fin 2]→L[ℝ] F) :=
  (original_hodge_formula x d n S hS hn (ballChart.symm z) A).trans
    (congrArg (fun g : E4 →L[ℝ] E4 →L[ℝ] ℝ => calibratedHodge nativeBasis g 1 A)
      (ContinuousLinearMap.ext (fun v => ContinuousLinearMap.ext
        (fun t => actual_cap_tensor x d n S hS hn anchor B z hz v t)))).symm

#print axioms actual_cap_hodge
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingOriginalCap
