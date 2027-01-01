import P037SourceEndOrientation
import P037OriginalProductCalibration
import P037OriginalCalibratedCopy

/-! Original SOURCE orientation under the literal boundary-first/raw-time-last
frame. Only the accepted original end orientation is used; the outgoing
normal sign and the one time-slot permutation remain explicit. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 900000
open Set Function Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalProduct
open Geometry.GG41 Geometry.GG41Original P037SourceOrientation
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration (sphereAmbientTangent)
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261109.SourceActualEndHodgeTransport
open KnotHolonomy.ContractRevision20261109.SourceOrientedHodgeModel
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation

abbrev Spatial := EuclideanSpace ℝ (Fin 3)
abbrev ProductTangent := Spatial × ℝ

theorem alternating_timeLast (A : ProductTangent [⋀^Fin 4]→L[ℝ] ℝ)
    (v : Fin 3 → Spatial) :
    A (incomingBoundaryTimeFrame v) = -A (originalSphereTimeFrame v) := by
  have h := A.toAlternatingMap.map_perm (originalSphereTimeFrame v) (finRotate 4)
  have hs : Equiv.Perm.sign (finRotate 4) = (-1 : ℤˣ) := by
    rw [sign_finRotate]
    norm_num
  rw [hs] at h
  simp only [Units.smul_def,Units.val_neg,Units.val_one,neg_one_zsmul] at h
  exact h

theorem alternating_timeLast_update (A : ProductTangent [⋀^Fin 4]→L[ℝ] ℝ)
    (v : Fin 3 → Spatial) (a : ℝ) :
    A (incomingBoundaryTimeFrame (Function.update v 0 (a • v 0))) =
      a * A (incomingBoundaryTimeFrame v) := by
  let B := (A.curryLeft (0,1)).compContinuousLinearMap
    (ContinuousLinearMap.inl ℝ Spatial ℝ)
  have h : B (Function.update v 0 (a • v 0)) = a * B v := by
    rw [ContinuousAlternatingMap.map_update_smul,Function.update_eq_self]
    rfl
  rw [alternating_timeLast,alternating_timeLast]
  change -(B (Function.update v 0 (a • v 0))) = a * (-B v)
  rw [h]
  ring

theorem nativeSign_eq_of_calibrated_positive (σ c : ℝ)
    (hsq : σ^2=1) (h : 0<σ*c) :
    σ = nativeScalarOrientationSign c := by
  unfold nativeScalarOrientationSign
  by_cases hc : 0<c
  · rw [if_pos hc]
    have hp : 0<σ := pos_of_mul_pos_left h hc.le
    nlinarith
  · rw [if_neg hc]
    have hc0 : c<0 := lt_of_le_of_ne (le_of_not_gt hc) (by intro he;rw [he,mul_zero] at h; exact lt_irrefl _ h)
    have hn : σ<0 := by
      by_contra hh
      have hm := mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt hh) hc0.le
      linarith
    nlinarith

variable {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)

theorem outgoing_timeLast_calibrated
    (p : KnotHolonomy.Family.KnotComplement.Complement (endKnot (K:=K) true) × Completion.PositiveTime)
    (v : Fin 3 → Spatial) (σ : ℝ)
    (h : σ * physicalFourVolume (Fin.cons p.1.val.val (fun j => sphereAmbientTangent p.1.val (v j))) < 0) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < σ * orientationForm G (nativeProductEndPoint G true p)
      (fun j => mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint G true) p
        (incomingBoundaryTimeFrame v j)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let N := (physicalFourVolume.curryLeft p.1.val.val).compContinuousLinearMap (sphereAmbientTangent p.1.val)
  let A := (orientationForm G (nativeProductEndPoint G true p)).compContinuousLinearMap
    (mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint G true) p)
  let v' := Function.update v 0 ((-σ) • v 0)
  have hv : 0 < N v' := by
    change 0 < N (Function.update v 0 ((-σ) • v 0))
    rw [ContinuousAlternatingMap.map_update_smul,Function.update_eq_self]
    change 0 < (-σ)*N v
    change σ*N v<0 at h
    nlinarith
  have hp := outgoing_timeFirst_positive G p v' hv
  change 0 < A (originalSphereTimeFrame v') at hp
  have he := alternating_timeLast_update A v (-σ)
  rw [alternating_timeLast] at he
  change -A (originalSphereTimeFrame v') = (-σ) * A (incomingBoundaryTimeFrame v) at he
  change 0<σ*A (incomingBoundaryTimeFrame v)
  nlinarith

theorem incoming_timeLast_calibrated
    (p : KnotHolonomy.Family.KnotComplement.Complement (endKnot (K:=K) false) × Completion.PositiveTime)
    (v : Fin 3 → Spatial) (σ : ℝ)
    (h : 0 < σ * physicalFourVolume (Fin.cons p.1.val.val (fun j => sphereAmbientTangent p.1.val (v j)))) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < σ * orientationForm G (nativeProductEndPoint G false p)
      (fun j => mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint G false) p
        (incomingBoundaryTimeFrame v j)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let N := (physicalFourVolume.curryLeft p.1.val.val).compContinuousLinearMap (sphereAmbientTangent p.1.val)
  let A := (orientationForm G (nativeProductEndPoint G false p)).compContinuousLinearMap
    (mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint G false) p)
  let v' := Function.update v 0 (σ • v 0)
  have hv : 0 < N v' := by
    change 0 < N (Function.update v 0 (σ • v 0))
    rw [ContinuousAlternatingMap.map_update_smul,Function.update_eq_self]
    exact h
  have hp := incoming_timeFirst_negative G p v' hv
  change A (originalSphereTimeFrame v') < 0 at hp
  have he := alternating_timeLast_update A v σ
  rw [alternating_timeLast] at he
  change -A (originalSphereTimeFrame v') = σ * A (incomingBoundaryTimeFrame v) at he
  change 0<σ*A (incomingBoundaryTimeFrame v)
  nlinarith

#print axioms outgoing_timeLast_calibrated
#print axioms incoming_timeLast_calibrated
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalProduct
