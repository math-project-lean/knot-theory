import P015IncomingBoundaryOrientation
import P015IncomingBoundaryCovariance

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingAttachment001 SourceOriginalAxisAmbientOrientation
open GG41Original GG41Product GG41IncomingMeasure

/-- The same original normal-first form is pulled back along the actual native transition. -/
theorem incomingFixedOrientation_covariance (i j : IncomingChartIndex) (u : BoundaryCoord)
    (hu : u ∈ incomingFixedOverlap i j) (v : Fin 3 → BoundaryCoord) :
    incomingFixedOrientation i u v =
      incomingFixedOrientation j (incomingFixedTransition i j u)
        (fun k => fderiv ℝ (incomingFixedTransition i j) u (v k)) := by
  change incomingBoundaryOrientation ((incomingFixedBoundaryChart i).symm u)
      (fun k => incomingFixedBoundaryTangent i u (v k)) =
    incomingBoundaryOrientation ((incomingFixedBoundaryChart j).symm (incomingFixedTransition i j u))
      (fun k => incomingFixedBoundaryTangent j (incomingFixedTransition i j u)
        (fderiv ℝ (incomingFixedTransition i j) u (v k)))
  have he := congrArg (fun y : UnitS3 => incomingBoundaryOrientation y
    (fun k => incomingFixedBoundaryTangent i u (v k)))
    (incomingFixedTransition_inverse i j u hu).symm
  refine he.trans ?_
  congr 1
  funext k
  exact (incomingFixedBoundaryTangent_transition i j u (v k) hu).symm

/-- The exact oriented determinant law, before any sign calibration. -/
theorem incomingFixedOrientationCoefficient_transition (i j : IncomingChartIndex)
    (u : BoundaryCoord) (hu : u ∈ incomingFixedOverlap i j) :
    incomingFixedOrientationCoefficient i u =
      incomingFixedOrientationCoefficient j (incomingFixedTransition i j u) *
        LinearMap.det (fderiv ℝ (incomingFixedTransition i j) u).toLinearMap := by
  have hc := incomingFixedOrientation_covariance i j u hu (Pi.basisFun ℝ (Fin 3))
  have hdet := congrArg
    (fun f : BoundaryCoord [⋀^Fin 3]→ₗ[ℝ] ℝ =>
      f (fun k => fderiv ℝ (incomingFixedTransition i j) u ((Pi.basisFun ℝ (Fin 3)) k)))
    ((incomingFixedOrientation j (incomingFixedTransition i j u)).toAlternatingMap.eq_smul_basis_det
      (Pi.basisFun ℝ (Fin 3)))
  have hd : incomingFixedOrientation j (incomingFixedTransition i j u)
      (fun k => fderiv ℝ (incomingFixedTransition i j) u ((Pi.basisFun ℝ (Fin 3)) k)) =
      incomingFixedOrientationCoefficient j (incomingFixedTransition i j u) *
        LinearMap.det (fderiv ℝ (incomingFixedTransition i j) u).toLinearMap := by
    change incomingFixedOrientation j (incomingFixedTransition i j u)
        (fun k => fderiv ℝ (incomingFixedTransition i j) u ((Pi.basisFun ℝ (Fin 3)) k)) =
      incomingFixedOrientationCoefficient j (incomingFixedTransition i j u) *
        (Pi.basisFun ℝ (Fin 3)).det
          ((fderiv ℝ (incomingFixedTransition i j) u).toLinearMap ∘ (Pi.basisFun ℝ (Fin 3))) at hdet
    rw [Module.Basis.det_comp,Module.Basis.det_self,mul_one] at hdet
    exact hdet
  exact hc.trans hd

theorem incomingFixedTransition_det_ne_zero (i j : IncomingChartIndex)
    (u : BoundaryCoord) (hu : u ∈ incomingFixedOverlap i j) :
    LinearMap.det (fderiv ℝ (incomingFixedTransition i j) u).toLinearMap ≠ 0 := by
  intro hz
  have he := incomingFixedOrientationCoefficient_transition i j u hu
  rw [hz,mul_zero] at he
  exact incomingFixedOrientationCoefficient_ne_zero i u hu.1 he

theorem incomingFixedOrientationSign_sq (i : IncomingChartIndex) (u : BoundaryCoord) :
    (incomingFixedOrientationSign i u)^2 = 1 := by
  unfold incomingFixedOrientationSign
  split_ifs <;> norm_num

/-- Every actual overlap preserves orientation after its explicit native frame calibration. -/
theorem incomingFixedTransition_calibrated_det_positive (i j : IncomingChartIndex)
    (u : BoundaryCoord) (hu : u ∈ incomingFixedOverlap i j) :
    0 < incomingFixedOrientationSign i u *
      LinearMap.det (fderiv ℝ (incomingFixedTransition i j) u).toLinearMap *
      incomingFixedOrientationSign j (incomingFixedTransition i j u) := by
  have hi := incomingFixedPositiveFrame_positive i u hu.1
  have hj := incomingFixedPositiveFrame_positive j (incomingFixedTransition i j u)
    (incomingFixedTransition_target i j u hu)
  rw [incomingFixedPositiveFrame_volume] at hi hj
  have hp := mul_pos hi hj
  have he :
      (incomingFixedOrientationSign i u * incomingFixedOrientationCoefficient i u) *
        (incomingFixedOrientationSign j (incomingFixedTransition i j u) *
          incomingFixedOrientationCoefficient j (incomingFixedTransition i j u)) =
      (incomingFixedOrientationSign i u *
        LinearMap.det (fderiv ℝ (incomingFixedTransition i j) u).toLinearMap *
        incomingFixedOrientationSign j (incomingFixedTransition i j u)) *
          (incomingFixedOrientationCoefficient j (incomingFixedTransition i j u))^2 := by
    rw [incomingFixedOrientationCoefficient_transition i j u hu]
    ring
  rw [he] at hp
  exact pos_of_mul_pos_left hp (sq_nonneg _)

/-- Move the original time-first frame past exactly three boundary slots. -/
def incomingBoundaryTimeFrame (v : Fin 3 → NativeBoundaryCoord) :=
  originalSphereTimeFrame v ∘ finRotate 4

theorem incomingBoundaryTimeFrame_boundary (v : Fin 3 → NativeBoundaryCoord) (j : Fin 3) :
    incomingBoundaryTimeFrame v j.castSucc = (v j,0) := by
  fin_cases j <;> rfl

theorem incomingBoundaryTimeFrame_time (v : Fin 3 → NativeBoundaryCoord) :
    incomingBoundaryTimeFrame v (Fin.last 3) = (0,1) := rfl

private theorem physicalFourVolume_timeLast (V : Fin 4 → E4) :
    physicalFourVolume (V ∘ finRotate 4) = -physicalFourVolume V := by
  have h := physicalFourVolume.toAlternatingMap.map_perm V (finRotate 4)
  have hs : Equiv.Perm.sign (finRotate 4) = (-1 : ℤˣ) := by
    rw [sign_finRotate]
    norm_num
  rw [hs] at h
  simp only [Units.smul_def,Units.val_neg,Units.val_one,neg_one_zsmul] at h
  exact h

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- In the calibrated native boundary-first/time-last frame, the original full
radial cap map is positive. The time vector is literally raw ds, with no rescaling. -/
theorem incomingFixed_cap_timeLast_positive (i : IncomingChartIndex) (u : BoundaryCoord)
    (hu : u ∈ (incomingFixedBoundaryChart i).target) (s : capAttachmentTimeOpen x d) :
    0 < physicalFourVolume (fun k => mvfderiv SphereTimeModel
      (fun z : IncomingNativeProduct x d => (incomingAttachmentCapPoint x d z).val)
      ((incomingFixedBoundaryChart i).symm u,s)
      (incomingBoundaryTimeFrame (incomingFixedPositiveFrame i u) k)) := by
  have hp := incomingNativeProduct_cap_orientation x d
    ((incomingFixedBoundaryChart i).symm u,s) (incomingFixedPositiveFrame i u)
    (incomingFixedPositiveFrame_positive i u hu)
  change 0 < physicalFourVolume ((fun k => mvfderiv SphereTimeModel
    (fun z : IncomingNativeProduct x d => (incomingAttachmentCapPoint x d z).val)
    ((incomingFixedBoundaryChart i).symm u,s)
    (originalSphereTimeFrame (incomingFixedPositiveFrame i u) k)) ∘ finRotate 4)
  rw [physicalFourVolume_timeLast]
  exact neg_pos.mpr hp

#print axioms incomingFixedOrientation_covariance
#print axioms incomingFixedOrientationCoefficient_transition
#print axioms incomingFixedTransition_calibrated_det_positive
#print axioms incomingFixed_cap_timeLast_positive

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41
