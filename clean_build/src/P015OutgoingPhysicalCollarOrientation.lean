import P015OutgoingPhysicalFlowOrientation
import P015OutgoingPhysicalInitialOrientation
import P015IncomingOrientationCompatibility

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration (sphereAmbientTangent)
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualCapSphereCoordinates SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceOriginalAxisAmbientOrientation

theorem physicalFourVolume_timeLast (V : Fin 4 → E4) :
    physicalFourVolume (V ∘ finRotate 4) = -physicalFourVolume V := by
  have h := physicalFourVolume.toAlternatingMap.map_perm V (finRotate 4)
  have hs : Equiv.Perm.sign (finRotate 4) = (-1 : ℤˣ) := by
    rw [sign_finRotate]
    norm_num
  rw [hs] at h
  simp only [Units.smul_def,Units.val_neg,Units.val_one,neg_one_zsmul] at h
  exact h

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- The unchanged raw-time-first physical collar has the original negative
normal factor. This is an exact four-frame equality for all boundary points. -/
theorem outgoingSphereTime_timeFirst_volume (q : UnitS3) (s : ℝ)
    (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    physicalFourVolume (fun j => mfderiv SphereTimeModel (𝓡 4)
      (capSphereTimeMap x d) (q,s) (originalSphereTimeFrame v j)) =
      (-(outgoingPhysicalFlowTangent x d q.val s).toLinearMap.det / 2) *
        physicalFourVolume (Fin.cons q.val (fun j => sphereAmbientTangent q (v j))) := by
  rw [outgoingSphereTime_volume_evolution,outgoingSphereTime_initial_volume]
  ring

/-- Moving the literal raw time past the three actual boundary slots reverses
the sign once, yielding the positive boundary-first/time-last factor. -/
theorem outgoingSphereTime_timeLast_volume (q : UnitS3) (s : ℝ)
    (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    physicalFourVolume (fun j => mfderiv SphereTimeModel (𝓡 4)
      (capSphereTimeMap x d) (q,s) (GG41.incomingBoundaryTimeFrame v j)) =
      ((outgoingPhysicalFlowTangent x d q.val s).toLinearMap.det / 2) *
        physicalFourVolume (Fin.cons q.val (fun j => sphereAmbientTangent q (v j))) := by
  change physicalFourVolume ((fun j => mfderiv SphereTimeModel (𝓡 4)
    (capSphereTimeMap x d) (q,s) (originalSphereTimeFrame v j)) ∘ finRotate 4) = _
  rw [physicalFourVolume_timeLast,outgoingSphereTime_timeFirst_volume]
  ring

theorem outgoingSphereTime_timeLast_positive_iff (q : UnitS3) (s : ℝ)
    (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    (0 < physicalFourVolume (fun j => mfderiv SphereTimeModel (𝓡 4)
      (capSphereTimeMap x d) (q,s) (GG41.incomingBoundaryTimeFrame v j))) ↔
      0 < physicalFourVolume (Fin.cons q.val (fun j => sphereAmbientTangent q (v j))) := by
  rw [outgoingSphereTime_timeLast_volume]
  exact mul_pos_iff_of_pos_left (div_pos (outgoingPhysicalFlowTangent_det_pos x d q.val s) (by norm_num))

theorem outgoingSphereTime_timeLast_negative_iff (q : UnitS3) (s : ℝ)
    (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    (physicalFourVolume (fun j => mfderiv SphereTimeModel (𝓡 4)
      (capSphereTimeMap x d) (q,s) (GG41.incomingBoundaryTimeFrame v j)) < 0) ↔
      physicalFourVolume (Fin.cons q.val (fun j => sphereAmbientTangent q (v j))) < 0 := by
  rw [outgoingSphereTime_timeLast_volume]
  have hp := div_pos (outgoingPhysicalFlowTangent_det_pos x d q.val s) (by norm_num : (0:ℝ)<2)
  constructor
  · intro h
    exact neg_of_mul_neg_right h hp.le
  · intro h
    exact mul_neg_of_pos_of_neg hp h

/-- The actual outgoing cap attachment parameter has exactly the same raw
derivative as the original physical sphere flow. -/
theorem outgoingAttachmentCapPoint_mfderiv
    (p : UnitS3 × capAttachmentTimeOpen x d) (v : EuclideanSpace ℝ (Fin 3) × ℝ) :
    mfderiv SphereTimeModel (𝓡 4)
      (fun z : UnitS3 × capAttachmentTimeOpen x d => (capAttachmentCapPoint x d z).val) p v =
      mfderiv SphereTimeModel (𝓡 4) (capSphereTimeMap x d) (p.1,p.2.val) v := by
  let j : UnitS3 × capAttachmentTimeOpen x d → UnitS3 × ℝ := fun z => (z.1,z.2.val)
  have hj : ContMDiff SphereTimeModel SphereTimeModel ∞ j :=
    contMDiff_id.prodMap contMDiff_subtype_val
  have hd : mfderiv SphereTimeModel SphereTimeModel j p v = v := by
    change mfderiv SphereTimeModel SphereTimeModel
      (Prod.map id (Subtype.val : capAttachmentTimeOpen x d → ℝ)) p v = v
    rw [mfderiv_prodMap mdifferentiableAt_id
      (((contMDiff_subtype_val (I:=𝓘(ℝ,ℝ)) (n:=∞) (U:=capAttachmentTimeOpen x d)) p.2).mdifferentiableAt (by simp)),
      mfderiv_id,GC01.openSubtype_mfderiv_identity]
    rfl
  have h := mfderiv_comp_apply p
    ((capSphereTimeMap_contMDiff x d).mdifferentiableAt (by simp))
    (hj.mdifferentiableAt (by simp)) v
  rw [hd] at h
  exact h

theorem outgoingAttachmentCapPoint_timeLast_volume
    (p : UnitS3 × capAttachmentTimeOpen x d) (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    physicalFourVolume (fun j => mfderiv SphereTimeModel (𝓡 4)
      (fun z : UnitS3 × capAttachmentTimeOpen x d => (capAttachmentCapPoint x d z).val) p
      (GG41.incomingBoundaryTimeFrame v j)) =
      ((outgoingPhysicalFlowTangent x d p.1.val p.2.val).toLinearMap.det / 2) *
        physicalFourVolume (Fin.cons p.1.val (fun j => sphereAmbientTangent p.1 (v j))) := by
  simp_rw [outgoingAttachmentCapPoint_mfderiv]
  exact outgoingSphereTime_timeLast_volume x d p.1 p.2.val v

#print axioms outgoingSphereTime_timeFirst_volume
#print axioms outgoingSphereTime_timeLast_volume
#print axioms outgoingAttachmentCapPoint_timeLast_volume
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
