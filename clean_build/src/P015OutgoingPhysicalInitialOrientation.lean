import P015OutgoingPhysicalFlowOrientation
import P015IncomingBoundaryOrientation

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
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry.SeifertRadialPushIn
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceActualCapSphereCoordinates SourceActualCapSphereRegularity SourceActualCapSphereCollar
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3+1) := ⟨by simp⟩

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- The spatial slots at raw time zero are the actual sphere inclusion
differential, with the original native sphere tangent convention. -/
theorem outgoingSphereTime_initial_spatial (q : UnitS3) (v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv SphereTimeModel (𝓡 4) (capSphereTimeMap x d) (q,0) (v,0) =
      sphereAmbientTangent q v := by
  let J : UnitS3 → UnitS3 × ℝ := fun y => (y,0)
  have hJ : ContMDiff (𝓡 3) SphereTimeModel ∞ J :=
    contMDiff_id.prodMk contMDiff_const
  have he : capSphereTimeMap x d ∘ J = (fun y : UnitS3 => y.val) :=
    funext (outgoingSphereTime_zero x d)
  let D : (UnitS3 → EuclideanSpace ℝ (Fin 4)) →
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4)) :=
    fun f => mfderiv (𝓡 3) (𝓡 4) f q
  have h := congrArg D he
  change mfderiv (𝓡 3) (𝓡 4) (capSphereTimeMap x d ∘ J) q =
    mfderiv (𝓡 3) (𝓡 4) (fun y : UnitS3 => y.val) q at h
  rw [mfderiv_comp q ((capSphereTimeMap_contMDiff x d).mdifferentiableAt (by simp))
    (hJ.mdifferentiableAt (by simp))] at h
  have hD : mfderiv (𝓡 3) SphereTimeModel J q =
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prod 0 := by
    change mfderiv (𝓡 3) SphereTimeModel (fun y : UnitS3 => (id y,(0 : ℝ))) q = _
    rw [mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const,mfderiv_id,mfderiv_const]
    rfl
  have hv := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ]
    EuclideanSpace ℝ (Fin 4) => L v) h
  change mfderiv SphereTimeModel (𝓡 4) (capSphereTimeMap x d) (q,0)
      (mfderiv (𝓡 3) SphereTimeModel J q v) = sphereAmbientTangent q v at hv
  rw [hD] at hv
  exact hv

theorem outgoingBallDefiner_fderiv (q w : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ ballDefiner q w = -2 * inner ℝ q w := by
  have hd : HasFDerivAt ballDefiner (-(2 • innerSL ℝ q)) q := by
    convert ((hasStrictFDerivAt_norm_sq q).hasFDerivAt.const_sub 1) using 1
    funext y
    simp only [ballDefiner,real_inner_self_eq_norm_sq]
  rw [hd.fderiv]
  simp

/-- The original raw clock increases into the ball with exact unit speed;
its physical inward normal component at the unit sphere is minus one half. -/
theorem outgoingSphereTime_initial_normal (q : UnitS3) :
    inner ℝ q.val
      (mfderiv SphereTimeModel (𝓡 4) (capSphereTimeMap x d) (q,0) (0,1)) = -(1/2 : ℝ) := by
  have hp : (q,(0 : ℝ)) ∈ capSphereTimeDomain x d := by
    change (0 : ℝ) ∈ Ioo (-(capFlowWidth x d)) (capFlowWidth x d)
    exact ⟨neg_lt_zero.mpr (actualCapSphereFlowData x d).width_pos,
      (actualCapSphereFlowData x d).width_pos⟩
  have h := capSphereTimeMap_time_derivative x d (q,0) hp (0,1)
  change fderiv ℝ ballDefiner (capSphereTimeMap x d (q,0))
    (mfderiv SphereTimeModel (𝓡 4) (capSphereTimeMap x d) (q,0) (0,1)) = (1 : ℝ) at h
  rw [outgoingSphereTime_zero,outgoingBallDefiner_fderiv] at h
  change -2 * inner ℝ q.val
    (mfderiv SphereTimeModel (𝓡 4) (capSphereTimeMap x d) (q,0) (0,1)) = (1 : ℝ) at h
  linear_combination (-1/2 : ℝ) * h

/-- A four-form vanishes on four vectors in the actual three-dimensional
sphere tangent space. -/
theorem physicalFourVolume_sphere_tangents_zero (q : UnitS3)
    (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    physicalFourVolume (fun i => sphereAmbientTangent q (v i)) = 0 := by
  let A := physicalFourVolume.toAlternatingMap.compLinearMap
    (sphereAmbientTangent q).toLinearMap
  change A v = 0
  apply A.map_linearDependent
  intro hi
  have hc := hi.fintype_card_le_finrank
  simp at hc

/-- The exact normal coefficient in the first slot of the original ambient
four-volume; no frame independence or orientation assumption is required. -/
theorem physicalFourVolume_sphere_normal (q : UnitS3) (w : EuclideanSpace ℝ (Fin 4))
    (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    physicalFourVolume (Fin.cons w (fun i => sphereAmbientTangent q (v i))) =
      inner ℝ q.val w *
        physicalFourVolume (Fin.cons q.val (fun i => sphereAmbientTangent q (v i))) := by
  let a : ℝ := inner ℝ q.val w
  have hunit : inner ℝ q.val q.val = 1 := by
    rw [real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp q.property]
    norm_num
  have horth : w - a • q.val ∈ (ℝ ∙ q.val)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [a,inner_sub_right,real_inner_smul_right]
  have hr : (sphereAmbientTangent q).range = (ℝ ∙ q.val)ᗮ :=
    range_mvfderiv_subtypeVal q
  rw [← hr] at horth
  obtain ⟨u,hu⟩ := horth
  let V : Fin 4 → EuclideanSpace ℝ (Fin 3) := Fin.cons u v
  have hz := physicalFourVolume_sphere_tangents_zero q V
  have hframe : (fun i : Fin 4 => sphereAmbientTangent q (V i)) =
      Fin.cons (w-a • q.val) (fun i => sphereAmbientTangent q (v i)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hu
    · rfl
  rw [hframe] at hz
  let A := physicalFourVolume.toAlternatingMap.curryLeft
  have hsub := congrArg
    (fun f : (EuclideanSpace ℝ (Fin 4)) [⋀^Fin 3]→ₗ[ℝ] ℝ =>
      f (fun i => sphereAmbientTangent q (v i))) (map_sub A w (a • q.val))
  change physicalFourVolume (Fin.cons (w-a • q.val) (fun i => sphereAmbientTangent q (v i))) =
    physicalFourVolume (Fin.cons w (fun i => sphereAmbientTangent q (v i))) -
    physicalFourVolume (Fin.cons (a • q.val) (fun i => sphereAmbientTangent q (v i))) at hsub
  have hsmul := congrArg
    (fun f : (EuclideanSpace ℝ (Fin 4)) [⋀^Fin 3]→ₗ[ℝ] ℝ =>
      f (fun i => sphereAmbientTangent q (v i))) (map_smul A a q.val)
  change physicalFourVolume (Fin.cons (a • q.val) (fun i => sphereAmbientTangent q (v i))) =
    a * physicalFourVolume (Fin.cons q.val (fun i => sphereAmbientTangent q (v i))) at hsmul
  rw [hz,hsmul] at hsub
  exact (sub_eq_zero.mp hsub.symm)

/-- The literal physical outgoing collar at raw time zero has signed
time-first factor minus one half relative to the actual outward sphere form. -/
theorem outgoingSphereTime_initial_volume (q : UnitS3)
    (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    physicalFourVolume (fun i => mfderiv SphereTimeModel (𝓡 4)
      (capSphereTimeMap x d) (q,0) (originalSphereTimeFrame v i)) =
      (-1/2 : ℝ) * physicalFourVolume
        (Fin.cons q.val (fun i => sphereAmbientTangent q (v i))) := by
  have hf : (fun i => mfderiv SphereTimeModel (𝓡 4)
      (capSphereTimeMap x d) (q,0) (originalSphereTimeFrame v i)) =
      Fin.cons (mfderiv SphereTimeModel (𝓡 4) (capSphereTimeMap x d) (q,0) (0,1))
        (fun i => sphereAmbientTangent q (v i)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact outgoingSphereTime_initial_spatial x d q (v j)
  rw [hf,physicalFourVolume_sphere_normal,outgoingSphereTime_initial_normal]
  ring

#print axioms outgoingSphereTime_initial_spatial
#print axioms outgoingSphereTime_initial_normal
#print axioms physicalFourVolume_sphere_normal
#print axioms outgoingSphereTime_initial_volume
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
