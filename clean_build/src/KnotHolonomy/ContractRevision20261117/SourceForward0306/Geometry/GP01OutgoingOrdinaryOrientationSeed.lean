import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01OutgoingOrdinaryClockDerivative
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapSphereCoordinates
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
local instance : Fact (Module.finrank ℝ V4 = 3 + 1) := ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩

private theorem sphereAmbientTangent_orthogonal (p : S3) (v : V3) :
    inner ℝ (p : V4) (sphereAmbientTangent p v) = 0 := by
  have hr : sphereAmbientTangent p v ∈ (ℝ ∙ (p : V4))ᗮ := by
    rw [← range_mfderiv_coe_sphere (n := 3) p]
    exact ⟨v,rfl⟩
  exact (Submodule.mem_orthogonal _ _).mp hr _ (Submodule.mem_span_singleton_self _)

private theorem sphereVolume_replace_radial
    (p : S3) (v : Fin 3 → V3) (w : V4)
    (hv : 0 < physicalFourVolume (Fin.cons (p : V4) (fun i => sphereAmbientTangent p (v i)))) :
    physicalFourVolume (Fin.cons w (fun i => sphereAmbientTangent p (v i))) =
      physicalFourVolume (Fin.cons (p : V4) (fun i => sphereAmbientTangent p (v i))) * inner ℝ (p : V4) w := by
  let T : Fin 3 → V4 := fun i => sphereAmbientTangent p (v i)
  let F : Fin 4 → V4 := Fin.cons (p : V4) T
  have hi : LinearIndependent ℝ F := by
    by_contra h
    exact hv.ne' (physicalFourVolume.toAlternatingMap.map_linearDependent F h)
  let basis := basisOfLinearIndependentOfCardEqFinrank hi (by simp [KnotHolonomy.Dots.SharedGeometry.E4])
  have hb : (basis : Fin 4 → V4) = F := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let L : V4 →ₗ[ℝ] ℝ :=
    { toFun := fun q => (physicalFourVolume.curryLeft q) T
      map_add' := by intro x y; rw [map_add]; rfl
      map_smul' := by intro r x; rw [map_smul]; rfl }
  have H : L = physicalFourVolume F • (innerSL ℝ (p : V4)).toLinearMap := by
    apply basis.ext
    intro i
    rw [congrFun hb i]
    refine Fin.cases ?_ (fun j => ?_) i
    · have hp : ‖(p : V4)‖ = 1 := by
        simpa only [Metric.mem_sphere,dist_zero_right] using p.property
      change (physicalFourVolume.curryLeft (p : V4)) T =
        physicalFourVolume F * inner ℝ (p : V4) (p : V4)
      rw [ContinuousAlternatingMap.curryLeft_apply_apply,real_inner_self_eq_norm_sq,hp]
      change physicalFourVolume F = physicalFourVolume F * (1 : ℝ) ^ 2
      simp
    · change (physicalFourVolume.curryLeft (T j)) T =
        physicalFourVolume F * inner ℝ (p : V4) (T j)
      rw [ContinuousAlternatingMap.curryLeft_apply_apply,sphereAmbientTangent_orthogonal,mul_zero]
      apply physicalFourVolume.map_eq_zero_of_eq _ (i := 0) (j := j.succ)
      · rfl
      · exact (Fin.succ_ne_zero j).symm
  have h : L w = (physicalFourVolume F • (innerSL ℝ (p : V4)).toLinearMap) w := congrArg (fun A : V4 →ₗ[ℝ] ℝ => A w) H
  rw [show physicalFourVolume (Fin.cons w (fun i => sphereAmbientTangent p (v i))) = L w from rfl]
  exact h

/-- Signed volume of the actual outgoing ordinary collar at the seam:
the time-first derivative is strictly negative in the standard physical
four-ball orientation, not a branch-root orientation. -/
theorem actualOutgoingOrdinary_seam_frame_negative
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : S3) (v : Fin 3 → V3)
    (hv : 0 < physicalFourVolume (Fin.cons (p : V4) (fun i => sphereAmbientTangent p (v i)))) :
    physicalFourVolume (fun i =>
      mfderiv EndModel 𝓘(ℝ,V4) (capSphereTimeMap x d) (p,0) (originalSphereTimeFrame v i)) < 0 := by
  let w : V4 := mfderiv EndModel 𝓘(ℝ,V4) (capSphereTimeMap x d) (p,0) (0,1)
  have hclock : (p,0) ∈ capSphereTimeDomain x d :=
    ⟨neg_lt_zero.mpr (actualCapSphereFlowData x d).width_pos,(actualCapSphereFlowData x d).width_pos⟩
  have hw : inner ℝ (p : V4) w = -(1 : ℝ)/2 := by
    have h := actualOutgoingClock_radialComponent x d (p,0) hclock (0,1)
    rw [actualOutgoingClock_zero x d p] at h
    exact h
  have hframe : (fun i =>
      mfderiv EndModel 𝓘(ℝ,V4) (capSphereTimeMap x d) (p,0) (originalSphereTimeFrame v i)) =
      Fin.cons w (fun i => sphereAmbientTangent p (v i)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact actualOutgoingClock_zero_spatialDerivative x d p (v j)
  rw [hframe,sphereVolume_replace_radial p v w hv,hw]
  exact mul_neg_of_pos_of_neg hv (by norm_num)

#print axioms actualOutgoingOrdinary_seam_frame_negative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
