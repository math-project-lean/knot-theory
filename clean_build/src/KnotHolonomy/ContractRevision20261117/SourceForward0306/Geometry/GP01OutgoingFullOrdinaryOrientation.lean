import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01OutgoingOrdinaryOrientationSeed
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01OutgoingFlowJacobian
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

theorem outgoingOrdinary_derivative_flowReadback
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    (p : S3) (t : ℝ) (v : V3 × ℝ) :
    mvfderiv EndModel (capSphereTimeMap x d) (p,t) v =
      fderiv ℝ (fun y : V4 => capFlow x d y t) p.val
        (mvfderiv EndModel (capSphereTimeMap x d) (p,0) v) := by
  let j : S3 × ℝ → S3 × ℝ := Prod.map id (fun s => s + t)
  let F : V4 → V4 := fun y => capFlow x d y t
  have hs : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun s : ℝ => s+t) :=
    contMDiff_id.add contMDiff_const
  have hj : ContMDiff EndModel EndModel ∞ j := contMDiff_id.prodMap hs
  have hF : ContDiff ℝ ∞ F :=
    (actualCapSphereFlowData x d).smooth.comp (contDiff_id.prodMk contDiff_const)
  have ht : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun s : ℝ => s+t) 0 = ContinuousLinearMap.id ℝ ℝ := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id (0 : ℝ)).add_const t).fderiv
  have hJ : mfderiv EndModel EndModel j (p,0) v = v := by
    change mfderiv EndModel EndModel (Prod.map id (fun s : ℝ => s+t)) (p,0) v = v
    rw [mfderiv_prodMap mdifferentiableAt_id ((hs (0 : ℝ)).mdifferentiableAt (by simp)),mfderiv_id]
    change (v.1,mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun s : ℝ => s+t) 0 v.2) = v
    rw [ht]
    rfl
  have heq : capSphereTimeMap x d ∘ j = F ∘ capSphereTimeMap x d := by
    funext q
    exact (actualCapSphereFlowData x d).add q.1.val q.2 t
  have hj0 : j (p,0) = (p,t) := by simp [j,Prod.map]
  have H₁ : mvfderiv EndModel (capSphereTimeMap x d ∘ j) (p,0) v =
      mvfderiv EndModel (capSphereTimeMap x d) (p,t) v := by
    rw [mvfderiv_comp (p,0)
      (((capSphereTimeMap_contMDiff x d) (j (p,0))).mdifferentiableAt (by simp))
      ((hj (p,0)).mdifferentiableAt (by simp))]
    change mvfderiv EndModel (capSphereTimeMap x d) (j (p,0))
      (mfderiv EndModel EndModel j (p,0) v) = _
    rw [hJ,hj0]
  have H₂ : mvfderiv EndModel (F ∘ capSphereTimeMap x d) (p,0) v =
      fderiv ℝ F p.val (mvfderiv EndModel (capSphereTimeMap x d) (p,0) v) := by
    rw [mvfderiv_comp (p,0)
      ((hF.differentiable (by simp) (capSphereTimeMap x d (p,0))).mdifferentiableAt)
      (((capSphereTimeMap_contMDiff x d) (p,0)).mdifferentiableAt (by simp)),mvfderiv_eq_fderiv]
    change fderiv ℝ F (capSphereTimeMap x d (p,0))
      (mvfderiv EndModel (capSphereTimeMap x d) (p,0) v) = _
    rw [actualOutgoingClock_zero]
  exact H₁.symm.trans ((congrArg (fun g : S3 × ℝ → V4 => mvfderiv EndModel g (p,0) v) heq).trans H₂)

/-- The standard outgoing ordinary cap four-volume is negative on every
positive spherical frame followed by the original inward clock in time-first
order. This is the actual ordinary flow and holds on the entire collar. -/
theorem actualOutgoingOrdinary_timeFirst_frame_negative
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : S3) (t : ℝ) (v : Fin 3 → V3)
    (hv : 0 < physicalFourVolume (Fin.cons (p : V4) (fun i => sphereAmbientTangent p (v i)))) :
    physicalFourVolume (fun i =>
      mvfderiv EndModel (capSphereTimeMap x d) (p,t) (originalSphereTimeFrame v i)) < 0 := by
  let w : Fin 4 → V4 := fun i =>
    mvfderiv EndModel (capSphereTimeMap x d) (p,0) (originalSphereTimeFrame v i)
  let L := fderiv ℝ (fun y : V4 => capFlow x d y t) p.val
  have H : (fun i => mvfderiv EndModel (capSphereTimeMap x d) (p,t) (originalSphereTimeFrame v i)) =
      L ∘ w := funext (fun i => outgoingOrdinary_derivative_flowReadback x d p t _)
  rw [H,physicalFourVolume_map]
  exact mul_neg_of_pos_of_neg (actualOutgoingSpatialFlow_jacobian_pos x d p.val t)
    (actualOutgoingOrdinary_seam_frame_negative x d p v hv)

#print axioms actualOutgoingOrdinary_timeFirst_frame_negative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
