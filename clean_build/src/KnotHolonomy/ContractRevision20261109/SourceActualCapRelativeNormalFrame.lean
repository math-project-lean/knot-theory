import KnotHolonomy.ContractRevision20261109.SourceActualCapNormalComplement

/-!
A whole-cap quotient frame whose actual boundary vectors lie in the original
sphere tangent space. The correction is along the already generated actual
cap-tangent collar field, so its image in the same normal quotient is unchanged.
This does not claim that the canonical knot framing extends to the whole cap.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapRelativeNormalFrame
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SurfaceLocalGeometry SurfaceBoundaryDefiningFunction
open SeifertRadialPushIn (ballDefiner ballDefiner_contDiff)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapSphereCoordinates SourceActualCapTangentDynamics
open SourceActualCapNormalComplement

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capRelativeNormalFrame (p : CapSurface x) : (ℝ × ℝ) →L[ℝ] E4 :=
  capNormalFrame x d p-
    ((fderiv ℝ ballDefiner ((sourceCap x d).map p)).comp (capNormalFrame x d p)).smulRight
      (capField x d ((sourceCap x d).map p))

@[simp] theorem capRelativeNormalFrame_apply (p : CapSurface x) (z : ℝ × ℝ) :
    capRelativeNormalFrame x d p z=capNormalFrame x d p z-
      (fderiv ℝ ballDefiner ((sourceCap x d).map p) (capNormalFrame x d p z))•
        capField x d ((sourceCap x d).map p) := rfl

theorem capNormalCoordinates_capField (p : CapSurface x) :
    capNormalCoordinates x d p (capField x d ((sourceCap x d).map p))=0 := by
  obtain ⟨v,hv⟩ := (actualCapSphereFlowData x d).tangent p
  change mvfderiv boundaryModel (sourceCap x d).map p v=
    capField x d ((sourceCap x d).map p) at hv
  rw [←hv,capNormalCoordinates_tangent]

theorem capRelativeNormalFrame_coordinates (p : CapSurface x) (z : ℝ × ℝ) :
    capNormalCoordinates x d p (capRelativeNormalFrame x d p z)=z := by
  rw [capRelativeNormalFrame_apply,map_sub,map_smul,capNormalCoordinates_frame,
    capNormalCoordinates_capField,smul_zero,sub_zero]

theorem capRelativeNormalFrame_injective (p : CapSurface x) :
    Injective (capRelativeNormalFrame x d p) := by
  intro z w h
  have he := congrArg (capNormalCoordinates x d p) h
  simpa only [capRelativeNormalFrame_coordinates] using he

theorem capRelativeNormalFrame_joint_smooth :
    ContMDiff (boundaryModel.prod 𝓘(ℝ,ℝ × ℝ)) 𝓘(ℝ,E4) ∞
      (fun q : CapSurface x × (ℝ × ℝ) => capRelativeNormalFrame x d q.1 q.2) := by
  have hp : ContMDiff (boundaryModel.prod 𝓘(ℝ,ℝ × ℝ)) 𝓘(ℝ,E4) ∞
      (fun q : CapSurface x × (ℝ × ℝ) => (sourceCap x d).map q.1) :=
    (sourceCap x d).map.contMDiff.comp contMDiff_fst
  have hd := ((ballDefiner_contDiff.fderiv_right (m := ∞) (by simp)).contMDiff.comp hp).clm_apply
    (capNormalFrame_joint_smooth x d)
  have hx := (actualCapSphereFlowData x d).field_smooth.contMDiff.comp hp
  change ContMDiff _ _ _ (fun q : CapSurface x × (ℝ × ℝ) =>
    capNormalFrame x d q.1 q.2-
      (fderiv ℝ ballDefiner ((sourceCap x d).map q.1) (capNormalFrame x d q.1 q.2))•
        capField x d ((sourceCap x d).map q.1))
  exact (capNormalFrame_joint_smooth x d).sub (hd.smul hx)

/-- All corrected fiber directions are tangent to the original sphere at the actual boundary. -/
theorem capRelativeNormalFrame_boundary_definer_zero (p : CapSurface x)
    (hp : boundaryModel.IsBoundaryPoint p) (z : ℝ × ℝ) :
    fderiv ℝ ballDefiner ((sourceCap x d).map p) (capRelativeNormalFrame x d p z)=0 := by
  have hsp : (sourceCap x d).map p∈sphere (0 : E4) 1 :=
    mem_sphere_zero_iff_norm.mpr ((sourceCap x d).norm_eq_one_iff p |>.mpr hp)
  rw [capRelativeNormalFrame_apply,map_sub,map_smul,capField_boundary_definer_speed x d _ hsp,
    smul_eq_mul,mul_one,sub_self]

theorem capRelativeNormalFrame_independent (p : CapSurface x)
    (v : TangentSpace boundaryModel p) (z : ℝ × ℝ)
    (h : mvfderiv boundaryModel (sourceCap x d).map p v+capRelativeNormalFrame x d p z=0) :
    v=0 ∧ z=0 := by
  have hz : z=0 := by
    have he := congrArg (capNormalCoordinates x d p) h
    simpa only [map_add,capNormalCoordinates_tangent,capRelativeNormalFrame_coordinates,
      zero_add,map_zero] using he
  refine ⟨?_,hz⟩
  have hv : mvfderiv boundaryModel (sourceCap x d).map p v=0 := by
    simpa only [hz,map_zero,add_zero] using h
  have he : capTotalDerivative x d p (v,0)=capTotalDerivative x d p (0,0) := by
    change mvfderiv boundaryModel (sourceCap x d).map p v+capNormalFrame x d p 0=
      mvfderiv boundaryModel (sourceCap x d).map p 0+capNormalFrame x d p 0
    simp only [hv,map_zero]
  exact congrArg Prod.fst (capTotalDerivative_injective x d p he)

#print axioms capRelativeNormalFrame_joint_smooth
#print axioms capRelativeNormalFrame_boundary_definer_zero
#print axioms capRelativeNormalFrame_independent
end KnotHolonomy.ContractRevision20261109.SourceActualCapRelativeNormalFrame
