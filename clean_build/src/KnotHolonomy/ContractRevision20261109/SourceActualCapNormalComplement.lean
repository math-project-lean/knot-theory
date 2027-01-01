import KnotHolonomy.ContractRevision20261109.SourceActualCapCoorientation

/-!
A generated global normal quotient frame of the unchanged radial cap.
The actual derivative of the cap, the radius, and the transported raw normal
form an invertible four-dimensional linear map at every point, including the
boundary. This supplies a complement; it does not extend a prescribed boundary
framing, nor does it identify native-radius and complex-power smooth charts.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapNormalComplement
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry SurfaceBoundaryDefiningFunction
open SeifertRadialPushIn (ambient ambient_contMDiff ambient_norm ambient_derivative_orthogonal
  scale tau)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCoorientation

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capNormalFrame (p : CapSurface x) : (ℝ × ℝ) →L[ℝ] E4 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ambient (sourceCapSphereEmbedding x d) p)+
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (capTransverse x d p)

@[simp] theorem capNormalFrame_apply (p : CapSurface x) (z : ℝ × ℝ) :
    capNormalFrame x d p z=z.1•ambient (sourceCapSphereEmbedding x d) p+
      z.2•capTransverse x d p := rfl

theorem capNormalFrame_values_smooth (z : ℝ × ℝ) :
    ContMDiff boundaryModel 𝓘(ℝ,E4) ∞ (fun p => capNormalFrame x d p z) := by
  change ContMDiff boundaryModel 𝓘(ℝ,E4) ∞
    (fun p => z.1•ambient (sourceCapSphereEmbedding x d) p+z.2•capTransverse x d p)
  have ha : ContMDiff boundaryModel 𝓘(ℝ,ℝ) ∞ (fun _ : CapSurface x => z.1) := contMDiff_const
  have hb : ContMDiff boundaryModel 𝓘(ℝ,ℝ) ∞ (fun _ : CapSurface x => z.2) := contMDiff_const
  exact (ha.smul (ambient_contMDiff (sourceCapSphereEmbedding x d))).add
    (hb.smul (capTransverse_smooth x d))

theorem capNormalFrame_joint_smooth :
    ContMDiff (boundaryModel.prod 𝓘(ℝ,ℝ × ℝ)) 𝓘(ℝ,E4) ∞
      (fun q : CapSurface x × (ℝ × ℝ) => capNormalFrame x d q.1 q.2) := by
  have hp : ContMDiff (boundaryModel.prod 𝓘(ℝ,ℝ × ℝ)) boundaryModel ∞
      (Prod.fst : CapSurface x × (ℝ × ℝ) → CapSurface x) := contMDiff_fst
  have ha : ContMDiff (boundaryModel.prod 𝓘(ℝ,ℝ × ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun q : CapSurface x × (ℝ × ℝ) => q.2.1) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contMDiff.comp contMDiff_snd
  have hb : ContMDiff (boundaryModel.prod 𝓘(ℝ,ℝ × ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun q : CapSurface x × (ℝ × ℝ) => q.2.2) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contMDiff.comp contMDiff_snd
  change ContMDiff _ _ _ (fun q : CapSurface x × (ℝ × ℝ) =>
    q.2.1•ambient (sourceCapSphereEmbedding x d) q.1+q.2.2•capTransverse x d q.1)
  exact (ha.smul ((ambient_contMDiff (sourceCapSphereEmbedding x d)).comp hp)).add
    (hb.smul ((capTransverse_smooth x d).comp hp))

/-- Pointwise independence is proved using the genuine radial derivative formula. -/
theorem capNormalFrame_independent (p : CapSurface x)
    (v : TangentSpace boundaryModel p) (a b : ℝ)
    (h : mvfderiv boundaryModel (sourceCap x d).map p v+
      a•ambient (sourceCapSphereEmbedding x d) p+b•capTransverse x d p=0) :
    v=0 ∧ a=0 ∧ b=0 := by
  have ha : a=(sourceCap x d).delta*
      mvfderiv boundaryModel (tau (sourceCapSphereEmbedding x d)) p v := by
    have hh := congrArg (fun y : E4 => ⟪ambient (sourceCapSphereEmbedding x d) p,y⟫_ℝ) h
    rw [(sourceCap x d).derivative] at hh
    simp only [inner_add_right,inner_sub_right,real_inner_smul_right,
      ambient_derivative_orthogonal,capTransverse_radial_orthogonal,real_inner_self_eq_norm_sq,
      ambient_norm,one_pow,mul_one,mul_zero,zero_sub,add_zero,inner_zero_right] at hh
    linarith
  have hs : 0<scale (sourceCapSphereEmbedding x d) (sourceCap x d).delta p :=
    lt_trans (by norm_num) ((sourceCap x d).scale_bounds p).1
  have hh : mvfderiv boundaryModel (ambient (sourceCapSphereEmbedding x d)) p
      (scale (sourceCapSphereEmbedding x d) (sourceCap x d).delta p•v)+
        b•capTransverse x d p=0 := by
    rw [map_smul]
    rw [(sourceCap x d).derivative,ha] at h
    simpa only [sub_add_cancel] using h
  obtain ⟨hv,hb⟩ := capTransverse_sphere_independent x d p _ b hh
  have hv0 : v=0 := (smul_eq_zero.mp hv).resolve_left (ne_of_gt hs)
  refine ⟨hv0,?_,hb⟩
  simpa only [hv0,map_zero,mul_zero] using ha

def capTotalDerivative (p : CapSurface x) :
    (TangentSpace boundaryModel p × (ℝ × ℝ)) →L[ℝ] E4 :=
  (mvfderiv boundaryModel (sourceCap x d).map p).comp
      (ContinuousLinearMap.fst ℝ (TangentSpace boundaryModel p) (ℝ × ℝ))+
    (capNormalFrame x d p).comp
      (ContinuousLinearMap.snd ℝ (TangentSpace boundaryModel p) (ℝ × ℝ))

@[simp] theorem capTotalDerivative_apply (p : CapSurface x)
    (w : TangentSpace boundaryModel p × (ℝ × ℝ)) :
    capTotalDerivative x d p w=mvfderiv boundaryModel (sourceCap x d).map p w.1+
      (w.2.1•ambient (sourceCapSphereEmbedding x d) p+w.2.2•capTransverse x d p) := rfl

theorem capTotalDerivative_injective (p : CapSurface x) :
    Injective (capTotalDerivative x d p) := by
  apply (capTotalDerivative x d p).toLinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro w hw
  change capTotalDerivative x d p w=0 at hw
  have h := capNormalFrame_independent x d p w.1 w.2.1 w.2.2
    (by simpa only [capTotalDerivative_apply,add_assoc] using hw)
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

theorem capTotalDerivative_bijective (p : CapSurface x) :
    Bijective (capTotalDerivative x d p) := by
  have hd : Module.finrank ℝ (TangentSpace boundaryModel p × (ℝ × ℝ))=
      Module.finrank ℝ E4 := by
    rw [Module.finrank_prod,Module.finrank_prod]
    rw [(tangentSpaceCastModel boundaryModel p).toLinearEquiv.finrank_eq]
    simp [E4,KnotHolonomy.Unknotting.SphereChart.E4]
  exact ⟨capTotalDerivative_injective x d p,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp
      (capTotalDerivative_injective x d p)⟩

/-- Every actual ambient vector has a unique native tangent and normal pair. -/
def capNormalSplitting (p : CapSurface x) :
    (TangentSpace boundaryModel p × (ℝ × ℝ)) ≃L[ℝ] E4 :=
  (LinearEquiv.ofBijective (capTotalDerivative x d p).toLinearMap
    (capTotalDerivative_bijective x d p)).toContinuousLinearEquiv

@[simp] theorem capNormalSplitting_apply (p : CapSurface x)
    (w : TangentSpace boundaryModel p × (ℝ × ℝ)) :
    capNormalSplitting x d p w=capTotalDerivative x d p w := rfl

/-- Actual coordinates on the normal quotient of the original tangent image. -/
def capNormalCoordinates (p : CapSurface x) : E4 →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ (TangentSpace boundaryModel p) (ℝ × ℝ)).comp
    (capNormalSplitting x d p).symm.toContinuousLinearMap

theorem capNormalCoordinates_frame (p : CapSurface x) (z : ℝ × ℝ) :
    capNormalCoordinates x d p (capNormalFrame x d p z)=z := by
  have h : capNormalSplitting x d p (0,z)=capNormalFrame x d p z := by
    change mvfderiv boundaryModel (sourceCap x d).map p 0+capNormalFrame x d p z=_
    rw [map_zero,zero_add]
  rw [←h]
  change ((capNormalSplitting x d p).symm (capNormalSplitting x d p (0,z))).2=z
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem capNormalCoordinates_tangent (p : CapSurface x)
    (v : TangentSpace boundaryModel p) :
    capNormalCoordinates x d p (mvfderiv boundaryModel (sourceCap x d).map p v)=0 := by
  have h : capNormalSplitting x d p (v,0)=mvfderiv boundaryModel (sourceCap x d).map p v := by
    change mvfderiv boundaryModel (sourceCap x d).map p v+capNormalFrame x d p 0=_
    rw [map_zero,add_zero]
  rw [←h]
  change ((capNormalSplitting x d p).symm (capNormalSplitting x d p (v,0))).2=0
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem capNormalCoordinates_zero_iff (p : CapSurface x) (y : E4) :
    capNormalCoordinates x d p y=0 ↔
      y∈(mvfderiv boundaryModel (sourceCap x d).map p).range := by
  constructor
  · intro h
    change ∃ v, mvfderiv boundaryModel (sourceCap x d).map p v=y
    refine ⟨((capNormalSplitting x d p).symm y).1,?_⟩
    have hs := (capNormalSplitting x d p).apply_symm_apply y
    change mvfderiv boundaryModel (sourceCap x d).map p ((capNormalSplitting x d p).symm y).1+
      capNormalFrame x d p ((capNormalSplitting x d p).symm y).2=y at hs
    change ((capNormalSplitting x d p).symm y).2=0 at h
    simpa only [h,map_zero,add_zero] using hs
  · rintro ⟨v,hv⟩
    change mvfderiv boundaryModel (sourceCap x d).map p v=y at hv
    rw [←hv,capNormalCoordinates_tangent]

theorem capNormalFrame_injective (p : CapSurface x) :
    Injective (capNormalFrame x d p) := by
  intro z w h
  have he := congrArg (capNormalCoordinates x d p) h
  simpa only [capNormalCoordinates_frame] using he

#print axioms capNormalFrame_independent
#print axioms capTotalDerivative_bijective
#print axioms capNormalSplitting
end KnotHolonomy.ContractRevision20261109.SourceActualCapNormalComplement
