import KnotHolonomy.ContractRevision20261109.SourceCapFiniteRepresentativeLocation
import KnotHolonomy.ContractRevision20261109.SourceCapOriginBall

/-! The SAME finite radial body, cut at the common radius 1/4, is the
literal Euclidean cone on its angular loop inside the SAME origin sheet.
The original variable radius is retained in the actual reparametrization.
No local intersection number or Thom/PD identification is supplied here. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology Metric
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCapSmallRadialBody
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Unknotting.KnotType
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapRadialCurtain SourceActualCurtainNormalRibbon SourceActualCurtainRibbonInjectivity
open SourceCapAngularCone SourceCapAngularBodyShrink SourceCapOriginBall
open SourceActualCapSlitSheets SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceCapFiniteRepresentativeLocation

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def smallBodyTime : C(CapSurface x × I,I) where
  toFun q:=⟨((q.2:ℝ)/4)/capRadialScale x d q.1,by
    constructor
    · exact div_nonneg (div_nonneg q.2.property.1 (by norm_num)) (capRadialScale_pos x d q.1).le
    · apply (div_le_one (capRadialScale_pos x d q.1)).mpr
      have h:=(capRadialScale_bounds x d q.1).1
      have ht:=q.2.property.2
      linarith⟩
  continuous_toFun:=by
    have ht:Continuous (fun q:CapSurface x × I=>(q.2:ℝ)/4):=
      (continuous_subtype_val.comp continuous_snd).div_const 4
    exact (ht.div ((capRadialScale_continuous x d).comp continuous_fst)
      (fun q=>(capRadialScale_pos x d q.1).ne')).subtype_mk _

theorem smallBodyTime_lt_one (p : CapSurface x) (t : I) :
    (smallBodyTime x d (p,t):ℝ)<1 := by
  change ((t:ℝ)/4)/capRadialScale x d p<1
  apply (div_lt_one (capRadialScale_pos x d p)).mpr
  have h:=(capRadialScale_bounds x d p).1
  have ht:=t.property.2
  linarith

theorem smallBodyTime_scale (p : CapSurface x) (t : I) :
    capRadialScale x d p*(smallBodyTime x d (p,t):ℝ)=(t:ℝ)/4 := by
  change capRadialScale x d p*(((t:ℝ)/4)/capRadialScale x d p)=(t:ℝ)/4
  field_simp [(capRadialScale_pos x d p).ne']

def smallAngularCone (b : ℝ) : C(CapSurface x × I,OriginBall) where
  toFun q:=⟨angularRadialPoint x d q.1 b ((q.2:ℝ)/4),by
    apply mem_ball_zero_iff.mpr
    rw [angularRadialPoint_norm x d _ _ _ (div_nonneg q.2.property.1 (by norm_num))]
    have ht:=q.2.property.2
    linarith⟩
  continuous_toFun:=by
    have hf:Continuous (fun q:CapSurface x × I=>curtainRibbonAmbient x d (q.1,b)):=
      (curtainRibbonAmbient_smooth x d).continuous.comp (continuous_fst.prodMk continuous_const)
    exact (((continuous_subtype_val.comp continuous_snd).div_const 4).smul hf).subtype_mk _

theorem smallAngularCone_value (b : ℝ) (p : CapSurface x) (t : I) :
    (smallAngularCone x d b (p,t)).val=((t:ℝ)/4)•curtainRibbonAmbient x d (p,b) := rfl

theorem smallAngularCone_norm (b : ℝ) (p : CapSurface x) (t : I) :
    ‖(smallAngularCone x d b (p,t)).val‖=(t:ℝ)/4 :=
  angularRadialPoint_norm x d p b _ (div_nonneg t.property.1 (by norm_num))

theorem smallAngularCone_zero (b : ℝ) (p : CapSurface x) :
    smallAngularCone x d b (p,0)=⟨0,mem_ball_self (by norm_num)⟩ := by
  apply Subtype.ext
  change ((0:ℝ)/4)•curtainRibbonAmbient x d (p,b)=0
  simp

def originSmallSphere : C(S3,OriginBall) where
  toFun z:=⟨(1/4:ℝ)•(z:E4),by
    apply mem_ball_zero_iff.mpr
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0≤(1/4:ℝ)),
      mem_sphere_zero_iff_norm.mp z.property,mul_one]
    norm_num⟩
  continuous_toFun:=by
    apply Continuous.subtype_mk
    exact (continuous_const : Continuous (fun _:S3=>(1/4:ℝ))).smul
      (continuous_subtype_val : Continuous (fun z:S3=>(z:E4)))

theorem smallAngularCone_boundary (b : ℝ) (p : CapSurface x) :
    smallAngularCone x d b (p,1)=originSmallSphere (curtainNormalRibbon x d (p,b)) := by
  apply Subtype.ext
  rfl

theorem smallAngularCone_boundary_normalized (b : ℝ) (p : CapSurface x) :
    ‖(smallAngularCone x d b (p,1)).val‖⁻¹•(smallAngularCone x d b (p,1)).val=
      (curtainNormalRibbon x d (p,b):E4) := by
  rw [smallAngularCone_norm,smallAngularCone_value]
  change ((1:ℝ)/4)⁻¹•(((1:ℝ)/4)•curtainRibbonAmbient x d (p,b))=_
  rw [smul_smul,inv_mul_cancel₀ (by norm_num : (1:ℝ)/4≠0),one_smul]
  rfl

variable (n : ℕ) (e : CapSlitCoverFiber x d n)

def smallAngularBody (b : ℝ) : C(CapSurface x × I,CapFilledCarrier x d n) :=
  (originBallSheet x d n e).comp (smallAngularCone x d b)

theorem smallAngularBody_projection (b : ℝ) (p : CapSurface x) (t : I) :
    (capBranchedProjection x d n (smallAngularBody x d n e b (p,t))).val=
      ((t:ℝ)/4)•curtainRibbonAmbient x d (p,b) := by
  rw [smallAngularBody,ContinuousMap.comp_apply,originBallSheet_projection,smallAngularCone_value]

theorem smallAngularBody_zero (b : ℝ) (p : CapSurface x) :
    smallAngularBody x d n e b (p,0)=capCoverInclusion x d n e.val := by
  rw [smallAngularBody,ContinuousMap.comp_apply,smallAngularCone_zero,originBallSheet_zero]

/-- Literal SAME body on the same sheet, at the original-radius parameter.
The proof is an equality of lifted maps, not just of their projections. -/
theorem smallAngularBody_eq_actual (b : ℝ) (hb : ‖b‖≤curtainRibbonWidth x d)
    (p : CapSurface x) (t : I) :
    smallAngularBody x d n e b (p,t)=
      capAngularBodyShrink x d b hb n e (1,(p,smallBodyTime x d (p,t))) := by
  have hl:(1,(p,smallBodyTime x d (p,t)))∈angularBodyShrinkLocus x b:=
    Or.inr (smallBodyTime_lt_one x d p t)
  rw [capAngularBodyShrink_locus x d b hb n e _ hl]
  change capCoverInclusion x d n (capSlitSheet x d n e
    (originBallToSlit x d (smallAngularCone x d b (p,t))))=_
  apply congrArg (capCoverInclusion x d n)
  apply congrArg (capSlitSheet x d n e)
  apply Subtype.ext
  change angularRadialPoint x d p b ((t:ℝ)/4)=
    angularRadialPoint x d p ((1:ℝ)*b)
      (capRadialScale x d p*(smallBodyTime x d (p,t):ℝ))
  rw [one_mul,smallBodyTime_scale]

theorem smallAngularBody_eq_finite (a : ℝ) (ha : 0<a)
    (haw : a≤SourceCapAngularNormalBox.capAngularBoxWidth x d)
    (positive : Bool) (p : SourceCapAngularNormalBox.CapInteriorCore x d) (t : I) :
    smallAngularBody x d n (capFiniteBodyIndex x d n e positive)
      (capFiniteBodyOffset a positive) (p.val,t)=
        capFiniteBodyPoint x d n a ha haw e positive p (smallBodyTime x d (p.val,t)) :=
  smallAngularBody_eq_actual x d n _ _ (capFiniteBodyOffset_ribbon x d a ha haw positive) _ _

#print axioms smallAngularBody_eq_actual
#print axioms smallAngularBody_eq_finite
#print axioms smallAngularCone_boundary_normalized
end KnotHolonomy.ContractRevision20261109.SourceCapSmallRadialBody
