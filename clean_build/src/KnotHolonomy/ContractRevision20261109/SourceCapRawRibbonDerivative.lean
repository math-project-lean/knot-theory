import KnotHolonomy.ContractRevision20261109.SourceCapRawOffsetRibbon

/-! The actual SOURCE raw normal has positive speed in the SAME angular
ribbon coordinate. Its speed is the literal norm of the transported raw
normal. This derives the coorientation from the actual maps at the zero
section, without choosing a sign or adding a coorientation premise. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapRawRibbonDerivative
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCoorientation SourceActualCurtainNormalRibbon
open SourceCurtainStarTube SourceCapRawOffsetRibbon

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capRawAmbientCurve (p : CapSurface x) (b : ℝ) : E4 :=
  capRawAmbient x d (capRawInclusion x p+b•capRawNormal x p)

theorem capRawAmbientCurve_hasDerivAt (p : CapSurface x) :
    HasDerivAt (capRawAmbientCurve x d p) (capTransverse x d p) 0 := by
  have hN : HasDerivAt (fun b:ℝ=>capRawInclusion x p+b•capRawNormal x p)
      (capRawNormal x p) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (capRawNormal x p)).const_add (capRawInclusion x p)
  have hF:=((capRawAmbient_smooth x d).differentiable (by simp))
    (capRawInclusion x p+(0:ℝ)•capRawNormal x p)
  have h:=hF.hasFDerivAt.comp_hasDerivAt (0:ℝ) hN
  convert h using 1 <;> first | rfl | simp only [zero_smul,add_zero,capTransverse,capRawAmbientCurve,Function.comp_def]

def capRawRibbonCurve (p : CapSurface x) (b : ℝ) : CapSurface x × ℝ :=
  capRawRibbonParameters x d (p,b)

theorem capRawRibbonCurve_zero (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    capRawRibbonCurve x d p 0=(p,0) := capRawRibbonParameters_zero x d p hp

theorem capRawRibbonCurve_smoothAt (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    ContMDiffAt 𝓘(ℝ,ℝ) CurtainRibbonModel ∞ (capRawRibbonCurve x d p) 0 := by
  have hP:ContMDiffAt CurtainRibbonModel CurtainRibbonModel ∞ (capRawRibbonParameters x d) (p,0):=
    (capRawRibbonParameters_smooth x d (p,0) (capRawRibbonDomain_zero x d p hp)).contMDiffAt
      ((capRawRibbonDomain_isOpen x d).mem_nhds (capRawRibbonDomain_zero x d p hp))
  exact hP.comp 0 (contMDiffAt_const.prodMk contMDiffAt_id)

theorem capRawRibbonCurve_eventual_readback (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    (curtainRibbonAmbient x d ∘ capRawRibbonCurve x d p)=ᶠ[𝓝 (0:ℝ)] capRawAmbientCurve x d p := by
  have hD:∀ᶠ b:ℝ in 𝓝 0,(p,b)∈capRawRibbonDomain x d:=
    (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds
      ((capRawRibbonDomain_isOpen x d).mem_nhds (capRawRibbonDomain_zero x d p hp))
  filter_upwards [hD] with b hb
  exact congrArg Subtype.val (capRawRibbonParameters_readback x d (p,b) hb)

def capRawRibbonVelocity (p : CapSurface x) : TangentSpace CurtainRibbonModel (p,(0:ℝ)) :=
  mfderiv 𝓘(ℝ,ℝ) CurtainRibbonModel (capRawRibbonCurve x d p) 0
    ((NormedSpace.fromTangentSpace (𝕜:=ℝ) (0:ℝ)).symm 1)

theorem capRawRibbonVelocity_ambient (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    mvfderiv boundaryModel (SeifertRadialPushIn.ambient (sourceCapSphereEmbedding x d)) p
        (capRawRibbonVelocity x d p).1+
      (capRawRibbonVelocity x d p).2•capUnitTransverse x d p=capTransverse x d p := by
  have hC:MDifferentiableAt 𝓘(ℝ,ℝ) CurtainRibbonModel (capRawRibbonCurve x d p) 0:=
    (capRawRibbonCurve_smoothAt x d p hp).mdifferentiableAt (by simp)
  have hF:MDifferentiableAt CurtainRibbonModel 𝓘(ℝ,E4) (curtainRibbonAmbient x d)
      (capRawRibbonCurve x d p 0):=
    (curtainRibbonAmbient_smooth x d).mdifferentiableAt (by simp)
  have hchain:=mvfderiv_comp_apply (0:ℝ) hF hC
    ((NormedSpace.fromTangentSpace (𝕜:=ℝ) (0:ℝ)).symm 1)
  have he:fderiv ℝ (curtainRibbonAmbient x d ∘ capRawRibbonCurve x d p) 0=
      fderiv ℝ (capRawAmbientCurve x d p) 0:=
    (capRawRibbonCurve_eventual_readback x d p hp).fderiv_eq
  have hval:fderiv ℝ (capRawAmbientCurve x d p) 0 1=capTransverse x d p:=by
    rw [(capRawAmbientCurve_hasDerivAt x d p).hasFDerivAt.fderiv]
    simp
  have hh:mvfderiv CurtainRibbonModel (curtainRibbonAmbient x d)
      (capRawRibbonCurve x d p 0) (capRawRibbonVelocity x d p)=capTransverse x d p:=by
    simpa only [mvfderiv_eq_fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply,he,hval,capRawRibbonVelocity] using hchain.symm
  rw [capRawRibbonCurve_zero x d p hp,curtainRibbonAmbient_mvfderiv_zero] at hh
  exact hh

theorem capRawRibbonVelocity_normal (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    (capRawRibbonVelocity x d p).2=‖capTransverse x d p‖ := by
  have hn:‖capTransverse x d p‖•capUnitTransverse x d p=capTransverse x d p:=by
    rw [capUnitTransverse,smul_smul,mul_inv_cancel₀
      (norm_ne_zero_iff.mpr (capTransverse_ne_zero x d p)),one_smul]
  have h0:mvfderiv boundaryModel (SeifertRadialPushIn.ambient (sourceCapSphereEmbedding x d)) p
        (capRawRibbonVelocity x d p).1+
      ((capRawRibbonVelocity x d p).2-‖capTransverse x d p‖)•capUnitTransverse x d p=0:=by
    rw [sub_smul]
    calc
      _=(mvfderiv boundaryModel (SeifertRadialPushIn.ambient (sourceCapSphereEmbedding x d)) p
        (capRawRibbonVelocity x d p).1+(capRawRibbonVelocity x d p).2•capUnitTransverse x d p)-
        ‖capTransverse x d p‖•capUnitTransverse x d p:=by abel
      _=0:=by rw [capRawRibbonVelocity_ambient x d p hp,hn,sub_self]
  exact sub_eq_zero.mp (capUnitTransverse_independent x d p _ _ h0).2

def capRawRibbonNormal (p : CapSurface x) (b : ℝ) : ℝ := (capRawRibbonCurve x d p b).2

theorem capRawRibbonNormal_zero (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    capRawRibbonNormal x d p 0=0 := congrArg Prod.snd (capRawRibbonCurve_zero x d p hp)

theorem capRawRibbonNormal_hasDerivAt (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    HasDerivAt (capRawRibbonNormal x d p) ‖capTransverse x d p‖ 0 := by
  have hC:=capRawRibbonCurve_smoothAt x d p hp
  have hS:ContMDiffAt CurtainRibbonModel 𝓘(ℝ,ℝ) ∞
      (Prod.snd:CapSurface x × ℝ→ℝ) (capRawRibbonCurve x d p 0):=contMDiffAt_snd
  have hc:=mfderiv_comp (0:ℝ) (hS.mdifferentiableAt (by simp)) (hC.mdifferentiableAt (by simp))
  rw [mfderiv_snd,mfderiv_eq_fderiv] at hc
  have hv:fderiv ℝ (capRawRibbonNormal x d p) 0 1=(capRawRibbonVelocity x d p).2:=by
    exact congrArg (fun T:ℝ→L[ℝ]ℝ=>T 1) hc
  have hd:DifferentiableAt ℝ (capRawRibbonNormal x d p) 0:=
    hC.snd.contDiffAt.differentiableAt (by simp)
  have hh:=hd.hasFDerivAt.hasDerivAt
  rw [hv,capRawRibbonVelocity_normal x d p hp] at hh
  exact hh

theorem capRawRibbonNormal_derivative_pos (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    0<deriv (capRawRibbonNormal x d p) 0 := by
  rw [(capRawRibbonNormal_hasDerivAt x d p hp).deriv]
  exact norm_pos_iff.mpr (capTransverse_ne_zero x d p)

#print axioms capRawRibbonNormal_hasDerivAt
#print axioms capRawRibbonNormal_derivative_pos
end KnotHolonomy.ContractRevision20261109.SourceCapRawRibbonDerivative
