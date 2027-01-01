import KnotHolonomy.ContractRevision20261109.SourceActualCapCoorientation

/-!
The actual two-sided coorientation ribbon of the unchanged SOURCE sphere
surface. Its positive scalar normalisation preserves the given
coorientation. Every fibre is injective, and the zero-section differential
is bijective. Uniform cross-fibre injectivity is a separate next step;
no global curtain neighborhood or lifted retraction is asserted here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCurtainNormalRibbon
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCoorientation
open SeifertRadialPushIn (ambient ambient_contMDiff ambient_norm)

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capTransverse_ne_zero (p : CapSurface x) : capTransverse x d p≠0 := by
  intro h
  have hi := capTransverse_sphere_independent x d p 0 1 (by simp [h])
  norm_num at hi

def capUnitTransverse (p : CapSurface x) : E4 := ‖capTransverse x d p‖⁻¹•capTransverse x d p

theorem capUnitTransverse_unit (p : CapSurface x) : ‖capUnitTransverse x d p‖=1 := by
  simp [capUnitTransverse,norm_smul,norm_ne_zero_iff.mpr (capTransverse_ne_zero x d p)]

theorem capUnitTransverse_smooth : ContMDiff boundaryModel 𝓘(ℝ,E4) ∞ (capUnitTransverse x d) := by
  intro p
  have hnorm : ContDiffAt ℝ ∞ (fun v:E4=>‖v‖) (capTransverse x d p) :=
    contDiffAt_id.norm ℝ (capTransverse_ne_zero x d p)
  have hn := hnorm.comp_contMDiffAt (f:=capTransverse x d) (x:=p)
    (capTransverse_smooth x d p)
  exact (hn.inv₀ (norm_ne_zero_iff.mpr (capTransverse_ne_zero x d p))).smul
    (capTransverse_smooth x d p)

theorem capUnitTransverse_radial (p : CapSurface x) :
    ⟪ambient (sourceCapSphereEmbedding x d) p,capUnitTransverse x d p⟫_ℝ=0 := by
  simp only [capUnitTransverse,real_inner_smul_right,capTransverse_radial_orthogonal,mul_zero]

theorem capUnitTransverse_independent (p : CapSurface x)
    (v : TangentSpace boundaryModel p) (b : ℝ)
    (h : mvfderiv boundaryModel (ambient (sourceCapSphereEmbedding x d)) p v+
      b•capUnitTransverse x d p=0) : v=0 ∧ b=0 := by
  have hi := capTransverse_sphere_independent x d p v (b*‖capTransverse x d p‖⁻¹)
    (by simpa only [capUnitTransverse,smul_smul] using h)
  exact ⟨hi.1,(mul_eq_zero.mp hi.2).resolve_right
    (inv_ne_zero (norm_ne_zero_iff.mpr (capTransverse_ne_zero x d p)))⟩

abbrev CurtainRibbonModel := boundaryModel.prod 𝓘(ℝ,ℝ)

def ribbonDenominator (b : ℝ) : ℝ := Real.sqrt (1+‖b‖^2)
def ribbonScale (b : ℝ) : ℝ := (ribbonDenominator b)⁻¹

theorem ribbonDenominator_pos (b : ℝ) : 0<ribbonDenominator b :=
  Real.sqrt_pos.mpr (by positivity)

theorem ribbonScale_pos (b : ℝ) : 0<ribbonScale b := inv_pos.mpr (ribbonDenominator_pos b)

theorem ribbonDenominator_smooth : ContDiff ℝ ∞ ribbonDenominator :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (fun b=>by positivity)

theorem ribbonScale_smooth : ContDiff ℝ ∞ ribbonScale :=
  ribbonDenominator_smooth.inv (fun b=>(ribbonDenominator_pos b).ne')

def curtainRibbonAmbient (z : CapSurface x × ℝ) : E4 :=
  ribbonScale z.2•(ambient (sourceCapSphereEmbedding x d) z.1+z.2•capUnitTransverse x d z.1)

theorem curtainRibbonNumerator_norm_sq (p : CapSurface x) (b : ℝ) :
    ‖ambient (sourceCapSphereEmbedding x d) p+b•capUnitTransverse x d p‖^2=1+‖b‖^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,capUnitTransverse_radial,
    ambient_norm,norm_smul,capUnitTransverse_unit]
  ring

theorem curtainRibbonAmbient_norm (z : CapSurface x × ℝ) : ‖curtainRibbonAmbient x d z‖=1 := by
  have hs : (ribbonDenominator z.2)^2=1+‖z.2‖^2 := Real.sq_sqrt (by positivity)
  have hn : ‖ambient (sourceCapSphereEmbedding x d) z.1+z.2•capUnitTransverse x d z.1‖=
      ribbonDenominator z.2 := by
    nlinarith [curtainRibbonNumerator_norm_sq x d z.1 z.2,
      norm_nonneg (ambient (sourceCapSphereEmbedding x d) z.1+z.2•capUnitTransverse x d z.1),
      ribbonDenominator_pos z.2]
  rw [curtainRibbonAmbient,norm_smul,ribbonScale,norm_inv,
    Real.norm_of_nonneg (ribbonDenominator_pos z.2).le,hn,
    inv_mul_cancel₀ (ribbonDenominator_pos z.2).ne']

theorem curtainRibbonAmbient_smooth :
    ContMDiff CurtainRibbonModel 𝓘(ℝ,E4) ∞ (curtainRibbonAmbient x d) :=
  (ribbonScale_smooth.contMDiff.comp contMDiff_snd).smul
    (((ambient_contMDiff (sourceCapSphereEmbedding x d)).comp contMDiff_fst).add
      (contMDiff_snd.smul ((capUnitTransverse_smooth x d).comp contMDiff_fst)))

def curtainNormalRibbon (z : CapSurface x × ℝ) : S3 :=
  ⟨curtainRibbonAmbient x d z,mem_sphere_zero_iff_norm.mpr (curtainRibbonAmbient_norm x d z)⟩

theorem curtainNormalRibbon_smooth :
    ContMDiff CurtainRibbonModel (𝓡 3) ∞ (curtainNormalRibbon x d) :=
  (curtainRibbonAmbient_smooth x d).codRestrict_sphere
    (fun z=>mem_sphere_zero_iff_norm.mpr (curtainRibbonAmbient_norm x d z))

@[simp] theorem curtainRibbonAmbient_zero (p : CapSurface x) :
    curtainRibbonAmbient x d (p,0)=ambient (sourceCapSphereEmbedding x d) p := by
  simp [curtainRibbonAmbient,ribbonScale,ribbonDenominator]

@[simp] theorem curtainNormalRibbon_zero (p : CapSurface x) :
    curtainNormalRibbon x d (p,0)=sourceCapSphereEmbedding x d p := by
  apply Subtype.ext
  exact curtainRibbonAmbient_zero x d p

theorem curtainRibbonAmbient_inner_center (p : CapSurface x) (b : ℝ) :
    ⟪ambient (sourceCapSphereEmbedding x d) p,curtainRibbonAmbient x d (p,b)⟫_ℝ=ribbonScale b := by
  simp only [curtainRibbonAmbient,real_inner_smul_right,inner_add_right,
    real_inner_self_eq_norm_sq,ambient_norm,capUnitTransverse_radial]
  ring

theorem curtainNormalRibbon_fiber_injective (p : CapSurface x) :
    Injective (fun b:ℝ=>curtainNormalRibbon x d (p,b)) := by
  intro a b hab
  have ha : curtainRibbonAmbient x d (p,a)=curtainRibbonAmbient x d (p,b) := congrArg Subtype.val hab
  have hs : ribbonScale a=ribbonScale b := by
    have h := congrArg (fun w:E4=>⟪ambient (sourceCapSphereEmbedding x d) p,w⟫_ℝ) ha
    simpa only [curtainRibbonAmbient_inner_center] using h
  have h := congrArg (fun w:E4=>(ribbonScale a)⁻¹•w) ha
  have he : a•capUnitTransverse x d p=b•capUnitTransverse x d p := by
    have he : ambient (sourceCapSphereEmbedding x d) p+a•capUnitTransverse x d p=
        ambient (sourceCapSphereEmbedding x d) p+b•capUnitTransverse x d p := by
      simpa only [curtainRibbonAmbient,←hs,smul_smul,
        inv_mul_cancel₀ (ribbonScale_pos a).ne',one_smul] using h
    exact add_left_cancel he
  have hn : capUnitTransverse x d p≠0 := by
    intro h
    have := capUnitTransverse_unit x d p
    simp [h] at this
  exact (smul_left_injective ℝ hn) he

def ribbonNormalCLM (p : CapSurface x) : ℝ →L[ℝ] E4 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (capUnitTransverse x d p)

theorem curtainRibbonAmbient_fiber_derivative (p : CapSurface x) :
    HasFDerivAt (fun b:ℝ=>curtainRibbonAmbient x d (p,b)) (ribbonNormalCLM x d p) 0 := by
  have hsq : HasFDerivAt (fun b:ℝ=>1+‖b‖^2) (0:ℝ →L[ℝ] ℝ) 0 := by
    convert (hasFDerivAt_const (1:ℝ) (0:ℝ)).add
      (hasStrictFDerivAt_norm_sq (0:ℝ)).hasFDerivAt using 1 <;> first | rfl | simp
  have hden : HasFDerivAt ribbonDenominator (0:ℝ →L[ℝ] ℝ) 0 := by
    convert hsq.sqrt (by simp) using 1 <;> first | rfl | simp
  have hscale : HasFDerivAt ribbonScale (0:ℝ →L[ℝ] ℝ) 0 := by
    convert (hasFDerivAt_inv (by simp [ribbonDenominator] : ribbonDenominator 0≠0)).comp 0 hden using 1
    <;> first | rfl | simp
  have hnum : HasFDerivAt
      (fun b:ℝ=>ambient (sourceCapSphereEmbedding x d) p+b•capUnitTransverse x d p)
      (ribbonNormalCLM x d p) 0 := by
    convert (hasFDerivAt_const (ambient (sourceCapSphereEmbedding x d) p) (0:ℝ)).add
      (ribbonNormalCLM x d p).hasFDerivAt using 1 <;> first | rfl | simp
  convert hscale.smul hnum using 1 <;> first | rfl | simp [ribbonScale,ribbonDenominator]

theorem curtainRibbonAmbient_mvfderiv_zero (p : CapSurface x)
    (w : TangentSpace CurtainRibbonModel (p,(0:ℝ))) :
    mvfderiv CurtainRibbonModel (curtainRibbonAmbient x d) (p,0) w=
      mvfderiv boundaryModel (ambient (sourceCapSphereEmbedding x d)) p w.1+
        w.2•capUnitTransverse x d p := by
  change mfderiv CurtainRibbonModel 𝓘(ℝ,E4) (curtainRibbonAmbient x d) (p,0) w=_
  rw [mfderiv_prod_eq_add_apply ((curtainRibbonAmbient_smooth x d (p,0)).mdifferentiableAt (by simp))]
  have hz : (fun q:CapSurface x=>curtainRibbonAmbient x d (q,0))=
      ambient (sourceCapSphereEmbedding x d) := funext (curtainRibbonAmbient_zero x d)
  rw [hz]
  have hf : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E4) (fun b:ℝ=>curtainRibbonAmbient x d (p,b)) 0=
      ribbonNormalCLM x d p := by
    rw [mfderiv_eq_fderiv,(curtainRibbonAmbient_fiber_derivative x d p).fderiv]
    rfl
  rw [hf]
  rfl

theorem curtainNormalRibbon_mfderiv_zero_bijective (p : CapSurface x) :
    Bijective (mfderiv CurtainRibbonModel (𝓡 3) (curtainNormalRibbon x d) (p,(0:ℝ))) := by
  have hai : Injective (mvfderiv CurtainRibbonModel (curtainRibbonAmbient x d) (p,(0:ℝ))) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro w hw
    change mvfderiv CurtainRibbonModel (curtainRibbonAmbient x d) (p,0) w=0 at hw
    rw [curtainRibbonAmbient_mvfderiv_zero] at hw
    have h := capUnitTransverse_independent x d p w.1 w.2 hw
    exact Prod.ext h.1 h.2
  change Injective (mvfderiv CurtainRibbonModel
    ((Subtype.val:S3→E4) ∘ curtainNormalRibbon x d) (p,(0:ℝ))) at hai
  rw [mvfderiv_comp (p,(0:ℝ))
    ((contMDiff_coe_sphere (m:=∞) (curtainNormalRibbon x d (p,0))).mdifferentiableAt (by simp))
    ((curtainNormalRibbon_smooth x d).mdifferentiableAt (by simp))] at hai
  have hi : Injective (mfderiv CurtainRibbonModel (𝓡 3) (curtainNormalRibbon x d) (p,(0:ℝ))) :=
    Injective.of_comp hai
  have hd : Module.finrank ℝ (TangentSpace CurtainRibbonModel (p,(0:ℝ)))=
      Module.finrank ℝ (TangentSpace (𝓡 3) (curtainNormalRibbon x d (p,0))) := by
    rw [(tangentSpaceCastModel CurtainRibbonModel (p,(0:ℝ))).toLinearEquiv.finrank_eq,
      (tangentSpaceCastModel (𝓡 3) (curtainNormalRibbon x d (p,0))).toLinearEquiv.finrank_eq]
    simp [CurtainRibbonModel,Plane]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

#print axioms curtainNormalRibbon_smooth
#print axioms curtainNormalRibbon_fiber_injective
#print axioms curtainNormalRibbon_mfderiv_zero_bijective
end KnotHolonomy.ContractRevision20261109.SourceActualCurtainNormalRibbon
