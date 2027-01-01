import KnotHolonomy.ContractRevision20261109.SourceSphereBoundaryDifferential

/-!
The full-time boundary extension and the SAME original coorientation yield
an actual three-dimensional sphere map around the original knot. At its
zero section the complete differential is invertible. No local openness is
deduced just from smoothness; the inverse theorem is the next explicit step.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceSphereBoundaryRibbon
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry
open SeifertRadialPushIn (unitDirection unitDirection_contMDiffAt unitDirection_contMDiffOn
  unitDirection_smul_sphere smul_sphere_ne_zero ambient)
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryParameter SourceActualCapIntrinsicCollar
open SourceActualSphereBoundaryExtension SourceActualCurtainNormalRibbon SourceSphereBoundaryDifferential

local instance : Fact (Module.finrank ℝ E4 = 3+1) := ⟨finrank_euclideanSpace_fin⟩

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

abbrev SphereBoundaryRibbonSource := (Circle × ℝ) × ℝ
abbrev SphereBoundaryRibbonModel := SphereBoundaryTimeModel.prod 𝓘(ℝ,ℝ)

def sphereBoundaryRibbonVector (q : SphereBoundaryRibbonSource) : E4 :=
  sphereBoundaryExtensionAmbient x d q.1+
    q.2•capUnitTransverse x d (sourceCapBoundaryMap x d q.1.1)

theorem sphereBoundaryRibbonVector_smoothAt (k : Circle) :
    ContMDiffAt SphereBoundaryRibbonModel 𝓘(ℝ,E4) ∞
      (sphereBoundaryRibbonVector x d) ((k,0),0) := by
  have hn : ContMDiff SphereBoundaryRibbonModel 𝓘(ℝ,E4) ∞
      (fun q : SphereBoundaryRibbonSource=>capUnitTransverse x d (sourceCapBoundaryMap x d q.1.1)) :=
    (capUnitTransverse_smooth x d).comp
      ((sourceCapBoundaryMap x d).contMDiff.comp (contMDiff_fst.comp contMDiff_fst))
  exact ((sphereBoundaryExtensionAmbient_smoothAt x d k).comp ((k,0),0)
    contMDiff_fst.contMDiffAt).add (contMDiff_snd.contMDiffAt.smul hn.contMDiffAt)

theorem sphereBoundaryRibbonVector_ne_zero (k : Circle) :
    sphereBoundaryRibbonVector x d ((k,0),0)≠0 := by
  have he : sphereBoundaryRibbonVector x d ((k,0),0)=(d.representative k:E4) := by
    simp [sphereBoundaryRibbonVector,sphereBoundaryExtensionAmbient,sphereBoundaryExtension_zero]
  rw [he]
  simpa only [one_smul] using smul_sphere_ne_zero 1 (by norm_num) (d.representative k)

def sphereBoundaryRibbon (q : SphereBoundaryRibbonSource) : S3 :=
  unitDirection (sphereBoundaryRibbonVector x d q)

def sphereBoundaryRibbonTimeDomain : Set SphereBoundaryRibbonSource :=
  {q | q.1∈sphereBoundaryExtensionDomain x d}

theorem sphereBoundaryRibbonTimeDomain_isOpen : IsOpen (sphereBoundaryRibbonTimeDomain x d) :=
  (sphereBoundaryExtensionDomain_isOpen x d).preimage continuous_fst

theorem sphereBoundaryRibbonVector_smoothOn :
    ContMDiffOn SphereBoundaryRibbonModel 𝓘(ℝ,E4) ∞
      (sphereBoundaryRibbonVector x d) (sphereBoundaryRibbonTimeDomain x d) := by
  have hh : ContMDiffOn SphereBoundaryTimeModel 𝓘(ℝ,E4) ∞
      (sphereBoundaryExtensionAmbient x d) (sphereBoundaryExtensionDomain x d) :=
    contMDiff_coe_sphere.comp_contMDiffOn (sphereBoundaryExtension_smooth x d)
  have hn : ContMDiff SphereBoundaryRibbonModel 𝓘(ℝ,E4) ∞
      (fun q : SphereBoundaryRibbonSource=>capUnitTransverse x d (sourceCapBoundaryMap x d q.1.1)) :=
    (capUnitTransverse_smooth x d).comp
      ((sourceCapBoundaryMap x d).contMDiff.comp (contMDiff_fst.comp contMDiff_fst))
  exact (hh.comp contMDiff_fst.contMDiffOn (fun _ h=>h)).add
    (contMDiff_snd.contMDiffOn.smul hn.contMDiffOn)

def sphereBoundaryRibbonSmoothDomain : Set SphereBoundaryRibbonSource :=
  sphereBoundaryRibbonTimeDomain x d ∩ (sphereBoundaryRibbonVector x d) ⁻¹' {v:E4 | v≠0}

theorem sphereBoundaryRibbonSmoothDomain_isOpen : IsOpen (sphereBoundaryRibbonSmoothDomain x d) :=
  (sphereBoundaryRibbonVector_smoothOn x d).continuousOn.isOpen_inter_preimage
    (sphereBoundaryRibbonTimeDomain_isOpen x d) isOpen_ne

theorem sphereBoundaryRibbonSmoothDomain_zero (k : Circle) :
    ((k,0),0)∈sphereBoundaryRibbonSmoothDomain x d :=
  ⟨sphereBoundaryExtensionDomain_zero x d k,sphereBoundaryRibbonVector_ne_zero x d k⟩

theorem sphereBoundaryRibbon_smoothOn :
    ContMDiffOn SphereBoundaryRibbonModel (𝓡 3) ∞
      (sphereBoundaryRibbon x d) (sphereBoundaryRibbonSmoothDomain x d) :=
  unitDirection_contMDiffOn.comp
    ((sphereBoundaryRibbonVector_smoothOn x d).mono (fun _ h=>h.1)) (fun _ h=>h.2)

theorem sphereBoundaryRibbon_smoothAt (k : Circle) :
    ContMDiffAt SphereBoundaryRibbonModel (𝓡 3) ∞
      (sphereBoundaryRibbon x d) ((k,0),0) :=
  (unitDirection_contMDiffAt (sphereBoundaryRibbonVector_ne_zero x d k)).comp ((k,0),0)
    (sphereBoundaryRibbonVector_smoothAt x d k)

@[simp] theorem sphereBoundaryRibbon_zero (q : Circle × ℝ) :
    sphereBoundaryRibbon x d (q,0)=sphereBoundaryExtension x d q := by
  change unitDirection (sphereBoundaryExtensionAmbient x d q+0•_)=_
  rw [zero_smul,add_zero]
  simpa only [one_smul,sphereBoundaryExtensionAmbient] using
    unitDirection_smul_sphere 1 (by norm_num) (sphereBoundaryExtension x d q)

theorem curtainNormalRibbon_normalization (p : CapSurface x) (b : ℝ) :
    unitDirection (ambient (sourceCapSphereEmbedding x d) p+b•capUnitTransverse x d p)=
      curtainNormalRibbon x d (p,b) := by
  have he : ribbonDenominator b•(curtainNormalRibbon x d (p,b):E4)=
      ambient (sourceCapSphereEmbedding x d) p+b•capUnitTransverse x d p := by
    change ribbonDenominator b•(ribbonScale b•_)=_
    rw [smul_smul]
    simp only [ribbonScale,mul_inv_cancel₀ (ribbonDenominator_pos b).ne',one_smul]
  rw [←he]
  exact unitDirection_smul_sphere (ribbonDenominator b) (ribbonDenominator_pos b) _

theorem sphereBoundaryRibbon_time_zero (k : Circle) (b : ℝ) :
    sphereBoundaryRibbon x d ((k,0),b)=
      curtainNormalRibbon x d (sourceCapBoundaryMap x d k,b) := by
  unfold sphereBoundaryRibbon sphereBoundaryRibbonVector sphereBoundaryExtensionAmbient
  rw [sphereBoundaryExtension_zero,←sourceCapBoundaryMap_sphere_value x d k]
  exact curtainNormalRibbon_normalization x d _ b

def sphereBoundaryRibbonAmbient (q : SphereBoundaryRibbonSource) : E4 :=
  sphereBoundaryRibbon x d q

theorem sphereBoundaryRibbonAmbient_smoothAt (k : Circle) :
    ContMDiffAt SphereBoundaryRibbonModel 𝓘(ℝ,E4) ∞
      (sphereBoundaryRibbonAmbient x d) ((k,0),0) :=
  (contMDiff_coe_sphere (sphereBoundaryRibbon x d ((k,0),0))).comp ((k,0),0)
    (sphereBoundaryRibbon_smoothAt x d k)

theorem sphereBoundaryRibbonAmbient_derivative (k : Circle)
    (w : TangentSpace SphereBoundaryRibbonModel ((k,(0:ℝ)),(0:ℝ))) :
    mvfderiv SphereBoundaryRibbonModel (sphereBoundaryRibbonAmbient x d) ((k,0),0) w=
      mvfderiv SphereBoundaryTimeModel (sphereBoundaryExtensionAmbient x d) (k,0) w.1+
        w.2•capUnitTransverse x d (sourceCapBoundaryMap x d k) := by
  change mfderiv SphereBoundaryRibbonModel 𝓘(ℝ,E4) (sphereBoundaryRibbonAmbient x d) ((k,0),0) w=_
  rw [mfderiv_prod_eq_add_apply
    ((sphereBoundaryRibbonAmbient_smoothAt x d k).mdifferentiableAt (by simp))]
  have hbase : (fun q : Circle × ℝ=>sphereBoundaryRibbonAmbient x d (q,0))=
      sphereBoundaryExtensionAmbient x d := by
    funext q
    exact congrArg Subtype.val (sphereBoundaryRibbon_zero x d q)
  have hnormal : (fun b : ℝ=>sphereBoundaryRibbonAmbient x d ((k,0),b))=
      (fun b : ℝ=>curtainRibbonAmbient x d (sourceCapBoundaryMap x d k,b)) := by
    funext b
    exact congrArg Subtype.val (sphereBoundaryRibbon_time_zero x d k b)
  rw [hbase,hnormal,mfderiv_eq_fderiv,
    (curtainRibbonAmbient_fiber_derivative x d (sourceCapBoundaryMap x d k)).fderiv]
  rfl

theorem sphereBoundaryRibbon_zero_derivative_bijective (k : Circle) :
    Bijective (mfderiv SphereBoundaryRibbonModel (𝓡 3) (sphereBoundaryRibbon x d) ((k,0),0)) := by
  have hai : Injective (mvfderiv SphereBoundaryRibbonModel (sphereBoundaryRibbonAmbient x d) ((k,0),0)) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro w hw
    change mvfderiv SphereBoundaryRibbonModel (sphereBoundaryRibbonAmbient x d) ((k,0),0) w=0 at hw
    rw [sphereBoundaryRibbonAmbient_derivative] at hw
    have h := sphereBoundaryExtension_tangent_independent x d k w.1 w.2 hw
    exact Prod.ext h.1 h.2
  change Injective (mvfderiv SphereBoundaryRibbonModel
    ((Subtype.val:S3→E4) ∘ sphereBoundaryRibbon x d) ((k,0),0)) at hai
  rw [mvfderiv_comp ((k,0),0)
    ((contMDiff_coe_sphere (m:=∞) (sphereBoundaryRibbon x d ((k,0),0))).mdifferentiableAt (by simp))
    ((sphereBoundaryRibbon_smoothAt x d k).mdifferentiableAt (by simp))] at hai
  have hi : Injective (mfderiv SphereBoundaryRibbonModel (𝓡 3) (sphereBoundaryRibbon x d) ((k,0),0)) :=
    Injective.of_comp hai
  have hd : Module.finrank ℝ (TangentSpace SphereBoundaryRibbonModel ((k,(0:ℝ)),(0:ℝ)))=
      Module.finrank ℝ (TangentSpace (𝓡 3) (sphereBoundaryRibbon x d ((k,0),0))) := by
    rw [(tangentSpaceCastModel SphereBoundaryRibbonModel ((k,(0:ℝ)),(0:ℝ))).toLinearEquiv.finrank_eq,
      (tangentSpaceCastModel (𝓡 3) (sphereBoundaryRibbon x d ((k,0),0))).toLinearEquiv.finrank_eq]
    simp [SphereBoundaryRibbonModel,SphereBoundaryTimeModel]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

#print axioms sphereBoundaryRibbon_smoothAt
#print axioms sphereBoundaryRibbon_time_zero
#print axioms sphereBoundaryRibbon_zero_derivative_bijective
end KnotHolonomy.ContractRevision20261109.SourceSphereBoundaryRibbon
