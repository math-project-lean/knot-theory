import KnotHolonomy.ContractRevision20261109.SourceActualSphereBoundaryExtension
import KnotHolonomy.ContractRevision20261109.SourceActualCurtainNormalRibbon

/-!
The generated two-sided sphere extension has the original surface tangent
at time zero. Its original transverse direction remains independent. The
half-collar derivative is not silently replaced by a two-sided derivative:
the actual smooth inclusion and the proved intrinsic partial diffeomorphism
supply the two derivative isomorphisms internally.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceSphereBoundaryDifferential
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryParameter SourceActualCapIntrinsicCollar
open SourceActualSphereBoundaryExtension SourceActualCurtainNormalRibbon

local instance : Fact (Module.finrank ℝ E4 = 3+1) := ⟨finrank_euclideanSpace_fin⟩

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def collarTimeInclusion (q : CapCollarSource x d) : Circle × ℝ := (q.1,q.2.val)

theorem collarTimeInclusion_smooth :
    ContMDiff CapCollarModel SphereBoundaryTimeModel ∞ (collarTimeInclusion x d) :=
  contMDiff_fst.prodMk (contMDiff_subtypeVal_Icc.comp contMDiff_snd)

def collarZero (k : Circle) : CapCollarSource x d :=
  (k,⟨0,le_rfl,(capCollarWidth_pos x d).le⟩)

@[simp] theorem collarTimeInclusion_zero (k : Circle) :
    collarTimeInclusion x d (collarZero x d k)=(k,0) := rfl

theorem capCollarParameter_zero_derivative_bijective (k : Circle) :
    Bijective (mfderiv CapCollarModel boundaryModel (capCollarParameter x d) (collarZero x d k)) := by
  let e := (capIntrinsicCollar x d).toOpenPartialHomeomorph
  have he : e.MDifferentiable CapCollarModel boundaryModel :=
    ⟨(capIntrinsicCollar x d).contMDiffOn_toFun.mdifferentiableOn (by simp),
      (capIntrinsicCollar x d).contMDiffOn_invFun.mdifferentiableOn (by simp)⟩
  exact he.mfderiv_bijective (capCollarWidth_pos x d)

theorem collarTimeInclusion_zero_derivative_bijective (k : Circle) :
    Bijective (mfderiv CapCollarModel SphereBoundaryTimeModel
      (collarTimeInclusion x d) (collarZero x d k)) := by
  let q := collarZero x d k
  have he : sphereBoundaryExtension x d ∘ collarTimeInclusion x d=
      sourceCapSphereEmbedding x d ∘ capCollarParameter x d :=
    funext (sphereBoundaryExtension_positive x d)
  have hh : Bijective (mfderiv CapCollarModel boundaryModel (capCollarParameter x d) q) :=
    capCollarParameter_zero_derivative_bijective x d k
  have hj := (collarTimeInclusion_smooth x d).mdifferentiableAt (by simp) (x:=q)
  have hf := (sphereBoundaryExtension_smoothAt x d k).mdifferentiableAt (by simp)
  have hp := (capCollarParameter_smooth x d).mdifferentiableAt (by simp) (x:=q)
  have hF := (sourceCapSphereEmbedding x d).contMDiff.mdifferentiableAt (by simp)
    (x:=capCollarParameter x d q)
  have hcomp : Injective (mfderiv CapCollarModel (𝓡 3)
      (sphereBoundaryExtension x d ∘ collarTimeInclusion x d) q) := by
    rw [he,mfderiv_comp q hF hp]
    exact ((sourceCapSphereEmbedding x d).isImmersion.mfderiv_injective (by simp) _).comp hh.1
  rw [mfderiv_comp q hf hj] at hcomp
  have hi : Injective (mfderiv CapCollarModel SphereBoundaryTimeModel
      (collarTimeInclusion x d) q) := Injective.of_comp hcomp
  have hd : Module.finrank ℝ (TangentSpace CapCollarModel q)=
      Module.finrank ℝ (TangentSpace SphereBoundaryTimeModel (collarTimeInclusion x d q)) := by
    rw [(tangentSpaceCastModel CapCollarModel q).toLinearEquiv.finrank_eq,
      (tangentSpaceCastModel SphereBoundaryTimeModel (collarTimeInclusion x d q)).toLinearEquiv.finrank_eq]
    simp [CapCollarModel,SphereBoundaryTimeModel]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

def sphereBoundaryExtensionAmbient (q : Circle × ℝ) : E4 :=
  sphereBoundaryExtension x d q

theorem sphereBoundaryExtensionAmbient_smoothAt (k : Circle) :
    ContMDiffAt SphereBoundaryTimeModel 𝓘(ℝ,E4) ∞
      (sphereBoundaryExtensionAmbient x d) (k,0) :=
  (contMDiff_coe_sphere (sphereBoundaryExtension x d (k,0))).comp (k,0)
    (sphereBoundaryExtension_smoothAt x d k)

theorem sphereBoundaryExtensionAmbient_tangent_readback (k : Circle)
    (v : TangentSpace CapCollarModel (collarZero x d k)) :
    mvfderiv SphereBoundaryTimeModel (sphereBoundaryExtensionAmbient x d) (k,0)
      (mfderiv CapCollarModel SphereBoundaryTimeModel (collarTimeInclusion x d)
        (collarZero x d k) v)=
      mvfderiv boundaryModel (SeifertRadialPushIn.ambient (sourceCapSphereEmbedding x d))
        (sourceCapBoundaryMap x d k)
        (mfderiv CapCollarModel boundaryModel (capCollarParameter x d) (collarZero x d k) v) := by
  have he : sphereBoundaryExtensionAmbient x d ∘ collarTimeInclusion x d=
      SeifertRadialPushIn.ambient (sourceCapSphereEmbedding x d) ∘ capCollarParameter x d := by
    funext q
    exact congrArg Subtype.val (sphereBoundaryExtension_positive x d q)
  have hj := (collarTimeInclusion_smooth x d).mdifferentiableAt (by simp) (x:=collarZero x d k)
  have hf := (sphereBoundaryExtensionAmbient_smoothAt x d k).mdifferentiableAt (by simp)
  have hp := (capCollarParameter_smooth x d).mdifferentiableAt (by simp) (x:=collarZero x d k)
  have hF := (SeifertRadialPushIn.ambient_contMDiff (sourceCapSphereEmbedding x d)).mdifferentiableAt (by simp)
    (x:=capCollarParameter x d (collarZero x d k))
  have hh := congrArg (fun L=>L v) (congrArg
    (fun f=>mvfderiv CapCollarModel f (collarZero x d k)) he)
  rw [mvfderiv_comp_apply (f:=collarTimeInclusion x d) (g:=sphereBoundaryExtensionAmbient x d)
      (collarZero x d k) hf hj,
    mvfderiv_comp_apply (f:=capCollarParameter x d)
      (g:=SeifertRadialPushIn.ambient (sourceCapSphereEmbedding x d)) (collarZero x d k) hF hp] at hh
  have hp0 : capCollarParameter x d (collarZero x d k)=sourceCapBoundaryMap x d k :=
    capCollarParameter_zero x d k
  rw [collarTimeInclusion_zero,hp0] at hh
  exact hh

/-- The SAME original coorientation is complementary to the full two-sided tangent. -/
theorem sphereBoundaryExtension_tangent_independent (k : Circle)
    (w : TangentSpace SphereBoundaryTimeModel (k,(0:ℝ))) (b : ℝ)
    (h : mvfderiv SphereBoundaryTimeModel (sphereBoundaryExtensionAmbient x d) (k,0) w+
      b•capUnitTransverse x d (sourceCapBoundaryMap x d k)=0) : w=0 ∧ b=0 := by
  obtain ⟨v,hv⟩ := (collarTimeInclusion_zero_derivative_bijective x d k).2 w
  have ht := sphereBoundaryExtensionAmbient_tangent_readback x d k v
  rw [hv] at ht
  rw [ht] at h
  have hi := capUnitTransverse_independent x d (sourceCapBoundaryMap x d k)
    (mfderiv CapCollarModel boundaryModel (capCollarParameter x d) (collarZero x d k) v) b h
  have hv0 : v=0 := (capCollarParameter_zero_derivative_bijective x d k).1 (hi.1.trans (map_zero _).symm)
  refine ⟨?_,hi.2⟩
  rw [←hv,hv0,map_zero]

#print axioms collarTimeInclusion_zero_derivative_bijective
#print axioms sphereBoundaryExtension_tangent_independent
end KnotHolonomy.ContractRevision20261109.SourceSphereBoundaryDifferential
