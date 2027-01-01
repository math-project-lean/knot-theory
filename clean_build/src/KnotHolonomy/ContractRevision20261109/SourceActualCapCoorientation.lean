import KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryTube

/-!
The actual raw coorientation transported to the same SOURCE cap.
The whole native Seifert carrier and the chosen ambient isotopy are retained.
The two proposed normal quotient directions are the sphere radius and the
transport of the original positive raw normal. No boundary framing is extended
by assumption, and no cyclic covering or operator transport is asserted here.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapCoorientation
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open DoubleTwistSeifertPositiveBandSurface
open SurfaceLocalGeometry SurfaceBoundaryDefiningFunction
open SourceEndpointContracts SourceRawComplementGeometry SourceActualSeifertCap
open SourceActualCapNormalCharts

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

private theorem source_positive (x : TargetSpectralPoint) : 0 < x.m :=
  lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) x.hm

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

/-- The actual whole raw-space embedding underlying the chosen SOURCE surface. -/
def capRawSphereEmbedding : TauCeti.SmoothEmbedding 𝓘(ℝ,Space) (𝓡 3) ∞ Space S3 :=
  (OrientedSphereChart.embedding.transDiffeomorph
    (originalSphereMotion x.m (source_positive x)).final.symm).transDiffeomorph
      (actualSourceAmbient x d)

def capRawAmbient (z : Space) : E4 := capRawSphereEmbedding x d z

def capRawInclusion (p : CapSurface x) : Space :=
  (show PositiveCarrier x.m (source_positive x) from p).val

def capRawNormal (p : CapSurface x) : Space :=
  positiveUnitNormal x.m (source_positive x) p

theorem capRawInclusion_smooth :
    ContMDiff boundaryModel 𝓘(ℝ,Space) ∞ (capRawInclusion x) :=
  positiveInclusion_contMDiff x.m (source_positive x)

theorem capRawNormal_smooth :
    ContMDiff boundaryModel 𝓘(ℝ,Space) ∞ (capRawNormal x) :=
  positiveUnitNormal_contMDiff x.m (source_positive x)

theorem capRawNormal_unit (p : CapSurface x) :
    dotProduct (capRawNormal x p) (capRawNormal x p)=1 :=
  positiveUnitNormal_dotProduct_unit x.m (source_positive x) p

theorem capRawNormal_orthogonal (p : CapSurface x) (v : TangentSpace boundaryModel p) :
    dotProduct (capRawNormal x p) (mvfderiv boundaryModel (capRawInclusion x) p v)=0 :=
  positiveUnitNormal_native_dotProduct_orthogonal x.m (source_positive x) p v

theorem capRawAmbient_smooth : ContDiff ℝ ∞ (capRawAmbient x d) :=
  (contMDiff_coe_sphere.comp (capRawSphereEmbedding x d).contMDiff).contDiff

theorem capRawAmbient_derivative_injective (z : Space) :
    Injective (fderiv ℝ (capRawAmbient x d) z) := by
  have hi : Injective (mvfderiv 𝓘(ℝ,Space) (capRawAmbient x d) z) := by
    change Injective (mvfderiv 𝓘(ℝ,Space)
      ((Subtype.val : S3 → E4) ∘ capRawSphereEmbedding x d) z)
    rw [mvfderiv_comp z
      ((contMDiff_coe_sphere (m := ∞) (capRawSphereEmbedding x d z)).mdifferentiableAt (by simp))
      ((capRawSphereEmbedding x d).contMDiff.mdifferentiableAt (by simp))]
    exact (injective_mvfderiv_subtypeVal_sphere (capRawSphereEmbedding x d z)).comp
      ((capRawSphereEmbedding x d).isImmersion.mfderiv_injective (by simp) z)
  intro v w h
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.injective
  apply hi
  simpa only [mvfderiv_eq_fderiv,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply] using h

theorem capRawAmbient_surface_value (p : CapSurface x) :
    capRawAmbient x d (capRawInclusion x p)=
      SeifertRadialPushIn.ambient (sourceCapSphereEmbedding x d) p := by
  change (actualSourceAmbient x d
    ((originalSphereMotion x.m (source_positive x)).final.symm
      (OrientedSphereChart.embedding (capRawInclusion x p))) : E4)=
    (actualSourceAmbient x d
      (DoubleTwistSeifertSphereBridge.originalEmbedding x.m (source_positive x) p) : E4)
  rw [DoubleTwistSeifertSphereBridge.originalEmbedding_same_pullback]
  rfl

theorem capRawAmbient_derivative_orthogonal (z v : Space) :
    ⟪capRawAmbient x d z,fderiv ℝ (capRawAmbient x d) z v⟫_ℝ=0 := by
  have hm : fderiv ℝ (capRawAmbient x d) z v∈
      (ℝ ∙ (capRawSphereEmbedding x d z : E4))ᗮ := by
    rw [←range_mvfderiv_subtypeVal (n := 3) (capRawSphereEmbedding x d z)]
    change ∃ w, mvfderiv (𝓡 3) (Subtype.val : S3 → E4) (capRawSphereEmbedding x d z) w=
      fderiv ℝ (capRawAmbient x d) z v
    refine ⟨mfderiv 𝓘(ℝ,Space) (𝓡 3) (capRawSphereEmbedding x d) z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v),?_⟩
    have hc := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v))
      (mvfderiv_comp z
        ((contMDiff_coe_sphere (m := ∞) (capRawSphereEmbedding x d z)).mdifferentiableAt (by simp))
        ((capRawSphereEmbedding x d).contMDiff.mdifferentiableAt (by simp)))
    change _=fderiv ℝ ((Subtype.val : S3 → E4) ∘ capRawSphereEmbedding x d) z v
    simpa only [mvfderiv_eq_fderiv,ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply] using hc.symm
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hm

theorem capRawAmbient_surface_derivative (p : CapSurface x)
    (v : TangentSpace boundaryModel p) :
    fderiv ℝ (capRawAmbient x d) (capRawInclusion x p)
      (mvfderiv boundaryModel (capRawInclusion x) p v)=
        mvfderiv boundaryModel (SeifertRadialPushIn.ambient (sourceCapSphereEmbedding x d)) p v := by
  have he : (capRawAmbient x d ∘ capRawInclusion x)=
      SeifertRadialPushIn.ambient (sourceCapSphereEmbedding x d) :=
    funext (capRawAmbient_surface_value x d)
  rw [←he,mvfderiv_comp_apply p
    ((capRawAmbient_smooth x d).contMDiff.mdifferentiableAt (by simp))
    ((capRawInclusion_smooth x).mdifferentiableAt (by simp)),mvfderiv_eq_fderiv]
  rfl

include d in
theorem capRawInclusion_derivative_injective (p : CapSurface x) :
    Injective (mvfderiv boundaryModel (capRawInclusion x) p) := by
  intro v w h
  apply SeifertRadialPushIn.ambient_mvfderiv_injective (sourceCapSphereEmbedding x d) p
  rw [←capRawAmbient_surface_derivative x d,←capRawAmbient_surface_derivative x d,h]

/-- A genuine globally smooth transverse field along the same original surface. -/
def capTransverse (p : CapSurface x) : E4 :=
  fderiv ℝ (capRawAmbient x d) (capRawInclusion x p) (capRawNormal x p)

theorem capTransverse_smooth : ContMDiff boundaryModel 𝓘(ℝ,E4) ∞ (capTransverse x d) := by
  exact (((capRawAmbient_smooth x d).fderiv_right (m := ∞) (by simp)).contMDiff.comp
    (capRawInclusion_smooth x)).clm_apply (capRawNormal_smooth x)

theorem capTransverse_radial_orthogonal (p : CapSurface x) :
    ⟪SeifertRadialPushIn.ambient (sourceCapSphereEmbedding x d) p,capTransverse x d p⟫_ℝ=0 := by
  rw [←capRawAmbient_surface_value x d p]
  exact capRawAmbient_derivative_orthogonal x d _ _

/-- The transported coorientation is transverse to the whole native sphere-surface tangent. -/
theorem capTransverse_sphere_independent (p : CapSurface x)
    (v : TangentSpace boundaryModel p) (b : ℝ)
    (h : mvfderiv boundaryModel (SeifertRadialPushIn.ambient (sourceCapSphereEmbedding x d)) p v+
      b•capTransverse x d p=0) : v=0 ∧ b=0 := by
  have hh : fderiv ℝ (capRawAmbient x d) (capRawInclusion x p)
      (mvfderiv boundaryModel (capRawInclusion x) p v+b•capRawNormal x p)=
        fderiv ℝ (capRawAmbient x d) (capRawInclusion x p) 0 := by
    simpa only [map_add,map_smul,map_zero,capRawAmbient_surface_derivative,capTransverse] using h
  have he := capRawAmbient_derivative_injective x d _ hh
  have hb : b=0 := by
    have hd := congrArg (dotProduct (capRawNormal x p)) he
    simpa only [dotProduct_add,dotProduct_smul,capRawNormal_orthogonal,
      capRawNormal_unit,smul_eq_mul,mul_one,zero_add,dotProduct_zero] using hd
  refine ⟨?_,hb⟩
  apply capRawInclusion_derivative_injective x d p
  simpa only [hb,zero_smul,add_zero,map_zero] using he

#print axioms capRawNormal_smooth
#print axioms capRawAmbient_derivative_injective
#print axioms capTransverse_smooth
end KnotHolonomy.ContractRevision20261109.SourceActualCapCoorientation
