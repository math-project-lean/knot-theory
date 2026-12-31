import Pro002Resume.OriginalEndMapDerivative

noncomputable section
open Set Function Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndMapDerivative
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

namespace Pro002Resume.OriginalEndNativeTangentFields

variable {K : Representative} {disk : ImmersedDisk K}

/-- The pure-time tangent lift of a fixed boundary slice is a smooth native
tangent-bundle map, using only the zero section and a fixed time tangent. -/
theorem actual_fixed_time_vertical_lift_smooth
    (side : Bool) (t : ↥Completion.PositiveTime) :
    let B := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)
    ContMDiff (𝓡 3) Completion.ambientEndModel.tangent ∞
      (fun b : B => (⟨(b,t),(0,1)⟩ :
        TangentBundle Completion.ambientEndModel (B × ↥Completion.PositiveTime))) := by
  intro B
  have hz : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun b : B => (⟨b,0⟩ : TangentBundle (𝓡 3) B)) :=
    Bundle.contMDiff_zeroSection (𝕜 := ℝ) (IB := 𝓡 3) (F := Model 3)
      (E := TangentSpace (𝓡 3))
  have hp : ContMDiff (𝓡 3) ((𝓡 3).tangent.prod 𝓘(ℝ,ℝ).tangent) ∞
      (fun b : B => ((⟨b,0⟩ : TangentBundle (𝓡 3) B),
        (⟨t,(1 : ℝ)⟩ : TangentBundle 𝓘(ℝ,ℝ) ↥Completion.PositiveTime))) :=
    hz.prodMk contMDiff_const
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓡 3) (M := B)
    (I' := 𝓘(ℝ,ℝ)) (M' := ↥Completion.PositiveTime) (n := ∞)).comp hp

/-- The literal original temporal endVector is smooth along each original
boundary slice. No choice of endpoint equivalence or preferred frame occurs. -/
theorem actual_temporal_endVector_along_slice_is_smooth
    (G : Completion.Geometry disk) (side : Bool) (t : ↥Completion.PositiveTime) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let B := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)
    ContMDiff (𝓡 3) (𝓡 4).tangent ∞
      (fun b : B => (⟨actualEndSlice G side t b,
        ASDGeometry.endVector G side (b.val,t)
          (actual_boundary_cylinder_is_off_surface G side (b,t)) (0,1)⟩ :
        TangentBundle (𝓡 4) (ASDGeometry.Complement G))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro B
  have hTM := (actualEndMap_smooth G side).contMDiff_tangentMap (m := ∞) (by simp)
  apply (hTM.comp (actual_fixed_time_vertical_lift_smooth (K := K) side t)).congr
  intro b
  change (⟨actualEndSlice G side t b,
      ASDGeometry.endVector G side (b.val,t)
        (actual_boundary_cylinder_is_off_surface G side (b,t)) (0,1)⟩ :
      TangentBundle (𝓡 4) (ASDGeometry.Complement G)) =
    ⟨actualEndMap G side (b,t),
      mfderiv Completion.ambientEndModel (𝓡 4) (actualEndMap G side) (b,t) (0,1)⟩
  rw [actualEndMap_derivative_is_original_endVector]
  rfl

/-- The whole actual spatial tangent read, varying over the boundary tangent
bundle, is smooth and still uses the original endVector in every slot. -/
theorem actual_spatial_endVector_on_boundary_tangent_bundle_is_smooth
    (G : Completion.Geometry disk) (side : Bool) (t : ↥Completion.PositiveTime) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let B := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)
    ContMDiff (𝓡 3).tangent (𝓡 4).tangent ∞
      (fun u : TangentBundle (𝓡 3) B =>
        (⟨actualEndSlice G side t u.proj,
          ASDGeometry.endVector G side (u.proj.val,t)
            (actual_boundary_cylinder_is_off_surface G side (u.proj,t)) (u.2,0)⟩ :
          TangentBundle (𝓡 4) (ASDGeometry.Complement G))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro B
  apply (actualEndSlice_tangentMap_smooth G side t).congr
  intro u
  change (⟨actualEndSlice G side t u.proj,
      ASDGeometry.endVector G side (u.proj.val,t)
        (actual_boundary_cylinder_is_off_surface G side (u.proj,t)) (u.2,0)⟩ :
      TangentBundle (𝓡 4) (ASDGeometry.Complement G)) =
    ⟨actualEndSlice G side t u.proj,
      mfderiv (𝓡 3) (𝓡 4) (actualEndSlice G side t) u.proj u.2⟩
  rw [actualEndSlice_derivative_is_original_endVector]

end Pro002Resume.OriginalEndNativeTangentFields
