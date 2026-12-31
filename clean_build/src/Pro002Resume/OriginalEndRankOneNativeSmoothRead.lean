import Pro002Resume.OriginalSmoothRankOneNativeHom
import Pro002Resume.OriginalEndNativeTangentFields
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndFiberRead

noncomputable section
open Set Function Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Pro002Resume.OriginalSmoothRankOneNativeHom
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndNativeTangentFields
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace Pro002Resume.OriginalEndRankOneNativeSmoothRead

variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}

/-- Actual original rank-one temporal evaluation is a smooth section along
the same original end slice, before any color-coordinate read. -/
theorem original_smooth_rank_one_temporal_end_evaluation_is_native_smooth
    (E : ASDSectors.FramedSU2Bundle disk G) (J : ASDAdjoint.Geometry E)
    (side : Bool) (t : ↥Completion.PositiveTime) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (T : ASDAdjoint.CovariantTensor E 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ContMDiff (𝓡 3) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
        (fun b : KnotHolonomy.Family.KnotComplement.Complement
          (ASDGeometry.endKnot (K := K) side) =>
            (⟨actualEndSlice G side t b,
              T (actualEndSlice G side t b) (fun _ =>
                ASDGeometry.endVector G side (b.val,t)
                  (actual_boundary_cylinder_is_off_surface G side (b,t)) (0,1))⟩ :
              TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro T hT
  exact original_smooth_rank_one_evaluated_on_a_smooth_tangent_along_map
    ASDAdjoint.AdjointModel (𝓡 3) T hT (actualEndSlice G side t)
    (actualEndSlice_smooth G side t)
    (fun b => ASDGeometry.endVector G side (b.val,t)
      (actual_boundary_cylinder_is_off_surface G side (b,t)) (0,1))
    (actual_temporal_endVector_along_slice_is_smooth G side t)

/-- The actual spatial evaluation of a smooth original rank-one tensor is
smooth on the full original boundary tangent bundle. Every vector slot is
the literal original endVector, not a selected pointwise equivalence. -/
theorem original_smooth_rank_one_spatial_end_evaluation_is_native_smooth
    (E : ASDSectors.FramedSU2Bundle disk G) (J : ASDAdjoint.Geometry E)
    (side : Bool) (t : ↥Completion.PositiveTime) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let B := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)
    ∀ (T : ASDAdjoint.CovariantTensor E 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ContMDiff (𝓡 3).tangent ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
        (fun u : TangentBundle (𝓡 3) B =>
          (⟨actualEndSlice G side t u.proj,
            T (actualEndSlice G side t u.proj) (fun _ =>
              ASDGeometry.endVector G side (u.proj.val,t)
                (actual_boundary_cylinder_is_off_surface G side (u.proj,t)) (u.2,0))⟩ :
            TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro B T hT
  have hv := actual_spatial_endVector_on_boundary_tangent_bundle_is_smooth G side t
  have hq : ContMDiff (𝓡 3).tangent (𝓡 4) ∞
      (fun u : TangentBundle (𝓡 3) B => actualEndSlice G side t u.proj) := by
    intro u
    exact (Bundle.contMDiffAt_totalSpace.mp (hv u)).1
  exact original_smooth_rank_one_evaluated_on_a_smooth_tangent_along_map
    ASDAdjoint.AdjointModel (𝓡 3).tangent T hT
    (fun u : TangentBundle (𝓡 3) B => actualEndSlice G side t u.proj) hq
    (fun u => ASDGeometry.endVector G side (u.proj.val,t)
      (actual_boundary_cylinder_is_off_surface G side (u.proj,t)) (u.2,0)) hv

end Pro002Resume.OriginalEndRankOneNativeSmoothRead
