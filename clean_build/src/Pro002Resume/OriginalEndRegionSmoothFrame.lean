import Pro002Resume.OriginalEndInverseSmoothness
import Pro002Resume.OriginalEndJointNativeDirections

noncomputable section
open Set Function Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndInverseSmoothness
open Pro002Resume.OriginalEndJointNativeDirections
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace Pro002Resume.OriginalEndRegionSmoothFrame

variable {K : Representative} {disk : ImmersedDisk K}

/-- Literal original time/cone directions, transported by an actual end
inverse on an open physical region. The extension outside that region is
zero; smoothness below is asserted only at points inside the region. -/
def actualEndRegionDirection (G : Completion.Geometry disk) (side : Bool)
    (nu : ℝ) (z₀ : Circle) (U : TopologicalSpace.Opens (ASDGeometry.Complement G))
    (r : U → KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × ↥Completion.PositiveTime)
    (i : Fin 4) (q : ASDGeometry.Complement G) : Model 4 := by
  classical
  exact if hq : q ∈ U then
    let p := r ⟨q,hq⟩
    ASDGeometry.endVector G side (p.1.val,p.2)
      (actual_boundary_cylinder_is_off_surface G side p)
      (actualBoundaryCylinderDirection side nu z₀ p i)
  else 0

theorem actualEndRegionDirection_value (G : Completion.Geometry disk) (side : Bool)
    (nu : ℝ) (z₀ : Circle) (U : TopologicalSpace.Opens (ASDGeometry.Complement G))
    (r : U → KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × ↥Completion.PositiveTime)
    (i : Fin 4) (q : U) :
    actualEndRegionDirection G side nu z₀ U r i q.val =
      ASDGeometry.endVector G side ((r q).1.val,(r q).2)
        (actual_boundary_cylinder_is_off_surface G side (r q))
        (actualBoundaryCylinderDirection side nu z₀ (r q) i) := by
  simp only [actualEndRegionDirection,dif_pos q.property]

/-- Each transported original end direction is a genuine native smooth
vector field near every point of the same open physical end region. The
original end immersion supplies smoothness of its continuous inverse. -/
theorem actual_end_region_directions_are_native_smooth_at_every_region_point
    (G : Completion.Geometry disk) (side : Bool) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let B := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)
    ∀ (U : TopologicalSpace.Opens (ASDGeometry.Complement G))
      (r : U → B × ↥Completion.PositiveTime),
      Continuous r →
      (∀ q, actualEndMap G side (r q) = q.val) →
      ∀ (i : Fin 4) (q : ASDGeometry.Complement G), q ∈ U →
        ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
          (fun x => (⟨x,actualEndRegionDirection G side nu z₀ U r i x⟩ :
            TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro B U r hr hInv i q hq
  have hrSmooth := same_continuous_actual_end_inverse_is_smooth G side U r hr hInv
  have hRead := (actual_end_directions_are_jointly_native_smooth G side hnu z₀ i).comp hrSmooth
  have hRestrict : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun x : U => (⟨x.val,actualEndRegionDirection G side nu z₀ U r i x.val⟩ :
        TangentBundle (𝓡 4) (ASDGeometry.Complement G))) := by
    apply hRead.congr
    intro x
    rw [actualEndRegionDirection_value]
    change (⟨x.val,
        ASDGeometry.endVector G side ((r x).1.val,(r x).2)
          (actual_boundary_cylinder_is_off_surface G side (r x))
          (actualBoundaryCylinderDirection side nu z₀ (r x) i)⟩ :
        TotalSpace (Model 4) (fun _ : ASDGeometry.Complement G => Model 4)) =
      ⟨actualEndMap G side (r x),
        ASDGeometry.endVector G side ((r x).1.val,(r x).2)
          (actual_boundary_cylinder_is_off_surface G side (r x))
          (actualBoundaryCylinderDirection side nu z₀ (r x) i)⟩
    rw [hInv x]
  exact (contMDiffAt_subtype_iff (U := U) (x := ⟨q,hq⟩)).mp (hRestrict ⟨q,hq⟩)

end Pro002Resume.OriginalEndRegionSmoothFrame
