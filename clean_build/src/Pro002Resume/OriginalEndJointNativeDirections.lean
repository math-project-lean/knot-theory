import Pro002Resume.OriginalEndMapDerivative
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndBoundaryRankOneRead

noncomputable section
open Set Function Bundle Manifold Filter
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
open Pro002Resume.OriginalEndSmoothMap Pro002Resume.OriginalEndMapDerivative
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace Pro002Resume.OriginalEndJointNativeDirections

/-- Constant numerical tangent vectors give smooth native vector fields on
an actual open subset of a model space. This uses its inherited charts. -/
theorem constant_native_tangent_on_open_model_is_smooth
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : TopologicalSpace.Opens F) (v : F) :
    ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,F).tangent ∞
      (fun x : U => (⟨x,v⟩ : TangentBundle 𝓘(ℝ,F) U)) := by
  intro a
  apply (Bundle.contMDiffAt_section (IB := 𝓘(ℝ,F)) (F := F)
    (E := TangentSpace 𝓘(ℝ,F)) (n := ∞) (s := fun _ => v) a).mpr
  let tr := trivializationAt F (TangentSpace 𝓘(ℝ,F)) a
  have heq : (fun x : U => (tr (⟨x,v⟩ : TangentBundle 𝓘(ℝ,F) U)).2)
      =ᶠ[𝓝 a] (fun _ : U => v) := by
    filter_upwards [tr.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ a)] with x hx
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem
      (F := F) (E := TangentSpace 𝓘(ℝ,F)) ℝ tr hx v]
    change x ∈ (chartAt F a).source at hx
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hx]
    change mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) (Subtype.val : U → F) x v = v
    rw [actual_open_subtype_inclusion_derivative U x]
    rfl
  exact contMDiffAt_const.congr_of_eventuallyEq heq

variable {K : Representative} {disk : ImmersedDisk K}

/-- The concrete temporal and three original patched-cone spatial
directions on the full positive boundary cylinder. -/
def actualBoundaryCylinderDirection (side : Bool) (nu : ℝ) (z₀ : Circle)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × ↥Completion.PositiveTime) :
    Fin 4 → TangentSpace Completion.ambientEndModel p :=
  Fin.cons (0,1) (fun i =>
    (SphereIntegration.patchedConeFrame (ASDGeometry.endKnot (K := K) side) nu z₀ p.1 i,0))

/-- These concrete directions are jointly smooth in boundary and time,
using the already proved original cone-frame smoothness. -/
theorem actual_boundary_cylinder_direction_is_jointly_native_smooth
    (side : Bool) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle) (i : Fin 4) :
    let B := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)
    ContMDiff Completion.ambientEndModel Completion.ambientEndModel.tangent ∞
      (fun p : B × ↥Completion.PositiveTime =>
        (⟨p,actualBoundaryCylinderDirection side nu z₀ p i⟩ :
          TangentBundle Completion.ambientEndModel (B × ↥Completion.PositiveTime))) := by
  intro B
  have hprod := contMDiff_equivTangentBundleProd_symm (I := 𝓡 3) (M := B)
    (I' := 𝓘(ℝ,ℝ)) (M' := ↥Completion.PositiveTime) (n := ∞)
  refine Fin.cases ?_ (fun j => ?_) i
  · have hleft : ContMDiff Completion.ambientEndModel (𝓡 3).tangent ∞
        (fun p : B × ↥Completion.PositiveTime => (⟨p.1,0⟩ : TangentBundle (𝓡 3) B)) :=
      (Bundle.contMDiff_zeroSection (𝕜 := ℝ) (IB := 𝓡 3) (F := Model 3)
        (E := TangentSpace (𝓡 3))).comp contMDiff_fst
    have hright : ContMDiff Completion.ambientEndModel 𝓘(ℝ,ℝ).tangent ∞
        (fun p : B × ↥Completion.PositiveTime =>
          (⟨p.2,(1 : ℝ)⟩ : TangentBundle 𝓘(ℝ,ℝ) ↥Completion.PositiveTime)) :=
      (constant_native_tangent_on_open_model_is_smooth Completion.PositiveTime (1 : ℝ)).comp
        contMDiff_snd
    exact hprod.comp (hleft.prodMk hright)
  · have hleft : ContMDiff Completion.ambientEndModel (𝓡 3).tangent ∞
        (fun p : B × ↥Completion.PositiveTime =>
          (⟨p.1,SphereIntegration.patchedConeFrame
            (ASDGeometry.endKnot (K := K) side) nu z₀ p.1 j⟩ : TangentBundle (𝓡 3) B)) :=
      (SphereIntegration.patchedConeFrame_contMDiff
        (ASDGeometry.endKnot (K := K) side) hnu z₀ j).comp contMDiff_fst
    have hright : ContMDiff Completion.ambientEndModel 𝓘(ℝ,ℝ).tangent ∞
        (fun p : B × ↥Completion.PositiveTime =>
          (⟨p.2,0⟩ : TangentBundle 𝓘(ℝ,ℝ) ↥Completion.PositiveTime)) :=
      (Bundle.contMDiff_zeroSection (𝕜 := ℝ) (IB := 𝓘(ℝ,ℝ)) (F := ℝ)
        (E := TangentSpace 𝓘(ℝ,ℝ))).comp contMDiff_snd
    exact hprod.comp (hleft.prodMk hright)

/-- Literal original endVector in each concrete time/cone direction is a
jointly smooth native tangent map along the same actual end inclusion. -/
theorem actual_end_directions_are_jointly_native_smooth
    (G : Completion.Geometry disk) (side : Bool) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (i : Fin 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let B := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)
    ContMDiff Completion.ambientEndModel (𝓡 4).tangent ∞
      (fun p : B × ↥Completion.PositiveTime =>
        (⟨actualEndMap G side p,
          ASDGeometry.endVector G side (p.1.val,p.2)
            (actual_boundary_cylinder_is_off_surface G side p)
            (actualBoundaryCylinderDirection side nu z₀ p i)⟩ :
          TangentBundle (𝓡 4) (ASDGeometry.Complement G))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro B
  have hTM := (actualEndMap_smooth G side).contMDiff_tangentMap (m := ∞) (by simp)
  apply (hTM.comp (actual_boundary_cylinder_direction_is_jointly_native_smooth
    (K := K) side hnu z₀ i)).congr
  intro p
  change (⟨actualEndMap G side p,
      ASDGeometry.endVector G side (p.1.val,p.2)
        (actual_boundary_cylinder_is_off_surface G side p)
        (actualBoundaryCylinderDirection side nu z₀ p i)⟩ :
      TangentBundle (𝓡 4) (ASDGeometry.Complement G)) =
    ⟨actualEndMap G side p,
      mfderiv Completion.ambientEndModel (𝓡 4) (actualEndMap G side) p
        (actualBoundaryCylinderDirection side nu z₀ p i)⟩
  rw [actualEndMap_derivative_is_original_endVector]

end Pro002Resume.OriginalEndJointNativeDirections
