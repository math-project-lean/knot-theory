import Pro002Resume.OriginalEndJointNativeDirections
import KnotHolonomy.FullContracts20261013.Completion

noncomputable section
open Set Function Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open Pro002Resume.OriginalEndJointNativeDirections
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualSeamDirections

variable {K : Representative} {disk : ImmersedDisk K}

/-- The original time/cone directions on any actual open time interval. -/
def originalOpenTimeDirection (side : Bool) (nu : ℝ) (z₀ : Circle)
    (U : TopologicalSpace.Opens ℝ)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × U) :
    Fin 4 → TangentSpace Completion.ambientEndModel p :=
  Fin.cons (0,1) (fun i =>
    (SphereIntegration.patchedConeFrame (ASDGeometry.endKnot (K := K) side) nu z₀ p.1 i,0))

theorem same_original_open_time_directions_are_native_smooth
    (side : Bool) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (U : TopologicalSpace.Opens ℝ) (i : Fin 4) :
    let B := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)
    ContMDiff Completion.ambientEndModel Completion.ambientEndModel.tangent ∞
      (fun p : B × U => (⟨p,originalOpenTimeDirection side nu z₀ U p i⟩ :
        TangentBundle Completion.ambientEndModel (B × U))) := by
  intro B
  have hprod := contMDiff_equivTangentBundleProd_symm (I := 𝓡 3) (M := B)
    (I' := 𝓘(ℝ,ℝ)) (M' := U) (n := ∞)
  refine Fin.cases ?_ (fun j => ?_) i
  · have hleft : ContMDiff Completion.ambientEndModel (𝓡 3).tangent ∞
        (fun p : B × U => (⟨p.1,0⟩ : TangentBundle (𝓡 3) B)) :=
      (Bundle.contMDiff_zeroSection (𝕜 := ℝ) (IB := 𝓡 3) (F := Model 3)
        (E := TangentSpace (𝓡 3))).comp contMDiff_fst
    have hright : ContMDiff Completion.ambientEndModel 𝓘(ℝ,ℝ).tangent ∞
        (fun p : B × U => (⟨p.2,(1 : ℝ)⟩ : TangentBundle 𝓘(ℝ,ℝ) U)) :=
      (constant_native_tangent_on_open_model_is_smooth U (1 : ℝ)).comp contMDiff_snd
    exact hprod.comp (hleft.prodMk hright)
  · have hleft : ContMDiff Completion.ambientEndModel (𝓡 3).tangent ∞
        (fun p : B × U =>
          (⟨p.1,SphereIntegration.patchedConeFrame
            (ASDGeometry.endKnot (K := K) side) nu z₀ p.1 j⟩ : TangentBundle (𝓡 3) B)) :=
      (SphereIntegration.patchedConeFrame_contMDiff
        (ASDGeometry.endKnot (K := K) side) hnu z₀ j).comp contMDiff_fst
    have hright : ContMDiff Completion.ambientEndModel 𝓘(ℝ,ℝ).tangent ∞
        (fun p : B × U => (⟨p.2,0⟩ : TangentBundle 𝓘(ℝ,ℝ) U)) :=
      (Bundle.contMDiff_zeroSection (𝕜 := ℝ) (IB := 𝓘(ℝ,ℝ)) (F := ℝ)
        (E := TangentSpace 𝓘(ℝ,ℝ))).comp contMDiff_snd
    exact hprod.comp (hleft.prodMk hright)

/-- The literal original seam, including its negative core part and every
positive end time, restricted only in the boundary variable off the knot. -/
def actualSeamMap (G : Completion.Geometry disk) (side : Bool)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × ↥(Completion.SeamTime disk)) :
    Completion.Ambient disk :=
  if side = true then Completion.outerSeam disk (p.1.val,p.2)
  else Completion.innerSeam disk (p.1.val,p.2)

theorem same_actual_seam_map_is_native_smooth
    (G : Completion.Geometry disk) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiff Completion.ambientEndModel (𝓡 4) ∞ (actualSeamMap G side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hSeam : ContMDiff Completion.ambientEndModel (𝓡 4) ∞
      (fun p : ImmersedCobordism.UnitS3 × ↥(Completion.SeamTime disk) =>
        if side = true then Completion.outerSeam disk p else Completion.innerSeam disk p) := by
    cases side with
    | false => simpa only [Bool.false_eq_true,if_false] using G.innerSeam_immersion.contMDiff
    | true => simpa only [if_true] using G.outerSeam_immersion.contMDiff
  have hParam : ContMDiff Completion.ambientEndModel Completion.ambientEndModel ∞
      (fun p : KnotHolonomy.Family.KnotComplement.Complement
        (ASDGeometry.endKnot (K := K) side) × ↥(Completion.SeamTime disk) => (p.1.val,p.2)) :=
    (contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd
  exact hSeam.comp hParam

/-- The actual four seam tangent vectors are obtained from its native
derivative, with the original time direction first and original cone frame. -/
def actualSeamDirection (G : Completion.Geometry disk) (side : Bool)
    (nu : ℝ) (z₀ : Circle) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × ↥(Completion.SeamTime disk),
      Fin 4 → TangentSpace (𝓡 4) (actualSeamMap G side p) :=
  letI := G.ambientCharts
  letI := G.ambientManifold
  fun p i => mfderiv Completion.ambientEndModel (𝓡 4) (actualSeamMap G side) p
    (originalOpenTimeDirection side nu z₀ (Completion.seamTimeOpen disk) p i)

theorem same_actual_seam_directions_are_native_smooth
    (G : Completion.Geometry disk) (side : Bool) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (i : Fin 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let B := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side)
    ContMDiff Completion.ambientEndModel (𝓡 4).tangent ∞
      (fun p : B × ↥(Completion.SeamTime disk) =>
        (⟨actualSeamMap G side p,actualSeamDirection G side nu z₀ p i⟩ :
          TangentBundle (𝓡 4) (Completion.Ambient disk))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro B
  have hTM := (same_actual_seam_map_is_native_smooth G side).contMDiff_tangentMap
    (m := ∞) (by simp)
  exact hTM.comp (same_original_open_time_directions_are_native_smooth
    (K := K) side hnu z₀ (Completion.seamTimeOpen disk) i)

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualSeamDirections
