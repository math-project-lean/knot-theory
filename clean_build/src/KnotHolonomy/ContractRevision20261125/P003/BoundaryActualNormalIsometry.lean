import KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeNormalForm
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
The actual axis derivative is a smooth family of orthogonal maps of the
original E2. Its isometry and inverse are derived from the original metric
normal form; no replacement normal plane or arbitrary O(2) family is used.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Bundle Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryActualNormalIsometry
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricCoordinates
open BoundaryNativeEndChart BoundaryNativeEndFullChart BoundaryNativeEndMetricPullback
open BoundaryNativeNormalSlice BoundaryNativeNormalForm BoundaryLocalLinearIsometry

variable {K : Representative} {d : ImmersedDisk K}

abbrev normalBase := Circle × Completion.PositiveTime
abbrev normalBaseModel := (𝓡 1).prod 𝓘(ℝ, ℝ)

def axisBasePoint (b : normalBase) : fullEndSource := ((b.1, 0), b.2)

theorem axisBasePoint_smooth : ContMDiff normalBaseModel fullEndModel ∞ axisBasePoint :=
  (contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd

def normalLinearField (G : Completion.Geometry d) (C : ASDGeometry.AdaptedNormalChart G)
    (side : Bool) (b : normalBase) : E2 →L[ℝ] E2 := normalLinearMap G C side b.1 b.2

theorem normalLinearField_smoothAt (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) (b : normalBase)
    (hb : axisBasePoint b ∈ (fullEndChartDiffeomorph G C side).source) :
    ContMDiffAt normalBaseModel 𝓘(ℝ, E2 →L[ℝ] E2) ∞ (normalLinearField G C side) b := by
  let f : normalBase → E2 → Model 4 := fun q => normalSlice G C side q.1 q.2
  let R : normalBase × E2 → fullEndSource := fun p => ((p.1.1, p.2), p.1.2)
  have hR : ContMDiff (normalBaseModel.prod 𝓘(ℝ, E2)) fullEndModel ∞ R :=
    ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd).prodMk
      (contMDiff_snd.comp contMDiff_fst)
  have hF := (fullEndChartDiffeomorph G C side).contMDiffOn.contMDiffAt
    ((fullEndChartDiffeomorph G C side).open_source.mem_nhds hb)
  have hc := hF.comp (f := R) (g := fun p => fullEndChartDiffeomorph G C side p)
    (b,0) hR.contMDiffAt
  have hj : ContMDiffAt (normalBaseModel.prod 𝓘(ℝ, E2)) 𝓘(ℝ, Model 4) ∞
      (Function.uncurry f) (b, 0) := by
    have he : (fullEndChartDiffeomorph G C side ∘ R) = Function.uncurry f := by
      funext q
      exact fullEndChartDiffeomorph_apply G C side _
    rw [he] at hc
    exact hc
  have hd := ContMDiffAt.mfderiv f (fun _ : normalBase => (0 : E2)) hj
    (show ContMDiffAt normalBaseModel 𝓘(ℝ, E2) ∞ (fun _ : normalBase => (0 : E2)) b from
      contMDiffAt_const) (by simp)
  rw [inTangentCoordinates_model_space] at hd
  have he : (fun q : normalBase => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, Model 4) (f q) 0) =
      (fun q : normalBase => fderiv ℝ (f q) 0) := by
    funext q
    rw [mfderiv_eq_fderiv]
    rfl
  rw [he] at hd
  have hP : ContMDiffAt normalBaseModel 𝓘(ℝ, Model 4 →L[ℝ] E2) ∞
      (fun _ : normalBase => ASDGeometry.normalProjection) b := contMDiffAt_const
  exact hP.clm_comp hd

def normalBaseCoordinates (G : Completion.Geometry d) (C : ASDGeometry.AdaptedNormalChart G)
    (side : Bool) (b : normalBase) : Model 2 :=
  ASDGeometry.baseCoordinates (fullEndChartDiffeomorph G C side (axisBasePoint b))

theorem normalBaseCoordinates_smoothAt (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) (b : normalBase)
    (hb : axisBasePoint b ∈ (fullEndChartDiffeomorph G C side).source) :
    ContMDiffAt normalBaseModel 𝓘(ℝ, Model 2) ∞ (normalBaseCoordinates G C side) b := by
  have hf := (fullEndChartDiffeomorph G C side).contMDiffOn.contMDiffAt
    ((fullEndChartDiffeomorph G C side).open_source.mem_nhds hb)
  have h := actualBaseProjection.contMDiff.contMDiffAt.comp b
    (hf.comp b axisBasePoint_smooth.contMDiffAt)
  have he : (actualBaseProjection ∘ fullEndChartDiffeomorph G C side ∘ axisBasePoint) =
      normalBaseCoordinates G C side := by
    funext q
    exact actualBaseProjection_apply _
  rw [he] at h
  exact h

def normalBaseOpen (W : Set fullEndSource) (hW : IsOpen W) :
    TopologicalSpace.Opens normalBase :=
  ⟨axisBasePoint ⁻¹' W, hW.preimage axisBasePoint_smooth.continuous⟩

/-- Promote the literal axis derivative, keeping its exact linear map. -/
def normalIsometryOn (G : Completion.Geometry d) (C : ASDGeometry.AdaptedNormalChart G)
    (side : Bool) (W : Set fullEndSource) (hW : IsOpen W)
    (hlocal : ∀ p ∈ W, ‖normalLinearField G C side (p.1.1,p.2) p.1.2‖ = ‖p.1.2‖)
    (b : normalBaseOpen W hW) : E2 ≃ₗᵢ[ℝ] E2 := by
  let U : Set E2 := {z | ((b.val.1,z),b.val.2) ∈ W}
  have hU : U ∈ 𝓝 (0 : E2) :=
    (normalSliceInput_smooth b.val.1 b.val.2).continuous.continuousAt.preimage_mem_nhds
      (hW.mem_nhds b.property)
  exact linearIsometryEquivOfLocal (normalLinearField G C side b.val) U hU
    (fun z hz => hlocal ((b.val.1,z),b.val.2) hz) rfl

@[simp] theorem normalIsometryOn_apply (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) (W : Set fullEndSource)
    (hW : IsOpen W)
    (hlocal : ∀ p ∈ W, ‖normalLinearField G C side (p.1.1,p.2) p.1.2‖ = ‖p.1.2‖)
    (b : normalBaseOpen W hW) (z : E2) :
    normalIsometryOn G C side W hW hlocal b z = normalLinearField G C side b.val z := rfl

theorem normalIsometryOn_linearField (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) (W : Set fullEndSource)
    (hW : IsOpen W)
    (hlocal : ∀ p ∈ W, ‖normalLinearField G C side (p.1.1,p.2) p.1.2‖ = ‖p.1.2‖)
    (b : normalBaseOpen W hW) :
    (normalIsometryOn G C side W hW hlocal b).toContinuousLinearEquiv.toContinuousLinearMap =
      normalLinearField G C side b.val := by
  ext z
  rfl

theorem normalIsometryOn_smooth (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) (W : Set fullEndSource)
    (hW : IsOpen W)
    (hlocal : ∀ p ∈ W, ‖normalLinearField G C side (p.1.1,p.2) p.1.2‖ = ‖p.1.2‖)
    (hsource : W ⊆ (fullEndChartDiffeomorph G C side).source) :
    ContMDiff normalBaseModel 𝓘(ℝ, E2 →L[ℝ] E2) ∞
      (fun b : normalBaseOpen W hW =>
        (normalIsometryOn G C side W hW hlocal b).toContinuousLinearEquiv.toContinuousLinearMap) := by
  intro b
  have h := (normalLinearField_smoothAt G C side b.val (hsource b.property)).comp b
    (show ContMDiffAt normalBaseModel normalBaseModel ∞
      (Subtype.val : normalBaseOpen W hW → normalBase) b from contMDiff_subtype_val.contMDiffAt)
  simpa only [normalIsometryOn_linearField, Function.comp_def] using h

#print axioms normalLinearField_smoothAt
#print axioms normalBaseCoordinates_smoothAt
#print axioms normalIsometryOn_smooth

end KnotHolonomy.ContractRevision20261125.P003.BoundaryActualNormalIsometry
