import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualNormalIsometry
import KnotHolonomy.ContractRevision20261125.P003.BoundaryNormalOrthogonalManifold
import KnotHolonomy.ContractRevision20261125.P003.BoundarySignedNormalLift

/-! The actual normal form with its own smooth orthogonal coefficient field.
All geometry in the existence theorem is derived from the original metric data.
The total extension of the coefficient field is used only on the specified open
neighbourhood, where it is literally the actual normal derivative. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Bundle Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryActualOrthogonalForm
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open BoundaryNativeEndChart BoundaryNativeEndFullChart BoundaryNativeEndMetricPullback
open BoundaryNativeNormalForm BoundaryActualNormalIsometry
open BoundaryConeRadialNeighborhood BoundaryNormalOrthogonalFamily BoundarySignedNormalLift

variable {K : Representative} {d : ImmersedDisk K}

def normalIsometryExtended (G : Completion.Geometry d) (C : ASDGeometry.AdaptedNormalChart G)
    (side : Bool) (W : Set fullEndSource) (hW : IsOpen W)
    (hlocal : ∀ p ∈ W, ‖normalLinearField G C side (p.1.1,p.2) p.1.2‖ = ‖p.1.2‖)
    (b : normalBase) : E2 ≃ₗᵢ[ℝ] E2 := by
  classical
  exact if hb : axisBasePoint b ∈ W then normalIsometryOn G C side W hW hlocal ⟨b,hb⟩
    else LinearIsometryEquiv.refl ℝ E2

theorem normalIsometryExtended_linearField (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) (W : Set fullEndSource)
    (hW : IsOpen W)
    (hlocal : ∀ p ∈ W, ‖normalLinearField G C side (p.1.1,p.2) p.1.2‖ = ‖p.1.2‖)
    {b : normalBase} (hb : axisBasePoint b ∈ W) :
    linearField (normalIsometryExtended G C side W hW hlocal) b =
      normalLinearField G C side b := by
  simp only [linearField, normalIsometryExtended, dite_eq_left hb,
    normalIsometryOn_linearField]

theorem normalIsometryExtended_apply (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) (W : Set fullEndSource)
    (hW : IsOpen W)
    (hlocal : ∀ p ∈ W, ‖normalLinearField G C side (p.1.1,p.2) p.1.2‖ = ‖p.1.2‖)
    {b : normalBase} (hb : axisBasePoint b ∈ W) (z : E2) :
    normalIsometryExtended G C side W hW hlocal b z =
      normalLinearField G C side b z := by
  simp only [normalIsometryExtended, dite_eq_left hb, normalIsometryOn_apply]

theorem normalIsometryExtended_smoothAt (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) (W : Set fullEndSource)
    (hW : IsOpen W)
    (hlocal : ∀ p ∈ W, ‖normalLinearField G C side (p.1.1,p.2) p.1.2‖ = ‖p.1.2‖)
    (hsource : W ⊆ (fullEndChartDiffeomorph G C side).source)
    {b : normalBase} (hb : axisBasePoint b ∈ W) :
    ContMDiffAt normalBaseModel 𝓘(ℝ,E2 →L[ℝ] E2) ∞
      (linearField (normalIsometryExtended G C side W hW hlocal)) b := by
  apply (normalLinearField_smoothAt G C side b (hsource hb)).congr_of_eventuallyEq
  filter_upwards [(hW.preimage axisBasePoint_smooth.continuous).mem_nhds hb] with q hq
  exact normalIsometryExtended_linearField G C side W hW hlocal hq

theorem eq_assemble_of_projections (x b : Model 4) (z : E2)
    (hb : ASDGeometry.baseCoordinates x = ASDGeometry.baseCoordinates b)
    (hz : ASDGeometry.normalProjection x = z) : x = assemble b z := by
  have h0 := congrArg (fun q : Model 2 => q 0) hb
  have h1 := congrArg (fun q : Model 2 => q 1) hb
  have h2 := congrArg (fun q : E2 => q 0) hz
  have h3 := congrArg (fun q : E2 => q 1) hz
  simp [ASDGeometry.baseCoordinates, ASDGeometry.normalProjection, innerSL_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3
  ext i
  fin_cases i <;>
    simp [assemble, ASDGeometry.tangentialProjection,
      ASDGeometry.normalInclusion, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ] <;> assumption

/-- The O(2) coefficient is proved from this same original input and its exact
normal derivative. It is not an added geometric hypothesis. -/
theorem actual_orthogonal_form_near_axis (G : Completion.Geometry d)
    (D : ASDGeometry.MetricData G) {n : ℕ} (hD : ASDGeometry.MetricConditions G n D)
    (a : Completion.Surface d) (side : Bool) (c : Circle) (t : Completion.PositiveTime)
    (ht : 1 < t.val)
    (hsource : ((c,(0 : E2)),t) ∈
      (fullEndChartDiffeomorph G (D.normalCharts a) side).source) :
    ∃ (W : Set fullEndSource) (O : normalBase → E2 ≃ₗᵢ[ℝ] E2),
      IsOpen W ∧ ((c,(0 : E2)),t) ∈ W ∧
      (∀ p ∈ W, ∀ r ∈ Icc (0 : ℝ) 1, nativeRadialSegment p r ∈ W) ∧
      (∀ b, axisBasePoint b ∈ W →
        ContMDiffAt normalBaseModel 𝓘(ℝ,E2 →L[ℝ] E2) ∞ (linearField O) b ∧
        linearField O b = normalLinearField G (D.normalCharts a) side b) ∧
      ∀ p ∈ W,
        p ∈ (fullEndChartDiffeomorph G (D.normalCharts a) side).source ∧
        1 < p.2.val ∧
        ‖p.1.2‖ < innerRadius (ASDGeometry.endKnot (K := K) side) ∧
        fullEndChartDiffeomorph G (D.normalCharts a) side p =
          assemble (fullEndChartDiffeomorph G (D.normalCharts a) side
            (axisBasePoint (p.1.1,p.2))) (O (p.1.1,p.2) p.1.2) := by
  obtain ⟨W,hW,hW0,hstar,hform⟩ :=
    actual_normal_form_near_axis G D hD a side c t ht hsource
  let hlocal : ∀ p ∈ W,
      ‖normalLinearField G (D.normalCharts a) side (p.1.1,p.2) p.1.2‖ = ‖p.1.2‖ :=
    fun p hp => (hform p hp).2.2.2.2.2
  let O := normalIsometryExtended G (D.normalCharts a) side W hW hlocal
  refine ⟨W,O,hW,hW0,hstar,?_,?_⟩
  · intro b hb
    exact ⟨normalIsometryExtended_smoothAt G (D.normalCharts a) side W hW hlocal
      (fun p hp => (hform p hp).1) hb,
      normalIsometryExtended_linearField G (D.normalCharts a) side W hW hlocal hb⟩
  · intro p hp
    have hf := hform p hp
    have hb : axisBasePoint (p.1.1,p.2) ∈ W := by
      simpa only [nativeRadialSegment, zero_smul, axisBasePoint] using
        hstar p hp 0 ⟨le_rfl,zero_le_one⟩
    refine ⟨hf.1,hf.2.1,hf.2.2.1,eq_assemble_of_projections _ _ _ hf.2.2.2.1 ?_⟩
    exact hf.2.2.2.2.1.trans
      (normalIsometryExtended_apply G (D.normalCharts a) side W hW hlocal hb p.1.2).symm

#print axioms normalIsometryExtended_smoothAt
#print axioms actual_orthogonal_form_near_axis

end KnotHolonomy.ContractRevision20261125.P003.BoundaryActualOrthogonalForm
