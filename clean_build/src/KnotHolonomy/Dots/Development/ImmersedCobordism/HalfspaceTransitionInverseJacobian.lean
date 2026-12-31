import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalMixedOrientationCoordinates

/-! # Actual inverse Jacobian identity for smooth half-space coordinate transitions -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def halfspaceCoordinateMap (e : OpenPartialHomeomorph (EuclideanHalfSpace 4) (EuclideanHalfSpace 4)) (v : E4) : E4 :=
  (𝓡∂ 4) (e ((𝓡∂ 4).symm v))

theorem halfspaceCoordinateMap_at_model (e : OpenPartialHomeomorph (EuclideanHalfSpace 4) (EuclideanHalfSpace 4))
    (u : EuclideanHalfSpace 4) : halfspaceCoordinateMap e ((𝓡∂ 4) u) = (𝓡∂ 4) (e u) := by
  change (𝓡∂ 4) (e ((𝓡∂ 4).symm ((𝓡∂ 4) u))) = _
  rw [(𝓡∂ 4).left_inv]

theorem halfspaceCoordinateMap_differentiableWithinAt
    (e : OpenPartialHomeomorph (EuclideanHalfSpace 4) (EuclideanHalfSpace 4))
    (he : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ e e.source) (u : EuclideanHalfSpace 4) (hu : u ∈ e.source) :
    DifferentiableWithinAt ℝ (halfspaceCoordinateMap e) (range (𝓡∂ 4)) ((𝓡∂ 4) u) := by
  have hm := (he.contMDiffAt (e.open_source.mem_nhds hu)).mdifferentiableAt (by simp)
  exact hm.differentiableWithinAt_writtenInExtChartAt

/-- The inverse/forward coordinate derivative product is genuinely the identity, using the within-chain rule. -/
theorem halfspaceCoordinateMap_inverse_derivative
    (e : OpenPartialHomeomorph (EuclideanHalfSpace 4) (EuclideanHalfSpace 4))
    (he : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ e e.source)
    (hei : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ e.symm e.target)
    (u : EuclideanHalfSpace 4) (hu : u ∈ e.source) :
    (fderivWithin ℝ (halfspaceCoordinateMap e.symm) (range (𝓡∂ 4)) ((𝓡∂ 4) (e u))).comp
      (fderivWithin ℝ (halfspaceCoordinateMap e) (range (𝓡∂ 4)) ((𝓡∂ 4) u)) =
        ContinuousLinearMap.id ℝ E4 := by
  have hf := halfspaceCoordinateMap_differentiableWithinAt e he u hu
  have hg := halfspaceCoordinateMap_differentiableWithinAt e.symm hei (e u) (e.map_source hu)
  have hmaps : MapsTo (halfspaceCoordinateMap e) (range (𝓡∂ 4)) (range (𝓡∂ 4)) :=
    fun v _ => ⟨e ((𝓡∂ 4).symm v), rfl⟩
  have hn : (𝓡∂ 4).symm ⁻¹' e.source ∩ range (𝓡∂ 4) ∈ 𝓝[range (𝓡∂ 4)] ((𝓡∂ 4) u) := by
    apply inter_mem _ self_mem_nhdsWithin
    apply mem_nhdsWithin_of_mem_nhds
    apply (e.open_source.preimage (𝓡∂ 4).continuous_symm).mem_nhds
    change (𝓡∂ 4).symm ((𝓡∂ 4) u) ∈ e.source
    rwa [(𝓡∂ 4).left_inv]
  have heq : halfspaceCoordinateMap e.symm ∘ halfspaceCoordinateMap e =ᶠ[𝓝[range (𝓡∂ 4)] ((𝓡∂ 4) u)] id := by
    filter_upwards [hn] with v hv
    change (𝓡∂ 4) (e.symm ((𝓡∂ 4).symm ((𝓡∂ 4) (e ((𝓡∂ 4).symm v))))) = v
    rw [(𝓡∂ 4).left_inv, e.left_inv hv.1, (𝓡∂ 4).right_inv hv.2]
  have hpoint : (halfspaceCoordinateMap e.symm ∘ halfspaceCoordinateMap e) ((𝓡∂ 4) u) = id ((𝓡∂ 4) u) := by
    rw [Function.comp_apply, halfspaceCoordinateMap_at_model, halfspaceCoordinateMap_at_model, e.left_inv hu]
    rfl
  have hderiv := heq.fderivWithin_eq (𝕜 := ℝ) hpoint
  have hunique := (𝓡∂ 4).uniqueDiffOn ((𝓡∂ 4) u) ⟨u, rfl⟩
  rw [fderivWithin_comp_of_eq _ hg hf hmaps hunique (halfspaceCoordinateMap_at_model e u),
    halfspaceCoordinateMap_at_model, fderivWithin_id hunique] at hderiv
  exact hderiv

/-- Taking determinants of the actual derivative identity gives the inverse sign relation. -/
theorem halfspaceCoordinateMap_inverse_jacobian
    (e : OpenPartialHomeomorph (EuclideanHalfSpace 4) (EuclideanHalfSpace 4))
    (he : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ e e.source)
    (hei : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ e.symm e.target)
    (u : EuclideanHalfSpace 4) (hu : u ∈ e.source) :
    LinearMap.det (fderivWithin ℝ (halfspaceCoordinateMap e.symm) (range (𝓡∂ 4)) ((𝓡∂ 4) (e u))).toLinearMap *
      LinearMap.det (fderivWithin ℝ (halfspaceCoordinateMap e) (range (𝓡∂ 4)) ((𝓡∂ 4) u)).toLinearMap = 1 := by
  have h := congrArg (fun L : E4 →L[ℝ] E4 => LinearMap.det L.toLinearMap)
    (halfspaceCoordinateMap_inverse_derivative e he hei u hu)
  have hid : LinearMap.det (ContinuousLinearMap.id ℝ E4).toLinearMap = 1 := LinearMap.det_id
  simpa only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, hid] using h

end KnotHolonomy.Dots.Development.ImmersedCobordism
