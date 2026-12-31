import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorTranspose
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorNestedL2

/-! The actual inner Spatial cutoff, its fixed weighted input, and the
genuine outer plateau covering all of its topological support. Arbitrary L2
representatives are only compared almost everywhere; topological support
statements here concern the actual smooth scalar cutoff. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff SchwartzMap

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SpatialHessian
open SphereIntegration ReferenceConnection

theorem nativeExteriorOperatorPlateau_apply (K : Representative) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (x : Spatial) :
    nativeExteriorOperatorPlateau K z₀ hR hRt x =
      nativeExteriorCoordinateCutoff K z₀ hR hRt (nativeSpatialToCoordinate x) := rfl

theorem nativeExteriorOperatorPlateau_hasCompactSupport (K : Representative) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) :
    HasCompactSupport (nativeExteriorOperatorPlateau K z₀ hR hRt : Spatial → ℝ) :=
  (nativeExteriorCoordinateCutoff_hasCompactSupport K z₀ hR hRt).comp_isClosedEmbedding
    nativeSpatialToCoordinate.toHomeomorph.isClosedEmbedding

/-- Exact support transport through the genuine Euclidean coordinate CLE. -/
theorem nativeExteriorOperatorPlateau_tsupport (K : Representative) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) :
    tsupport (nativeExteriorOperatorPlateau K z₀ hR hRt) =
      nativeSpatialToCoordinate ⁻¹' tsupport (nativeExteriorCoordinateCutoff K z₀ hR hRt) :=
  tsupport_comp_eq_preimage (nativeExteriorCoordinateCutoff K z₀ hR hRt)
    nativeSpatialToCoordinate.toHomeomorph

/-- The actual inner real scalar fixes the exact weighted forward input.
This is an a.e. statement about the genuine L2 representative, with no
topological-support claim about a chosen arbitrary L2 representative. -/
theorem nativeExteriorOperatorPlateau_weightedForward_fixed (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (u : H K nu) :
    ∀ᵐ x : Spatial ∂volume, nativeExteriorOperatorPlateau K z₀ hR hRt x •
      (nativeExteriorWeightedForwardL2 K hnu z₀ hR hRt u) x =
        (nativeExteriorWeightedForwardL2 K hnu z₀ hR hRt u) x := by
  filter_upwards [nativeExteriorWeightedForwardL2_ae K hnu z₀ hR hRt u] with x hx
  rw [hx,nativeExteriorOperatorPlateau_apply]
  calc
    _ = nativeExteriorDensityWeight K hnu z₀ hR hRt x •
      (nativeExteriorCoordinateCutoff K z₀ hR hRt (nativeSpatialToCoordinate x) •
        nativeExteriorCoordinateRepresentative K nu z₀ R u (nativeSpatialToCoordinate x)) :=
      smul_comm _ _ _
    _ = _ := by rw [nativeExteriorCoordinateCutoff_fix]

/-- The entire inner cutoff support lies over the derived genuine outer
exterior, so every compact approximant with this support does as well. -/
theorem nativeExteriorOperatorPlateau_tsupport_outer (K : Representative) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) :
    tsupport (nativeExteriorOperatorPlateau K z₀ hR hRt) ⊆
      nativeSpatialToCoordinate ⁻¹'
        nativeExteriorCoordinateSet K z₀ (nativeExteriorOuterRadius K z₀ hR hRt) := by
  rw [nativeExteriorOperatorPlateau_tsupport]
  exact preimage_mono (nativeExteriorOuterRadius_covers_cutoff K z₀ hR hRt)

/-- The actual outer Spatial cutoff is one on a true neighborhood of every
point of the entire inner cutoff support. -/
theorem nativeExteriorOperatorPlateau_outer_germ (K : Representative) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (x : Spatial)
    (hx : x ∈ tsupport (nativeExteriorOperatorPlateau K z₀ hR hRt)) :
    (nativeExteriorOperatorPlateau K z₀ (nativeExteriorOuterRadius_pos K z₀ hR hRt)
      (nativeExteriorOuterRadius_le_tube K z₀ hR hRt) : Spatial → ℝ) =ᶠ[𝓝 x] (fun _ => 1) := by
  have hc : nativeSpatialToCoordinate x ∈ tsupport (nativeExteriorCoordinateCutoff K z₀ hR hRt) := by
    rwa [nativeExteriorOperatorPlateau_tsupport] at hx
  exact (nativeExteriorOuterCutoff_one_germ K z₀ hR hRt (nativeSpatialToCoordinate x) hc).comp_tendsto
    nativeSpatialToCoordinate.continuous.continuousAt

/-- Pulling an actual inner-support point back to the native carrier places
it outside the derived smaller tube. -/
theorem nativeExteriorOperatorPlateau_native_support_outside (K : Representative) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (p : Complement K)
    (hp : nativeSpatialCoordinates K z₀ p ∈ tsupport (nativeExteriorOperatorPlateau K z₀ hR hRt)) :
    p ∉ complementTubeBall K (nativeExteriorOuterRadius K z₀ hR hRt) := by
  have hx := nativeExteriorOperatorPlateau_tsupport_outer K z₀ hR hRt hp
  change nativeSpatialToCoordinate (nativeSpatialCoordinates K z₀ p) ∈
    nativeExteriorCoordinateSet K z₀ (nativeExteriorOuterRadius K z₀ hR hRt) at hx
  obtain ⟨q,hq,he⟩ := hx
  have hqp : q = p := (complementCoordinates_measurableEmbedding K z₀).injective
    (by simpa only [nativeSpatialCoordinates,ContinuousLinearEquiv.apply_symm_apply] using he)
  simpa only [hqp,Set.mem_compl_iff] using hq

end KnotHolonomy.Dots.Development.FixedConeBridge
