import KnotHolonomy.Dots.Development.FixedConeBridge.NativeExteriorPlateauSupport

/-! Genuine scalar support and pairing identities for the two nested native
plateaux. These are pointwise and a.e. consequences of the constructed outer
plateau, not assumptions about the support of the original maximal output. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff SchwartzMap InnerProductSpace

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm SpatialHessian
open SphereIntegration ReferenceConnection

/-- Nonzero values of the actual inner native scalar occur only in the
derived outer exterior. -/
theorem nativeExteriorPlateau_inner_nonzero_outside (K : Representative) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (p : Complement K)
    (hp : nativeExteriorPlateau K z₀ hR hRt p ≠ 0) :
    p ∉ complementTubeBall K (nativeExteriorOuterRadius K z₀ hR hRt) := by
  apply nativeExteriorOperatorPlateau_native_support_outside K z₀ hR hRt p
  apply subset_tsupport
  change nativeExteriorOperatorPlateau K z₀ hR hRt (nativeSpatialCoordinates K z₀ p) ≠ 0
  simpa only [nativeExteriorOperatorPlateau_apply,nativeExteriorPlateau,nativeSpatialCoordinates,
    ContinuousLinearEquiv.apply_symm_apply] using hp

theorem nativeExteriorPlateau_zero_outer_tube (K : Representative) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (p : Complement K)
    (hp : p ∈ complementTubeBall K (nativeExteriorOuterRadius K z₀ hR hRt)) :
    nativeExteriorPlateau K z₀ hR hRt p = 0 := by
  by_contra hn
  exact nativeExteriorPlateau_inner_nonzero_outside K z₀ hR hRt p hn hp

/-- The actual outer scalar fixes the entire inner scalar, at every native
point, including all support boundaries. -/
theorem nativeExteriorPlateau_outer_mul_inner (K : Representative) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (p : Complement K) :
    nativeExteriorPlateau K z₀ (nativeExteriorOuterRadius_pos K z₀ hR hRt)
      (nativeExteriorOuterRadius_le_tube K z₀ hR hRt) p * nativeExteriorPlateau K z₀ hR hRt p =
        nativeExteriorPlateau K z₀ hR hRt p := by
  by_cases hp : nativeExteriorPlateau K z₀ hR hRt p = 0
  · rw [hp,mul_zero]
  · rw [(nativeExteriorPlateau_one_germ K z₀ (nativeExteriorOuterRadius_pos K z₀ hR hRt)
      (nativeExteriorOuterRadius_le_tube K z₀ hR hRt) p
      (nativeExteriorPlateau_inner_nonzero_outside K z₀ hR hRt p hp)).eq_of_nhds,one_mul]

/-- The actual localization of any original output has zero value a.e. on
the derived smaller tube. No support condition is imposed on that output. -/
theorem nativeExteriorPlateauL2_zero_outer_tube (K : Representative) (nu : ℝ) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (g : H K nu) :
    ∀ᵐ p ∂patchedConeMeasure K nu,
      p ∈ complementTubeBall K (nativeExteriorOuterRadius K z₀ hR hRt) →
        (nativeExteriorPlateauL2 K nu z₀ hR hRt g) p = 0 := by
  filter_upwards [nativeExteriorPlateauL2_ae K nu z₀ hR hRt g] with p hp ht
  rw [hp,nativeExteriorPlateau_zero_outer_tube K z₀ hR hRt p ht,zero_smul]

theorem nativeExteriorPlateauL2_outer_inner (K : Representative) (nu : ℝ) (z₀ : Circle)
    {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K) (g : H K nu) :
    nativeExteriorPlateauL2 K nu z₀ (nativeExteriorOuterRadius_pos K z₀ hR hRt)
      (nativeExteriorOuterRadius_le_tube K z₀ hR hRt)
      (nativeExteriorPlateauL2 K nu z₀ hR hRt g) = nativeExteriorPlateauL2 K nu z₀ hR hRt g := by
  apply Lp.ext
  filter_upwards [nativeExteriorPlateauL2_ae K nu z₀ (nativeExteriorOuterRadius_pos K z₀ hR hRt)
    (nativeExteriorOuterRadius_le_tube K z₀ hR hRt) (nativeExteriorPlateauL2 K nu z₀ hR hRt g),
    nativeExteriorPlateauL2_ae K nu z₀ hR hRt g] with p ho hi
  rw [ho,hi,smul_smul,nativeExteriorPlateau_outer_mul_inner]

/-- Exact relocation of the inner scalar in the original Hilbert pairing.
It applies to every real L2 test, in particular every genuine Schwartz test. -/
theorem nativeExteriorReturnL2_inner_pairing (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) {R : ℝ} (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (F : RealSpatialL2) (g : H K nu) :
    ⟪nativeExteriorReturnL2 K hnu z₀ (nativeExteriorOuterRadius_pos K z₀ hR hRt)
        (nativeExteriorOuterRadius_le_tube K z₀ hR hRt) F,
      nativeExteriorPlateauL2 K nu z₀ hR hRt g⟫_ℝ =
      ⟪nativeExteriorReturnL2 K hnu z₀ hR hRt F,g⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [nativeExteriorReturnL2_ae K hnu z₀
    (nativeExteriorOuterRadius_pos K z₀ hR hRt) (nativeExteriorOuterRadius_le_tube K z₀ hR hRt) F,
    nativeExteriorReturnL2_ae K hnu z₀ hR hRt F,nativeExteriorPlateauL2_ae K nu z₀ hR hRt g]
      with p ho hi hg
  rw [ho,hi,hg,real_inner_smul_left,real_inner_smul_right,real_inner_smul_left,
    ← mul_assoc,nativeExteriorPlateau_outer_mul_inner]

end KnotHolonomy.Dots.Development.FixedConeBridge
