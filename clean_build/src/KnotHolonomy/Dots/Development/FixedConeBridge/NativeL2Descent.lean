import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceL2Extension
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularCoverPairing

/-!
# Continuous descent from the genuine whole regular-cover L2 space

The actual covered parameter has degree n.  The inverse descent is therefore
the Hilbert adjoint of the genuine whole-source lift divided by n.  The exact
supplied physical pairing formula proves that this is a left inverse on native
L2 fields supported in the actual smaller tube.  There is no global injectivity
claim for the forward map, which discards the field outside that tube.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SingularAnalysis SingularAnalysis.FixedCone SU2OneForm
open SphereIntegration ReferenceConnection
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- The exact degree-scaled pairing survives the actual null-axis L2 equivalence. -/
theorem wholeRegularCoverL2Map_inner_supported (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    (u v : H K (n : ℝ))
    (hv : ∀ᵐ p ∂patchedConeMeasure K (n : ℝ), p ∉ complementTubeBall K R → v p = 0) :
    ⟪wholeRegularCoverL2Map K hn ell z₀ b hR u,
      wholeRegularCoverL2Map K hn ell z₀ b hR v⟫_ℝ = (n : ℝ) * ⟪u,v⟫_ℝ := by
  change ⟪(regularSourceL2Equiv K hR).symm (regularCoverL2Map K hn ell z₀ b hR u),
    (regularSourceL2Equiv K hR).symm (regularCoverL2Map K hn ell z₀ b hR v)⟫_ℝ = _
  rw [LinearIsometryEquiv.inner_map_map]
  exact regularCoverL2Map_inner_supported K hn ell z₀ b hR u v hv

theorem wholeRegularCoverL2Map_opNorm_le (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K) :
    ‖wholeRegularCoverL2Map K hn ell z₀ b hR‖ ≤ Real.sqrt (n : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  exact wholeRegularCoverL2Map_norm_le K hn ell z₀ b hR

/-- The actual bounded inverse descent, with exactly one inverse covering degree. -/
def nativeWholeSourceDescent (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K) :
    WholeRegularSourceL2 K R →L[ℝ] H K (n : ℝ) :=
  (n : ℝ)⁻¹ • ContinuousLinearMap.adjoint (wholeRegularCoverL2Map K hn ell z₀ b hR)

@[simp] theorem nativeWholeSourceDescent_apply (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    (F : WholeRegularSourceL2 K R) :
    nativeWholeSourceDescent K hn ell z₀ b hR F =
      (n : ℝ)⁻¹ • ContinuousLinearMap.adjoint (wholeRegularCoverL2Map K hn ell z₀ b hR) F := rfl

/-- Quantitative L2 continuity derived from the actual lift's degree bound. -/
theorem nativeWholeSourceDescent_norm_le (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K) :
    ‖nativeWholeSourceDescent K hn ell z₀ b hR‖ ≤ (n : ℝ)⁻¹ * Real.sqrt (n : ℝ) := by
  rw [nativeWholeSourceDescent, norm_smul, LinearIsometryEquiv.norm_map,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  exact mul_le_mul_of_nonneg_left (wholeRegularCoverL2Map_opNorm_le K hn ell z₀ b hR)
    (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- The inverse is exact on genuinely supported native H fields, by the actual
finite-degree physical pairing formula. -/
theorem nativeWholeSourceDescent_lift_supported (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    (v : H K (n : ℝ))
    (hv : ∀ᵐ p ∂patchedConeMeasure K (n : ℝ), p ∉ complementTubeBall K R → v p = 0) :
    nativeWholeSourceDescent K hn ell z₀ b hR
      (wholeRegularCoverL2Map K hn ell z₀ b hR v) = v := by
  apply ext_inner_left ℝ
  intro u
  rw [nativeWholeSourceDescent_apply, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right,
    wholeRegularCoverL2Map_inner_supported K hn ell z₀ b hR u v hv,
    ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hn : (n : ℝ) ≠ 0), one_mul]

/-- The exact inverse statement for a literal native field obtains its a.e.
support from the actual coefficient function and supplied toH representative. -/
theorem nativeWholeSourceDescent_toH_supported (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R : ℝ} (hR : R ≤ innerRadius K)
    (v : NativeField K) (hv : NativeMemL2 K (n : ℝ) z₀ v)
    (hs : tsupport (fieldCoordinates K (n : ℝ) z₀ v) ⊆ complementTubeBall K R) :
    nativeWholeSourceDescent K hn ell z₀ b hR
      (wholeRegularCoverL2Map K hn ell z₀ b hR (toH K (n : ℝ) z₀ v hv)) =
      toH K (n : ℝ) z₀ v hv :=
  nativeWholeSourceDescent_lift_supported K hn ell z₀ b hR _
    (toH_vanish_off K (n : ℝ) z₀ v hv (complementTubeBall K R)
      ((subset_tsupport _).trans hs))

end KnotHolonomy.Dots.Development.FixedConeBridge
