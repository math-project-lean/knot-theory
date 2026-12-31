import KnotHolonomy.Handoff20261011.NativeFlatCoreCrossTerm
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeCoreLinear

/-!
# Actual compact-core degree splitting and output energy

The two maps below act on the original compact smooth native core. The zero
degree map keeps the literal smooth scalar section and sets the native one-form
to zero; its support proof comes from the existing physical coordinates. The
one degree map is the genuine difference from the identity, in the same core.

Actual flatness and the proved native cross integral imply orthogonality of
their original Hessian outputs. Pythagoras therefore bounds each projected
output by the unprojected output in the unchanged physical H. No full-domain
projection, scalar PDE solution or T-squared commutation is assumed here.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Handoff20261011.NativeCompactDegreeEnergy
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace
open KnotHolonomy.Analysis.SU2AngularConnection
open NativeFlatCoreCrossTerm

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)

/-- The actual zero-form projection preserves the original smooth compact core. -/
def compactDegreeZero : compactSmoothCore K nu z₀ →ₗ[ℝ] compactSmoothCore K nu z₀ where
  toFun u := ⟨(u.val.1, 0), by
    have hs := (nativeConePair_components_hasCompactSupport K hnu.ne' z₀
      u.val u.property).1
    change HasCompactSupport (fun p => zeroFormInclusion (u.val.1 p))
    exact hs.comp_left (g := zeroFormInclusion) (map_zero zeroFormInclusion)⟩
  map_add' u v := by
    apply Subtype.ext
    change ((u + v).val.1, (0 : ConeSmoothOneForm K HilbertSU2)) =
      (u.val.1, 0) + (v.val.1, 0)
    simp
  map_smul' c u := by
    apply Subtype.ext
    change ((c • u).val.1, (0 : ConeSmoothOneForm K HilbertSU2)) =
      c • (u.val.1, 0)
    simp

/-- The actual one-form projection remains in the same core by its submodule subtraction. -/
def compactDegreeOne : compactSmoothCore K nu z₀ →ₗ[ℝ] compactSmoothCore K nu z₀ where
  toFun u := ⟨(0, u.val.2), by
    have hs := (compactSmoothCore K nu z₀).sub_mem u.property
      (compactDegreeZero K hnu z₀ u).property
    change u.val - (u.val.1, 0) ∈ compactSmoothCore K nu z₀ at hs
    have he : u.val - (u.val.1, 0) = (0, u.val.2) := by
      apply Prod.ext
      · change u.val.1 - u.val.1 = 0
        exact sub_self _
      · change u.val.2 - 0 = u.val.2
        exact sub_zero _
    rwa [he] at hs⟩
  map_add' u v := by
    apply Subtype.ext
    change ((0 : ConeSmoothSection K HilbertSU2), (u + v).val.2) =
      (0, u.val.2) + (0, v.val.2)
    simp
  map_smul' c u := by
    apply Subtype.ext
    change ((0 : ConeSmoothSection K HilbertSU2), (c • u).val.2) =
      c • (0, u.val.2)
    simp

@[simp] theorem compactDegreeZero_val (u : compactSmoothCore K nu z₀) :
    (compactDegreeZero K hnu z₀ u).val = (u.val.1, 0) := rfl

@[simp] theorem compactDegreeOne_val (u : compactSmoothCore K nu z₀) :
    (compactDegreeOne K hnu z₀ u).val = (0, u.val.2) := rfl

/-- Both genuine compact parts sum to the original compact field. -/
theorem compactDegreeZero_add_degreeOne (u : compactSmoothCore K nu z₀) :
    compactDegreeZero K hnu z₀ u + compactDegreeOne K hnu z₀ u = u := by
  apply Subtype.ext
  change (u.val.1, 0) + (0, u.val.2) = u.val
  simp

/-- The original compact inclusion uses exactly the integrated physical native pairing. -/
theorem compactCoreToH_inner (u v : compactSmoothCore K nu z₀) :
    ⟪compactCoreToH K z₀ hnu u, compactCoreToH K z₀ hnu v⟫_ℝ =
      ∫ p, extendedInner K nu z₀ p (smoothNativeField K u.val p)
        (smoothNativeField K v.val p) ∂patchedConeMeasure K nu :=
  toH_inner K hnu.ne' z₀ (smoothNativeField K u.val) (smoothNativeField K v.val)
    (smoothNativeField_memL2 K hnu z₀ u.val u.property)
    (smoothNativeField_memL2 K hnu z₀ v.val v.property)

variable (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
  (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
  (hflat : ∀ p, complementCurvature K A p = 0)

include hflat

/-- Flatness kills the integrated cross term between the two actual compact Hessian outputs. -/
theorem compactDegreeHessian_inner_zero (u : compactSmoothCore K nu z₀) :
    ⟪compactCoreToH K z₀ hnu
        (compactCoreHessian K z₀ hnu A hA hreg (compactDegreeZero K hnu z₀ u)),
      compactCoreToH K z₀ hnu
        (compactCoreHessian K z₀ hnu A hA hreg (compactDegreeOne K hnu z₀ u))⟫_ℝ = 0 := by
  let cov := hilbertNativeAdjointConnection (𝓡 3) A hA
  let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg
  let cross := fun p => nativeConeOneFormInner K nu z₀ p
    (nativeSmoothD0 cov hcov u.val.1 p)
    (nativeSmoothHodgeD1 K hnu.ne' z₀ cov hcov u.val.2 p)
  have hcross : (∫ p, cross p ∂patchedConeMeasure K nu) = 0 :=
    (nativeHilbert_D0_curl_integral_eq_zero_of_flat K A hA hreg hflat hnu z₀
      u.val.1 u.val.2
      (nativeConePair_components_hasCompactSupport K hnu.ne' z₀ u.val u.property).2).2
  rw [compactCoreToH_inner]
  calc
    (∫ p, extendedInner K nu z₀ p
        (smoothNativeField K
          (compactCoreHessian K z₀ hnu A hA hreg (compactDegreeZero K hnu z₀ u)).val p)
        (smoothNativeField K
          (compactCoreHessian K z₀ hnu A hA hreg (compactDegreeOne K hnu z₀ u)).val p)
        ∂patchedConeMeasure K nu) =
        ∫ p, -cross p ∂patchedConeMeasure K nu := by
      apply integral_congr_ae
      filter_upwards with p
      change extendedInner K nu z₀ p
        (smoothNativeField K
          (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg
            (compactDegreeZero K hnu z₀ u).val) p)
        (smoothNativeField K
          (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg
            (compactDegreeOne K hnu z₀ u).val) p) = -cross p
      rw [compactDegreeZero_val, compactDegreeOne_val, nativeConeExtendedHessian_gauge,
        nativeConeExtendedHessian, coneSmoothExtendedHessian_apply]
      simp [cross, cov, smoothNativeField, extendedInner,
        coloredCometric_frame K hnu.ne', nativeConeOneFormInner]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by rw [integral_neg, hcross, neg_zero]

/-- Exact orthogonal output energy splitting, in the original physical H and literal block. -/
theorem compactDegreeHessian_energy (u : compactSmoothCore K nu z₀) :
    ‖compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u)‖ ^ 2 =
      ‖compactCoreToH K z₀ hnu
        (compactCoreHessian K z₀ hnu A hA hreg (compactDegreeZero K hnu z₀ u))‖ ^ 2 +
      ‖compactCoreToH K z₀ hnu
        (compactCoreHessian K z₀ hnu A hA hreg (compactDegreeOne K hnu z₀ u))‖ ^ 2 := by
  have hs : compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u) =
      compactCoreToH K z₀ hnu
        (compactCoreHessian K z₀ hnu A hA hreg (compactDegreeZero K hnu z₀ u)) +
      compactCoreToH K z₀ hnu
        (compactCoreHessian K z₀ hnu A hA hreg (compactDegreeOne K hnu z₀ u)) := by
    calc
      _ = compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg
          (compactDegreeZero K hnu z₀ u + compactDegreeOne K hnu z₀ u)) := by
        rw [compactDegreeZero_add_degreeOne]
      _ = _ := by simp only [map_add]
  rw [hs, norm_add_sq_real, compactDegreeHessian_inner_zero K hnu z₀ A hA hreg hflat]
  ring

/-- Each actual compact degree output is bounded by the unchanged full Hessian output. -/
theorem compactDegreeHessian_norm_le (u : compactSmoothCore K nu z₀) :
    ‖compactCoreToH K z₀ hnu
        (compactCoreHessian K z₀ hnu A hA hreg (compactDegreeZero K hnu z₀ u))‖ ≤
      ‖compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u)‖ ∧
    ‖compactCoreToH K z₀ hnu
        (compactCoreHessian K z₀ hnu A hA hreg (compactDegreeOne K hnu z₀ u))‖ ≤
      ‖compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg u)‖ := by
  have he := compactDegreeHessian_energy K hnu z₀ A hA hreg hflat u
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    nlinarith [sq_nonneg ‖compactCoreToH K z₀ hnu
      (compactCoreHessian K z₀ hnu A hA hreg (compactDegreeOne K hnu z₀ u))‖]
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    nlinarith [sq_nonneg ‖compactCoreToH K z₀ hnu
      (compactCoreHessian K z₀ hnu A hA hreg (compactDegreeZero K hnu z₀ u))‖]

end KnotHolonomy.Handoff20261011.NativeCompactDegreeEnergy
