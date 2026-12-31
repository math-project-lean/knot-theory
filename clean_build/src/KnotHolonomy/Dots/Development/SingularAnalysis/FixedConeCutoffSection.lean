import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeSmoothCore
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCutoffLimits

/-! Actual compact diagonal approximants and their native first-order output.
The real trace-Hilbert color norm and native cone cometric meet in the existing H coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Metric Manifold MeasureTheory Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ManifoldConnections SU2HilbertTrace SU2OneForm DiagonalCutoff
open KnotHolonomy.Analysis.SU2AngularConnection
open ReferenceConnection

/-- Every term is a genuine smooth native section, using the constructed admissible widths. -/
def cutoffSection (K : Representative) (σ : ConeSmoothSection K HilbertSU2) (n : ℕ) :
    ConeSmoothSection K HilbertSU2 :=
  coneSmoothSectionMultiply K (nativeCutoff K (nativeCutoffWidth K n))
    (nativeCutoff_contMDiff K (nativeCutoffWidth_pos K n)
      ((nativeCutoffWidth_small K n).trans (innerRadius_lt_outerRadius K)).le) σ

theorem cutoffSection_apply (K : Representative) (σ : ConeSmoothSection K HilbertSU2)
    (n : ℕ) (p : Complement K) : cutoffSection K σ n p = nativeCutoff K (nativeCutoffWidth K n) p • σ p := rfl

/-- Compactness is proved in the actual fixed-H coefficient carrier. -/
theorem cutoffSection_compact (K : Representative) (nu : ℝ) (z₀ : Circle)
    (σ : ConeSmoothSection K HilbertSU2) (n : ℕ) :
    HasCompactSupport (fieldCoordinates K nu z₀ (smoothNativeField K (cutoffSection K σ n, 0))) := by
  have hL := nativeCutoffWidth_pos K n
  have hr : Real.exp (-2 * nativeCutoffWidth K n) ≤ Family.KnotTubularNeighborhood.tubeRadius K := by
    have hle : Real.exp (-2 * nativeCutoffWidth K n) ≤ Real.exp (-nativeCutoffWidth K n) :=
      Real.exp_le_exp.mpr (by linarith)
    exact hle.trans (((nativeCutoffWidth_small K n).trans
      ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K))).le)
  apply HasCompactSupport.of_support_subset_isCompact (nativeCutoff_hasCompactSupport K hL hr)
  intro p hp
  by_contra hn
  have hz : nativeCutoff K (nativeCutoffWidth K n) p = 0 := notMem_tsupport_iff_eventuallyEq.mp hn |>.self_of_nhds
  apply hp
  simp [fieldCoordinates, smoothNativeField, fiberCoordinates, cutoffSection_apply, hz]

/-- The genuine native Leibniz rule turns parallelism into the scalar cutoff differential. -/
theorem cutoffSection_covariant_derivative (K : Representative)
    (cov : CovariantDerivative (𝓡 3) HilbertSU2 (Bundle.Trivial (Complement K) HilbertSU2))
    (σ : ConeSmoothSection K HilbertSU2) (hσ : ∀ p, cov σ p = 0) (n : ℕ) (p : Complement K) :
    cov (cutoffSection K σ n) p =
      (mvfderiv (𝓡 3) (nativeCutoff K (nativeCutoffWidth K n)) p).smulRight (σ p) := by
  have hf := (nativeCutoff_contMDiff K (nativeCutoffWidth_pos K n)
    ((nativeCutoffWidth_small K n).trans (innerRadius_lt_outerRadius K)).le).mdifferentiable (by simp)
  have he := cov.isCovariantDerivativeOnUniv.leibniz σ.mdifferentiableAt (hf p)
  change cov (nativeCutoff K (nativeCutoffWidth K n) • (σ : Complement K → HilbertSU2)) p = _ at he
  change cov (nativeCutoff K (nativeCutoffWidth K n) • (σ : Complement K → HilbertSU2)) p = _
  rw [he, hσ]
  ext v
  simp

/-- Physical norm of a genuine scalar-covector times color, in the exact fixed-H coordinates. -/
theorem scalarCovector_coordinates_norm_sq (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) (a : TangentSpace (𝓡 3) p →L[ℝ] ℝ) (v : HilbertSU2) :
    ‖fiberCoordinates K nu z₀ p (0, a.smulRight v)‖ ^ 2 =
      patchedConeCometric K nu z₀ p a a * ‖v‖ ^ 2 := by
  rw [fiberCoordinates_norm_sq K hnu, extendedInner]
  simp only [inner_zero_left, zero_add]
  rw [coloredCometric_frame K hnu, patchedConeCometric_eq_frame_sum K hnu]
  simp only [ContinuousLinearMap.smulRight_apply, real_inner_self_eq_norm_sq,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem negativeCovector_coordinates_norm_sq (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) (a : NativeOneForm K p) :
    ‖fiberCoordinates K nu z₀ p (0, -a)‖ ^ 2 = ‖fiberCoordinates K nu z₀ p (0, a)‖ ^ 2 := by
  have he : fiberCoordinates K nu z₀ p (0, -a) = -fiberCoordinates K nu z₀ p (0, a) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [fiberCoordinates]
  rw [he, norm_neg]

/-- Exact native B output norm for the genuine compact cutoff of a parallel section. -/
theorem cutoffSection_hessian_norm_sq (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : ConeSmoothSection K HilbertSU2)
    (hσ : ∀ p, hilbertNativeAdjointConnection (𝓡 3) A hA σ p = 0) (n : ℕ) (p : Complement K) :
    ‖fieldCoordinates K nu z₀ (smoothNativeField K
      (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg (cutoffSection K σ n, 0))) p‖ ^ 2 =
      nativeEnergy K nu z₀ (nativeCutoffWidth K n) p * ‖σ p‖ ^ 2 := by
  rw [nativeConeExtendedHessian_gauge]
  change ‖fiberCoordinates K nu z₀ p
    (0, -(hilbertNativeAdjointConnection (𝓡 3) A hA (cutoffSection K σ n) p))‖ ^ 2 = _
  rw [negativeCovector_coordinates_norm_sq,
    cutoffSection_covariant_derivative K _ σ hσ n p, scalarCovector_coordinates_norm_sq K hnu.ne']
  rfl

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
