import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeCutoffSection

/-! Actual H representatives of compact smooth approximants and their native
B outputs, with exact squared norm identities. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Metric Manifold MeasureTheory Bundle
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry ManifoldConnections SU2HilbertTrace SU2OneForm DiagonalCutoff
open KnotHolonomy.Analysis.SU2AngularConnection

variable (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z₀ : Circle)

/-- The actual value in H of a smooth section with a proved constant physical norm. -/
def smoothZeroH (σ : ConeSmoothSection K HilbertSU2) (c : ℝ) (hc : ∀ p, ‖σ p‖ = c) : H K nu :=
  toH K nu z₀ (nativeZeroForm K σ)
    (nativeZeroForm_memL2 K hnu z₀
      ((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp σ.contMDiff).continuous c
      (fun p => (hc p).le))

/-- The actual H value of the compact native cutoff. -/
def cutoffValueH (σ : ConeSmoothSection K HilbertSU2) (n : ℕ) : H K nu :=
  toH K nu z₀ (smoothNativeField K (cutoffSection K σ n, 0))
    (smoothNativeField_memL2 K hnu z₀ _ (cutoffSection_compact K nu z₀ σ n))

/-- The actual H value of its smooth original-A Hessian output. -/
def cutoffOutputH (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : ConeSmoothSection K HilbertSU2) (n : ℕ) : H K nu :=
  toH K nu z₀ (smoothNativeField K (nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg (cutoffSection K σ n, 0)))
    (compactHessian_output_memL2 K hnu z₀ A hA hreg _ (cutoffSection_compact K nu z₀ σ n))

theorem cutoff_pair_mem_graph (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : ConeSmoothSection K HilbertSU2) (n : ℕ) :
    (cutoffValueH K hnu z₀ σ n, cutoffOutputH K hnu z₀ A hA hreg σ n) ∈
      compactHessianGraph K hnu z₀ A hA hreg :=
  ⟨(cutoffSection K σ n, 0), cutoffSection_compact K nu z₀ σ n, rfl⟩

include hnu in
/-- The actual L2 quotient norm is the integral of the same native physical coefficients. -/
theorem toH_norm_sq_coordinates (u : NativeField K) (hu : NativeMemL2 K nu z₀ u) :
    ‖toH K nu z₀ u hu‖ ^ 2 = ∫ p, ‖fieldCoordinates K nu z₀ u p‖ ^ 2 ∂patchedConeMeasure K nu := by
  rw [toH_norm_sq K hnu.ne']
  apply integral_congr_ae
  filter_upwards with p
  exact (fiberCoordinates_norm_sq K hnu.ne' z₀ p (u p)).symm

/-- No point representatives are silently identified: the value-error identity uses the actual a.e. L2 equalities. -/
theorem cutoffValueH_error_norm_sq (σ : ConeSmoothSection K HilbertSU2)
    (c : ℝ) (hc : ∀ p, ‖σ p‖ = c) (n : ℕ) :
    ‖cutoffValueH K hnu z₀ σ n - smoothZeroH K hnu z₀ σ c hc‖ ^ 2 =
      (∫ p, nativeCutoffError K (nativeCutoffWidth K n) p ^ 2 ∂patchedConeMeasure K nu) * c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (cutoffValueH K hnu z₀ σ n) (smoothZeroH K hnu z₀ σ c hc),
    toH_ae K nu z₀ (smoothNativeField K (cutoffSection K σ n, 0))
      (smoothNativeField_memL2 K hnu z₀ _ (cutoffSection_compact K nu z₀ σ n)),
    toH_ae K nu z₀ (nativeZeroForm K σ)
      (nativeZeroForm_memL2 K hnu z₀
        ((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp σ.contMDiff).continuous c
        (fun p => (hc p).le))] with p hsub hcut hval
  change (cutoffValueH K hnu z₀ σ n) p = _ at hcut
  change (smoothZeroH K hnu z₀ σ c hc) p = _ at hval
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [hcut, hval, real_inner_self_eq_norm_sq]
  change ‖zeroFormInclusion (nativeCutoff K (nativeCutoffWidth K n) p • σ p) - zeroFormInclusion (σ p)‖ ^ 2 = _
  rw [← map_sub, zeroFormInclusion_norm]
  have he : nativeCutoff K (nativeCutoffWidth K n) p • σ p - σ p =
      (nativeCutoff K (nativeCutoffWidth K n) p - 1) • σ p := by rw [sub_smul, one_smul]
  rw [he, norm_smul, hc, mul_pow, Real.norm_eq_abs, sq_abs]
  dsimp [nativeCutoffError]
  ring

/-- Exact native Hessian-output energy in the fixed H, for an actually parallel section. -/
theorem cutoffOutputH_norm_sq (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : ConeSmoothSection K HilbertSU2)
    (hσ : ∀ p, hilbertNativeAdjointConnection (𝓡 3) A hA σ p = 0)
    (c : ℝ) (hc : ∀ p, ‖σ p‖ = c) (n : ℕ) :
    ‖cutoffOutputH K hnu z₀ A hA hreg σ n‖ ^ 2 =
      (∫ p, nativeEnergy K nu z₀ (nativeCutoffWidth K n) p ∂patchedConeMeasure K nu) * c ^ 2 := by
  rw [cutoffOutputH, toH_norm_sq_coordinates K hnu]
  simp_rw [cutoffSection_hessian_norm_sq K hnu z₀ A hA hreg σ hσ, hc]
  exact integral_mul_const _ _

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
