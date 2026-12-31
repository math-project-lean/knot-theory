import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourcePrincipalSplit
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularLongitudeMultiplier
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularWeakAxisRemoval

/-! The actual bounded longitude coefficient is transferred to the L2 output
of the genuine weak equation, leaving the unchanged zero-connection source rows. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace ENNReal Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection GaugeGeometry ManifoldConnections SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- The literal principal test output is genuinely L2, including the axis. -/
theorem regularSourcePrincipal_memLp (K : Representative) {R : ℝ} (hR : R ≤ innerRadius K)
    (F : Source → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F) (hc : HasCompactSupport F) :
    MemLp (regularSourceRows K 0 F) 2 (regularTubeSourceMeasure K R) :=
  regularSourceRows_memLp K hR 0 contMDiff_const F hF hc

/-- Exact actual L2 quotient splitting of the smooth beta-H test output. -/
theorem regularSourceRows_toLp_split (K : Representative) {R : ℝ} (hR : R ≤ innerRadius K)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (B : ℝ) (hB : ∀ s : Circle, |regularLongitudeCoefficient K beta s| ≤ B)
    (F : Source → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F) (hc : HasCompactSupport F) :
    (regularSourceRows_memLp K hR beta hbeta F hF hc).toLp (regularSourceRows K beta F) =
      (regularSourcePrincipal_memLp K hR F hF hc).toLp (regularSourceRows K 0 F) +
      regularLongitudeMultiplier K R beta hbeta B hB ((regularWholeSourceCompactTest_memLp K hR F hF hc).toLp F) := by
  apply Lp.ext
  filter_upwards [(regularSourceRows_memLp K hR beta hbeta F hF hc).coeFn_toLp,
    (regularSourcePrincipal_memLp K hR F hF hc).coeFn_toLp,
    (regularWholeSourceCompactTest_memLp K hR F hF hc).coeFn_toLp,
    regularLongitudeMultiplier_ae K R beta hbeta B hB ((regularWholeSourceCompactTest_memLp K hR F hF hc).toLp F),
    Lp.coeFn_add ((regularSourcePrincipal_memLp K hR F hF hc).toLp (regularSourceRows K 0 F))
      (regularLongitudeMultiplier K R beta hbeta B hB ((regularWholeSourceCompactTest_memLp K hR F hF hc).toLp F))]
      with x ho hp hf hq ha
  rw [ho,ha,Pi.add_apply,hp,hq,hf]
  exact regularSourceRows_longitude K beta F x

/-- Genuine weak reduction in the same Hilbert carrier, proved using the
actual symmetric physical longitude multiplier. -/
theorem regularSourceWeak_remove_longitude (K : Representative) {R : ℝ} (hR : R ≤ innerRadius K)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (B : ℝ) (hB : ∀ s : Circle, |regularLongitudeCoefficient K beta s| ≤ B)
    (U G : WholeRegularSourceL2 K R)
    (F : Source → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F) (hc : HasCompactSupport F)
    (hw : ⟪G,(regularWholeSourceCompactTest_memLp K hR F hF hc).toLp F⟫_ℝ =
      ⟪U,(regularSourceRows_memLp K hR beta hbeta F hF hc).toLp (regularSourceRows K beta F)⟫_ℝ) :
    ⟪G-regularLongitudeMultiplier K R beta hbeta B hB U,
      (regularWholeSourceCompactTest_memLp K hR F hF hc).toLp F⟫_ℝ =
    ⟪U,(regularSourcePrincipal_memLp K hR F hF hc).toLp (regularSourceRows K 0 F)⟫_ℝ := by
  rw [regularSourceRows_toLp_split K hR beta hbeta B hB F hF hc,inner_add_right] at hw
  rw [inner_sub_left,regularLongitudeMultiplier_inner K R beta hbeta B hB]
  linarith

/-- The actual corrected L2 output retains a quantitative bound and the low-frequency value term. -/
theorem regularSourceCorrectedOutput_norm (K : Representative) (R : ℝ)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ s : Circle, |regularLongitudeCoefficient K beta s| ≤ B)
    (U G : WholeRegularSourceL2 K R) :
    ‖G-regularLongitudeMultiplier K R beta hbeta B hB U‖ ≤ ‖G‖ + 2*B*‖U‖ := by
  refine (norm_sub_le _ _).trans (add_le_add (le_refl ‖G‖) ?_)
  exact ((regularLongitudeMultiplier K R beta hbeta B hB).le_opNorm U).trans
    (mul_le_mul_of_nonneg_right (regularLongitudeMultiplier_norm_le K R beta hbeta B hB0 hB) (norm_nonneg _))

/-- Actual maximal-domain native values satisfy the principal weak equation
across the axis after the proved bounded longitude term is moved to the output. -/
theorem maximalHessian_regularSource_principal_pairing (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R S : ℝ}
    (hR : R ≤ innerRadius K) (hRS : R ≤ S)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p w, A p w ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (q : ℚ) (hcompat : (n : ℝ) * (q : ℝ) = (ell : ℝ))
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (hcollar : NativeCollarNormalForm K A (q : ℝ) beta S)
    (B : ℝ) (hB : ∀ s : Circle, |regularLongitudeCoefficient K beta s| ≤ B)
    (u g : H K (n : ℝ))
    (hw : (u,g) ∈ (maximalHessian K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀ A hA hreg).graph)
    (F : Source → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F)
    (hc : HasCompactSupport F) (hs : tsupport F ⊆ {x : Source | ‖x.2‖ < R}) (hR0 : 0 < R) :
    ⟪wholeRegularCoverL2Map K hn ell z₀ b hR g -
      regularLongitudeMultiplier K R beta hbeta B hB (wholeRegularCoverL2Map K hn ell z₀ b hR u),
      (regularWholeSourceCompactTest_memLp K hR F hF hc).toLp F⟫_ℝ =
    ⟪wholeRegularCoverL2Map K hn ell z₀ b hR u,
      (regularSourcePrincipal_memLp K hR F hF hc).toLp (regularSourceRows K 0 F)⟫_ℝ :=
  regularSourceWeak_remove_longitude K hR beta hbeta B hB _ _ F hF hc
    (maximalHessian_regularSource_axis_pairing K hn ell z₀ b hR hRS A hA hreg q hcompat beta hbeta hcollar
      u g hw F hF hc hs hR0)

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
