import KnotHolonomy.Dots.Development.SingularAnalysis.RegularCollarCutoffWeakTest

/-! Genuine weak removability of the null normal axis for the actual covered
maximal graph on a positive compatible collar. This supplies a weak equation,
not H1 regularity or an equality of self-adjoint singular domains. -/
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

variable (K : Representative) {n : ℕ} (hn : n ≠ 0)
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
  (u g : H K (n : ℝ))
  (hw : (u,g) ∈ (maximalHessian K (by exact_mod_cast Nat.pos_of_ne_zero hn) z₀ A hA hreg).graph)
  (F : Source → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F)
  (hc : HasCompactSupport F) (hs : tsupport F ⊆ {x : Source | ‖x.2‖ < R})

include hRS hA hreg hcompat hbeta hcollar hw hF hc hs

/-- Every genuine maximal weak pair satisfies the full-source weak pairing
against arbitrary compact smooth tests crossing the axis, on a strictly
positive compatible collar. The logarithmic cutoff error is proved in L2. -/
theorem maximalHessian_regularSource_axis_pairing (_hR0 : 0 < R) :
    ⟪wholeRegularCoverL2Map K hn ell z₀ b hR g,
      (regularWholeSourceCompactTest_memLp K hR F hF hc).toLp F⟫_ℝ =
    ⟪wholeRegularCoverL2Map K hn ell z₀ b hR u,
      (regularSourceRows_memLp K hR beta hbeta F hF hc).toLp (regularSourceRows K beta F)⟫_ℝ := by
  have hl := (tendsto_const_nhds (x := wholeRegularCoverL2Map K hn ell z₀ b hR g)).inner (𝕜 := ℝ)
    (regularSourceCutoffToL2_tendsto K hR F (regularWholeSourceCompactTest_memLp K hR F hF hc))
  have hr := (tendsto_const_nhds (x := wholeRegularCoverL2Map K hn ell z₀ b hR u)).inner (𝕜 := ℝ)
    (regularSourceCutoffOutputToL2_tendsto K hR beta hbeta F hF hc)
  have he (k : ℕ) := maximalHessian_regularSourceCutoff_pairing K hn ell z₀ b hR hRS
    (regularSourceCutoffWidth_pos k) A hA hreg q hcompat beta hbeta hcollar u g hw F hF hc hs
  exact tendsto_nhds_unique hl (hr.congr' (Filter.Eventually.of_forall (fun k => (he k).symm)))

/-- The actual covered maximal pair has a genuine distributional weak equation
through the normal axis in the original whole-source measure. Both physical
pairings are integrable; no pointwise trace or selected closed domain is assumed. -/
theorem maximalHessian_regularSource_axis_integral (hR0 : 0 < R) :
    Integrable (fun x => ⟪wholeRegularCoverL2Map K hn ell z₀ b hR g x,F x⟫_ℝ)
      (regularTubeSourceMeasure K R) ∧
    Integrable (fun x => ⟪wholeRegularCoverL2Map K hn ell z₀ b hR u x,regularSourceRows K beta F x⟫_ℝ)
      (regularTubeSourceMeasure K R) ∧
    (∫ x, ⟪wholeRegularCoverL2Map K hn ell z₀ b hR g x,F x⟫_ℝ ∂regularTubeSourceMeasure K R) =
    (∫ x, ⟪wholeRegularCoverL2Map K hn ell z₀ b hR u x,regularSourceRows K beta F x⟫_ℝ
      ∂regularTubeSourceMeasure K R) := by
  refine ⟨wholeRegularSourceL2_integrable_inner K R _ F
    (regularWholeSourceCompactTest_memLp K hR F hF hc),
    wholeRegularSourceL2_integrable_inner K R _ (regularSourceRows K beta F)
      (regularSourceRows_memLp K hR beta hbeta F hF hc),?_⟩
  have he := maximalHessian_regularSource_axis_pairing K hn ell z₀ b hR hRS A hA hreg q hcompat beta hbeta
    hcollar u g hw F hF hc hs hR0
  simpa only [wholeRegularSourceL2_inner_toLp] using he

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
