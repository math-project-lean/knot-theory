import KnotHolonomy.Dots.Development.SingularAnalysis.RegularCollarRowsRestriction
import KnotHolonomy.Dots.Development.SingularAnalysis.WholeRegularCoverPairing
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularCoverWeakL2
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceCutoffGraphLimit
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceCutoffTest

/-! The actual maximal weak equation applied to the constructed cutoff tests,
with literal compatible-collar restriction and genuine whole-source L2 pairing. -/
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

/-- The genuine punctured weak equation becomes a whole-source Hilbert
pairing identity for every actual logarithmic cutoff test. -/
theorem maximalHessian_regularSourceCutoff_pairing (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (ell : ℕ) (z₀ : Circle) (b : Complement K) {R S L : ℝ}
    (hR : R ≤ innerRadius K) (hRS : R ≤ S) (hL : 0 < L)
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
    (hc : HasCompactSupport F) (hs : tsupport F ⊆ {x : Source | ‖x.2‖ < R}) :
    ⟪wholeRegularCoverL2Map K hn ell z₀ b hR g,
      regularSourceCutoffToL2 K R hL F (regularWholeSourceCompactTest_memLp K hR F hF hc)⟫_ℝ =
    ⟪wholeRegularCoverL2Map K hn ell z₀ b hR u,
      regularSourceCutoffOutputToL2 K hR hL beta hbeta F hF hc⟫_ℝ := by
  obtain ⟨hl,hr,he⟩ := maximalHessian_regularCoverL2_unrestricted_integral K hn ell z₀ b hR A hA hreg u g hw
    (regularCutoffTest K L F) (regularCutoffTest_contMDiff K hL F hF)
    (regularCutoffTest_hasCompactSupport K hL hR F hc hs) (regularCutoffTest_tsupport_radius K L F hs)
  unfold regularSourceCutoffToL2 regularSourceCutoffOutputToL2
  rw [wholeRegularCoverL2Map_inner_toLp K hn ell z₀ b hR,
    wholeRegularCoverL2Map_inner_toLp K hn ell z₀ b hR]
  change (∫ x, ⟪regularCoverL2Map K hn ell z₀ b hR g x,regularCutoffTest K L F x⟫_ℝ
    ∂regularOpenSourceMeasure K R) = _
  refine he.trans ?_
  apply integral_congr_ae
  filter_upwards [regularOpenSourceMeasure_ae_radius K hR] with x hx
  have hd := nativeRegularRows_restriction K n ell A hA q hcompat beta S hcollar
    (fun y => regularSourceCutoff L y • F y) ((regularSourceCutoff_contMDiff hL).smul hF) x (hx.trans_le hRS)
  exact congrArg (fun v : RealForm => ⟪regularCoverL2Map K hn ell z₀ b hR u x,v⟫_ℝ) hd

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
