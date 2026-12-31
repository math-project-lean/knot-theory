import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceCommutatorL2
import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceTestOutput

/-! Actual L2 graph convergence of logarithmic cutoff tests for the full
regular-source beta-H expression. No closed extension is chosen here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace ENNReal
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection GaugeGeometry SU2HilbertTrace SU2OneForm
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- The actual regular operator applied to a cutoff compact smooth test is L2. -/
theorem regularSourceCutoffOutput_memLp (K : Representative) {R L : ℝ}
    (hR : R ≤ innerRadius K) (hL : 0 < L)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (F : Source → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F)
    (hc : HasCompactSupport F) :
    MemLp (regularSourceRows K beta (fun x => regularSourceCutoff L x • F x))
      2 (regularTubeSourceMeasure K R) := by
  obtain ⟨B,hB0,hB⟩ := regularSourceCompactTest_bound F hF hc
  have hd := regularSourceCutoff_smul_memLp K R hL (regularSourceRows K beta F)
    (regularSourceRows_memLp K hR beta hbeta F hF hc)
  have he := regularSourceCutoffCommutator_memLp K hR hL F hF B hB
  apply (hd.add he).ae_eq
  filter_upwards with x
  exact (regularSourceRows_cutoff_product K hL beta F hF x).symm

/-- Actual quotient class of the output of the genuine cutoff test. -/
def regularSourceCutoffOutputToL2 (K : Representative) {R L : ℝ}
    (hR : R ≤ innerRadius K) (hL : 0 < L)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (F : Source → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F)
    (hc : HasCompactSupport F) : WholeRegularSourceL2 K R :=
  (regularSourceCutoffOutput_memLp K hR hL beta hbeta F hF hc).toLp
    (regularSourceRows K beta (fun x => regularSourceCutoff L x • F x))

/-- The literal derivative Leibniz identity descends to the actual L2 quotient. -/
theorem regularSourceCutoffOutputToL2_eq (K : Representative) {R L : ℝ}
    (hR : R ≤ innerRadius K) (hL : 0 < L)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (F : Source → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F)
    (hc : HasCompactSupport F) (B : ℝ) (hB : ∀ x : Source, ‖F x‖ ≤ B) :
    regularSourceCutoffOutputToL2 K hR hL beta hbeta F hF hc =
      regularSourceCutoffToL2 K R hL (regularSourceRows K beta F)
        (regularSourceRows_memLp K hR beta hbeta F hF hc) +
      regularSourceCommutatorToL2 K hR hL F hF B hB := by
  apply Lp.ext
  filter_upwards [(regularSourceCutoffOutput_memLp K hR hL beta hbeta F hF hc).coeFn_toLp,
    (regularSourceCutoff_smul_memLp K R hL (regularSourceRows K beta F)
      (regularSourceRows_memLp K hR beta hbeta F hF hc)).coeFn_toLp,
    (regularSourceCutoffCommutator_memLp K hR hL F hF B hB).coeFn_toLp,
    Lp.coeFn_add (regularSourceCutoffToL2 K R hL (regularSourceRows K beta F)
      (regularSourceRows_memLp K hR beta hbeta F hF hc))
      (regularSourceCommutatorToL2 K hR hL F hF B hB)] with x ho hd he ha
  change regularSourceCutoffOutputToL2 K hR hL beta hbeta F hF hc x = _ at ho
  change regularSourceCutoffToL2 K R hL (regularSourceRows K beta F)
    (regularSourceRows_memLp K hR beta hbeta F hF hc) x = _ at hd
  change regularSourceCommutatorToL2 K hR hL F hF B hB x = _ at he
  rw [ho,ha,Pi.add_apply,hd,he]
  exact regularSourceRows_cutoff_product K hL beta F hF x

/-- Strong convergence of the full actual output, with the cutoff commutator
controlled in the true regular measure and physical coefficient norm. -/
theorem regularSourceCutoffOutputToL2_tendsto (K : Representative) {R : ℝ}
    (hR : R ≤ innerRadius K)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (F : Source → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F)
    (hc : HasCompactSupport F) :
    Tendsto (fun k : ℕ => regularSourceCutoffOutputToL2 K hR (regularSourceCutoffWidth_pos k)
      beta hbeta F hF hc) atTop
      (𝓝 ((regularSourceRows_memLp K hR beta hbeta F hF hc).toLp (regularSourceRows K beta F))) := by
  obtain ⟨B,hB0,hB⟩ := regularSourceCompactTest_bound F hF hc
  simp_rw [regularSourceCutoffOutputToL2_eq K hR _ beta hbeta F hF hc B hB]
  have hd := regularSourceCutoffToL2_tendsto K hR (regularSourceRows K beta F)
    (regularSourceRows_memLp K hR beta hbeta F hF hc)
  have he := regularSourceCommutatorToL2_tendsto K hR F hF B hB
  simpa using hd.add he

/-- Genuine graph convergence of full-source compact smooth tests and their
actual regular operator outputs; it does not assert equality of closed domains. -/
theorem regularSourceCutoff_graph_tendsto (K : Representative) {R : ℝ}
    (hR : R ≤ innerRadius K)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (F : Source → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F)
    (hc : HasCompactSupport F) :
    Tendsto (fun k : ℕ =>
      (regularSourceCutoffToL2 K R (regularSourceCutoffWidth_pos k) F
        (regularWholeSourceCompactTest_memLp K hR F hF hc),
       regularSourceCutoffOutputToL2 K hR (regularSourceCutoffWidth_pos k) beta hbeta F hF hc))
      atTop (𝓝 ((regularWholeSourceCompactTest_memLp K hR F hF hc).toLp F,
        (regularSourceRows_memLp K hR beta hbeta F hF hc).toLp (regularSourceRows K beta F))) :=
  (regularSourceCutoffToL2_tendsto K hR F (regularWholeSourceCompactTest_memLp K hR F hF hc)).prodMk_nhds
    (regularSourceCutoffOutputToL2_tendsto K hR beta hbeta F hF hc)

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
