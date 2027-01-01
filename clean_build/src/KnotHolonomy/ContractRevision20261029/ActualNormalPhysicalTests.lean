import KnotHolonomy.ContractRevision20261029.ActualNormalChartIntegralTransfer
import KnotHolonomy.ContractRevision20261029.SmoothPartialChartTest
import KnotHolonomy.ContractRevision20261029.NativeNormalPhysicalLp

/-! Actual compact ambient tests in the ORIGINAL full normal chart and
exact physical-measure transport. Axis points are retained in the test;
the original axis nullity is used only in the coordinate integral. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalTests
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeNormalComplementChart
open KnotHolonomy.ContractRevision20261020.NativeNormalChartVolume
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverAlmostEverywhere
open KnotHolonomy.ContractRevision20261020.NativeAxisCurvatureUniqueness
open KnotHolonomy.ContractRevision20261020.NativeRiemannianParameterGram
open KnotHolonomy.ContractRevision20261029.ActualNormalChartSignedThom
open KnotHolonomy.ContractRevision20261029.ActualNormalChartIntegralTransfer
open KnotHolonomy.ContractRevision20261029.SmoothPartialChartTest

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
local instance : MeasurableSpace (Complement G) := borel (Complement G)
local instance : BorelSpace (Complement G) := ⟨rfl⟩

theorem mem_actualNormalComplementChart_target (C : AdaptedNormalChart G)
    (q₀ q : Complement G) :
    q ∈ (actualNormalComplementChart G C q₀).target ↔ q.val ∈ C.chart.target := by
  rw [actualNormalComplementChart, OpenPartialHomeomorph.trans_target]
  change (q ∈ Set.univ ∧ q.val ∈ C.chart.target) ↔ _
  simp only [mem_univ, true_and]

theorem actualNormalChart_compact_pairing_transport
    (nu : ℕ) (hnu : 0 < nu) (D : MetricData G) (hD : ConeNormalForm G nu D)
    (mu : VolumeMeasure G) (hmu : MetricVolumeCondition G D.metric mu)
    (q₀ : Complement G) (s : Completion.Surface d)
    (f : Complement G → ℝ) (h : Model 4 → ℝ)
    (hf : ∀ q, q ∉ (actualNormalComplementChart G (D.normalCharts s) q₀).target → f q = 0)
    (hh : ∀ z, z ∉ (D.normalCharts s).chart.source → h z = 0)
    (heq : ∀ z ∈ (actualNormalComplementChart G (D.normalCharts s) q₀).source,
      actualNormalSurfaceDensity nu (D.surfaceMetrics s) z *
        f (actualNormalComplementChart G (D.normalCharts s) q₀ z) = h z)
    (hi : Integrable h) : Integrable f mu ∧ (∫ q, f q ∂mu) = ∫ z, h z := by
  let e := actualNormalComplementChart G (D.normalCharts s) q₀
  have hz := e.open_source.measurableSet
  have hq := e.open_target.measurableSet
  have hw : IntegrableOn (fun z => actualNormalSurfaceDensity nu (D.surfaceMetrics s) z * f (e z))
      e.source := by
    apply hi.integrableOn.congr
    filter_upwards [ae_restrict_mem hz] with z hzt
    exact (heq z hzt).symm
  have hp := (actualNormalChart_integrable_iff G nu hnu D hD mu hmu q₀ s (fun z => f (e z))).mpr hw
  have hp' : IntegrableOn f e.target mu := by
    apply hp.congr
    filter_upwards [ae_restrict_mem hq] with q hqs
    exact congrArg f (e.right_inv hqs)
  have hh' : ∀ᵐ z ∂volume, z ∉ e.source → h z = 0 := by
    filter_upwards [actualNormalProjection_ne_zero_ae] with z hzn
    intro hn
    apply hh z
    intro hzc
    apply hn
    exact (mem_actualNormalComplementChart_source G (D.normalCharts s) q₀ z).mpr
      ⟨hzc, fun ha => hzn ((normalProjection_eq_zero_iff z).mpr ha)⟩
  refine ⟨hp'.integrable_of_forall_notMem_eq_zero hf, ?_⟩
  calc
    (∫ q, f q ∂mu) = ∫ q in e.target, f (e (e.symm q)) ∂mu := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf]
      apply setIntegral_congr_fun hq
      intro q hqt
      exact (congrArg f (e.right_inv hqt)).symm
    _ = ∫ z in e.source, actualNormalSurfaceDensity nu (D.surfaceMetrics s) z * f (e z) :=
      actualNormalChart_integral G nu hnu D hD mu hmu q₀ s (fun z => f (e z))
    _ = ∫ z in e.source, h z := setIntegral_congr_fun hz heq
    _ = ∫ z, h z := setIntegral_eq_integral_of_ae_compl_eq_zero hh'

def normalAmbientScalarTest (C : AdaptedNormalChart G) (f : Completion.Ambient d → ℝ) : Model 4 → ℝ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact partialChartTest C.chart f

theorem normalAmbientScalarTest_properties (C : AdaptedNormalChart G)
    (f : Completion.Ambient d → ℝ)
    (hf : letI := G.ambientCharts; letI := G.ambientManifold
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ C.chart.target) :
    ContDiff ℝ ∞ (normalAmbientScalarTest G C f) ∧
      HasCompactSupport (normalAmbientScalarTest G C f) ∧
      tsupport (normalAmbientScalarTest G C f) ⊆ C.chart.source := by
  letI := G.ambientCharts; letI := G.ambientManifold
  exact ⟨partialChartTest_contDiff C.chart C.smooth f hf hc hs,
    partialChartTest_hasCompactSupport C.chart f hc hs,
    partialChartTest_tsupport_source C.chart f hc hs⟩

theorem normalAmbientScalarTest_eq (C : AdaptedNormalChart G) (q₀ : Complement G)
    (f : Completion.Ambient d → ℝ) (z : Model 4)
    (hz : z ∈ (actualNormalComplementChart G C q₀).source) :
    normalAmbientScalarTest G C f z = f (actualNormalComplementChart G C q₀ z).val := by
  letI := G.ambientCharts; letI := G.ambientManifold
  rw [actualNormalComplementChart_val G C q₀ z hz]
  exact partialChartTest_eq C.chart f z
    ((mem_actualNormalComplementChart_source G C q₀ z).mp hz).1

theorem normalAmbientScalarTest_fderiv (C : AdaptedNormalChart G) (q₀ : Complement G)
    (f : Completion.Ambient d → ℝ)
    (hf : letI := G.ambientCharts; letI := G.ambientManifold
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f) (z : Model 4)
    (hz : z ∈ (actualNormalComplementChart G C q₀).source) :
    letI := G.ambientCharts; letI := G.ambientManifold
    fderiv ℝ (normalAmbientScalarTest G C f) z =
      (mvfderiv (𝓡 4) (fun q : Complement G => f q.val)
        (actualNormalComplementChart G C q₀ z)).comp
        (actualParameterTangent G (actualNormalComplementChart G C q₀) z) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let e := actualNormalComplementChart G C q₀
  have he : normalAmbientScalarTest G C f =ᶠ[𝓝 z] fun y => f (e y).val := by
    filter_upwards [e.open_source.mem_nhds hz] with y hy
    exact normalAmbientScalarTest_eq G C q₀ f y hy
  rw [he.fderiv_eq]
  apply ContinuousLinearMap.ext
  intro v
  have h := mvfderiv_comp_apply z
    ((hf.comp (actualComplement_inclusion_contMDiff G)).contMDiffAt.mdifferentiableAt (by simp))
    ((actualNormalComplementChart_contMDiffAt G C q₀ z hz).mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
  simp only [mvfderiv_eq_fderiv, actualParameterTangent, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    Function.comp_def, e] at h ⊢
  convert h using 1
  rfl

#print axioms actualNormalChart_compact_pairing_transport
#print axioms normalAmbientScalarTest_properties
#print axioms normalAmbientScalarTest_fderiv
end KnotHolonomy.ContractRevision20261029.ActualNormalPhysicalTests
