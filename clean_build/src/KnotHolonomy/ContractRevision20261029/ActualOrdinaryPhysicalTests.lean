import KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryChartIntegral
import KnotHolonomy.ContractRevision20261029.SmoothPartialChartTest
import KnotHolonomy.ContractRevision20261029.ScalarThreeFormPairing

/-! Actual compact scalar tests in the original ordinary chart, and
exact physical integral transport for their compactly supported pairings.
Every support and regularity property here is proved from the same test. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryPhysicalTests
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors ASDGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261029.SmoothPartialChartTest
open KnotHolonomy.ContractRevision20261029.ScalarThreeFormPairing
open KnotHolonomy.ContractRevision20261029.ActualOrdinaryChartIntegral

variable {K : Representative} {d : ImmersedDisk K}
  (G : Completion.Geometry d) (g : Metric G) (mu : VolumeMeasure G)
local instance : MeasurableSpace (Complement G) := borel (Complement G)
local instance : BorelSpace (Complement G) := ⟨rfl⟩

theorem actualOrdinaryChart_compact_pairing_transport
    (hmu : MetricVolumeCondition G g mu) (a : Complement G)
    (f : Complement G → ℝ) (h : Model 4 → ℝ)
    (hf : letI := G.ambientCharts
      ∀ q, q ∉ (extChartAt (𝓡 4) a).source → f q = 0)
    (hh : letI := G.ambientCharts
      ∀ z, z ∉ (extChartAt (𝓡 4) a).target → h z = 0)
    (heq : letI := G.ambientCharts
      ∀ z ∈ (extChartAt (𝓡 4) a).target,
        Real.sqrt (chartMetricGram G g a z).det * f ((extChartAt (𝓡 4) a).symm z) = h z)
    (hi : Integrable h) :
    Integrable f mu ∧ (∫ q, f q ∂mu) = ∫ z, h z := by
  letI := G.ambientCharts
  have hz := (isOpen_extChartAt_target (I := 𝓡 4) a).measurableSet
  have hq := (isOpen_extChartAt_source (I := 𝓡 4) a).measurableSet
  have hw : IntegrableOn (fun z => Real.sqrt (chartMetricGram G g a z).det *
      f ((extChartAt (𝓡 4) a).symm z)) (extChartAt (𝓡 4) a).target := by
    apply hi.integrableOn.congr
    filter_upwards [ae_restrict_mem hz] with z hzt
    exact (heq z hzt).symm
  have hp := (actualOrdinaryChart_integrable_iff G g mu hmu a
    (fun z => f ((extChartAt (𝓡 4) a).symm z))).mpr hw
  have hp' : IntegrableOn f (extChartAt (𝓡 4) a).source mu := by
    apply hp.congr
    filter_upwards [ae_restrict_mem hq] with q hqs
    simp only [(extChartAt (𝓡 4) a).left_inv hqs]
  refine ⟨hp'.integrable_of_forall_notMem_eq_zero hf, ?_⟩
  calc
    (∫ q, f q ∂mu) = ∫ q in (extChartAt (𝓡 4) a).source, f q ∂mu :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hf).symm
    _ = ∫ z in (extChartAt (𝓡 4) a).target,
        Real.sqrt (chartMetricGram G g a z).det * f ((extChartAt (𝓡 4) a).symm z) :=
      actualOrdinaryChart_physical_integral G g mu hmu a f
    _ = ∫ z in (extChartAt (𝓡 4) a).target, h z := setIntegral_congr_fun hz heq
    _ = ∫ z, h z := setIntegral_eq_integral_of_forall_compl_eq_zero hh

theorem physicalScalarThreePairing_eq_zero_off_support
    (C : ∀ q : Complement G, TangentSpace (𝓡 4) q [⋀^Fin 3]→L[ℝ] ℝ)
    (f : Complement G → ℝ) (q : Complement G) (hq : q ∉ tsupport f) :
    physicalScalarThreePairing G g C f q = 0 := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have he : f =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hq] with x hx
    exact image_eq_zero_of_notMem_tsupport hx
  have hd : mvfderiv (𝓡 4) f q = 0 := by
    simp only [mvfderiv, he.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]
  simp only [physicalScalarThreePairing, hd, scalarThreeWedge_apply,
    ContinuousLinearMap.zero_apply, zero_mul, sub_self, add_zero, sub_zero, zero_div]

universe u
variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

def actualOrdinaryScalarTest (a : Complement S.completion)
    (f : Complement S.completion → ℝ) : Model 4 → ℝ := by
  letI := S.completion.ambientCharts
  exact partialChartTest (chartAt (Model 4) a).symm f

theorem actualOrdinaryScalarTest_properties
    (a : Complement S.completion) (f : Complement S.completion → ℝ)
    (hf : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f) (hc : HasCompactSupport f)
    (hs : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      tsupport f ⊆ nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) a) :
    ContDiff ℝ ∞ (actualOrdinaryScalarTest S a f) ∧
      HasCompactSupport (actualOrdinaryScalarTest S a f) ∧
      (letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
        tsupport (actualOrdinaryScalarTest S a f) ⊆
          chartDomain (n := 4) AdjointModel (V := Fiber S.bundle) a) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let e := (chartAt (Model 4) a).symm
  have hs' : tsupport f ⊆ e.target := by
    intro q hq
    simpa only [e, OpenPartialHomeomorph.symm_target, extChartAt_source] using (hs hq).1
  have he : ContMDiffOn 𝓘(ℝ,Model 4) (𝓡 4) ∞ e e.source := by
    exact contMDiffOn_chart_symm
  refine ⟨partialChartTest_contDiff e he f hf hc hs',
    partialChartTest_hasCompactSupport e f hc hs', ?_⟩
  intro z hz
  obtain ⟨q,hq,rfl⟩ := partialChartTest_tsupport_subset e f hc hs' hz
  exact nativeTensorChartBase_chart_mem AdjointModel a q (hs hq)

theorem actualOrdinaryScalarTest_eq
    (a : Complement S.completion) (f : Complement S.completion → ℝ)
    (z : Model 4) (hz : letI := S.completion.ambientCharts
      z ∈ (extChartAt (𝓡 4) a).target) :
    letI := S.completion.ambientCharts
    actualOrdinaryScalarTest S a f z = f ((extChartAt (𝓡 4) a).symm z) := by
  letI := S.completion.ambientCharts
  have hz' : z ∈ (chartAt (Model 4) a).symm.source := by
    simpa only [OpenPartialHomeomorph.symm_source, extChartAt_target, modelWithCornersSelf_coe_symm,
      modelWithCornersSelf_coe, preimage_id, range_id, inter_univ] using hz
  exact partialChartTest_eq (chartAt (Model 4) a).symm f z hz'

theorem actualOrdinaryScalarTest_fderiv
    (a : Complement S.completion) (f : Complement S.completion → ℝ)
    (z : Model 4) (hz : letI := S.completion.ambientCharts
      z ∈ (extChartAt (𝓡 4) a).target)
    (hf : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) f ((extChartAt (𝓡 4) a).symm z)) (i : Fin 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    fderiv ℝ (actualOrdinaryScalarTest S a f) z (EuclideanSpace.basisFun (Fin 4) ℝ i) =
      mvfderiv (𝓡 4) f ((extChartAt (𝓡 4) a).symm z) (chartFrame a z i) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have hz' : z ∈ (chartAt (Model 4) a).symm.source := by
    simpa only [OpenPartialHomeomorph.symm_source, extChartAt_target, modelWithCornersSelf_coe_symm,
      modelWithCornersSelf_coe, preimage_id, range_id, inter_univ] using hz
  rw [actualOrdinaryScalarTest, partialChartTest_fderiv (chartAt (Model 4) a).symm f z hz']
  exact nativeScalarChartDerivative a z hz f hf i

#print axioms actualOrdinaryChart_compact_pairing_transport
#print axioms physicalScalarThreePairing_eq_zero_off_support
#print axioms actualOrdinaryScalarTest_properties
#print axioms actualOrdinaryScalarTest_fderiv
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryPhysicalTests
end
