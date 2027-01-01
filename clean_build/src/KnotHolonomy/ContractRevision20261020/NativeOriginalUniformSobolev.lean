import KnotHolonomy.ContractRevision20261020.NativeUniformTailSobolev
import KnotHolonomy.ContractRevision20261020.NativeOriginalCoreSlabSobolev

/-! The actual original geometry now supplies the previously explicit
uniform slab premise. The finite middle constants and the single actual
tail constant give a global original-core H1-to-L4 estimate. The accepted
original two-jet closure transfers it to the SAME completed physical
representative, with no extra geometric or analytic input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalUniformSobolev
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeCovariantCalculus NativeTimeSlabCover NativeUniformTailSobolev NativeCompactSlabGluing
open NativeOriginalCoreSlabSobolev NativeFirstJetCurvature NativeOriginalCoreFirstTensor
open NativeOriginalCanonicalJetConvergence NativeOriginalSlabSobolev NativeGlobalSobolevNormBound
open NativeOriginalSolutionCurvature

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeOriginalUniformMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

include hS in
theorem originalCore_uniform_slab_energy_bound :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (a : ASDClosedGraph.ConnectionCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint S.order) (n : ℕ),
        (∫⁻ x in actualTimeSlab S.completion n,
          ‖ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric a.val.val x‖ₑ ^ (4 : ℕ)
            ∂S.measure) ≤ C *
          (∫⁻ x in actualExpandedTimeSlab S.completion n,
            (‖ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric a.val.val x‖ₑ ^ (2 : ℕ) +
            ‖ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
              (actualFirstJetTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
                ASDDomains.coefficientBasis a.val.val) x‖ₑ ^ (2 : ℕ)) ∂S.measure) ^ (2 : ℕ) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨C0,hC0,h0⟩ := originalCore_slab_energy_bound S hS 0
  obtain ⟨C1,hC1,h1⟩ := originalCore_slab_energy_bound S hS 1
  obtain ⟨Ct,hCt,ht⟩ := nativeActualTail_slab_energy_uniform S hS
  let Core := ASDClosedGraph.ConnectionCore S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference S.nativeAdjoint S.order
  let lhs (n : ℕ) (a : Core) : ℝ≥0∞ := ∫⁻ x in actualTimeSlab S.completion n,
    ‖ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric a.val.val x‖ₑ ^ (4 : ℕ)
      ∂S.measure
  let energy (n : ℕ) (a : Core) : ℝ≥0∞ := ∫⁻ x in actualExpandedTimeSlab S.completion n,
    (‖ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric a.val.val x‖ₑ ^ (2 : ℕ) +
    ‖ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (actualFirstJetTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis a.val.val) x‖ₑ ^ (2 : ℕ)) ∂S.measure
  have htail : ∀ n, 2 ≤ n → ∀ a : Core, lhs n a ≤ Ct * (energy n a) ^ (2 : ℕ) := by
    intro n hn a
    dsimp only [lhs,energy]
    rw [nativeActualFirstJetTensor_eq_covariant ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis a.val.val a.val.property.1]
    exact ht 1 a.val.val a.val.property.1 n hn
  obtain ⟨C,hC,hbound⟩ := nativeUniformSlabConstant_of_initial_and_tail lhs energy C0 C1 Ct
    hC0 hC1 hCt h0 h1 htail
  exact ⟨C,hC,fun a n => hbound n a⟩

include hS in
/-- The constant is independent of the original core element. Its two
terms are literally the original zero and first native tensor norms. -/
theorem originalCore_global_L4_norm_bound :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ L : ℝ≥0∞, L < ⊤ ∧
      ∀ a : ASDClosedGraph.ConnectionCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint S.order,
        eLpNorm (ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric a.val.val) 4 S.measure ≤
          L * (eLpNorm (ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric a.val.val)
            2 S.measure +
            eLpNorm (ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
              (actualFirstJetTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
                ASDDomains.coefficientBasis a.val.val)) 2 S.measure) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨C,hC,hbound⟩ := originalCore_uniform_slab_energy_bound S hS
  refine ⟨1+C+4,nativeGlobalSobolevConstant_lt_top C 4 hC (by norm_num),?_⟩
  intro a
  exact nativeActualL4_norm_bound_of_slab_energy S.completion S.measure _ _
    (originalCore_zero_coefficient_memLp S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order a).aestronglyMeasurable
    (originalCore_first_coefficient_memLp S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order
      (le_trans (by decide : 2 ≤ 4) hS.order_admissible) a).aestronglyMeasurable C (hbound a)

include hS in
/-- Global L4 for the SAME original completed physical representative,
using only the unchanged original GeometryConditions. -/
theorem originalPhysicalRepresentative_global_L4 :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ u : ASDClosedGraph.OriginalConfiguration S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order,
      MemLp (ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (originalPhysicalRepresentative S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint S.order u)) 4 S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨C,hC,hbound⟩ := originalCore_uniform_slab_energy_bound S hS
  exact originalPhysicalRepresentative_global_L4_of_actual_slab_estimate
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference S.nativeAdjoint S.order
    hS.volume (le_trans (by decide : 2 ≤ 4) hS.order_admissible) C hC hbound

end KnotHolonomy.ContractRevision20261020.NativeOriginalUniformSobolev
