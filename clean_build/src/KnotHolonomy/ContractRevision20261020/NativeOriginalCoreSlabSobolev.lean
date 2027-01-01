import KnotHolonomy.ContractRevision20261020.NativeOrdinarySlabPatch
import KnotHolonomy.ContractRevision20261020.NativeOriginalCoreFirstTensor
import KnotHolonomy.ContractRevision20261020.NativeNormalSlabPatch
import KnotHolonomy.ContractRevision20261020.NativeCompactSlabGluing

/-! A finite cover of the literal compact ambient slab, including its
removed surface, supplies an unconditional uniform original-core energy
estimate for each fixed slab. Constants are chosen before every core
tensor. The first tensor is exactly the original first jet. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal BigOperators
namespace KnotHolonomy.ContractRevision20261020.NativeOriginalCoreSlabSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeCovariantCalculus NativeTimeSlabCover NativeNormalSlabPatch NativeCompactSlabGluing
open NativeFirstJetCurvature NativeOriginalCoreFirstTensor NativeOriginalCanonicalJetConvergence
open PositiveWeightSupply

universe u
variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d ν omega) (hS : S.GeometryConditions)
local instance nativeOriginalCoreSlabMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

include hS in
theorem originalCore_slab_energy_bound (n : ℕ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ a : ASDClosedGraph.ConnectionCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint S.order,
        (∫⁻ x in actualTimeSlab S.completion n,
          ‖ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric a.val.val x‖ₑ^4
            ∂S.measure) ≤ C *
          (∫⁻ x in actualExpandedTimeSlab S.completion n,
            ‖ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric a.val.val x‖ₑ^2 +
            ‖ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
              (actualFirstJetTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
                ASDDomains.coefficientBasis a.val.val) x‖ₑ^2 ∂S.measure)^2 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  classical
  apply actualTimeSlab_uniform_integral_bound S.completion S.measure n
  intro p hp
  by_cases hsurface : p ∈ range (Completion.surfaceMap d)
  · obtain ⟨s,rfl⟩ := hsurface
    obtain ⟨V,L,hV,hpV,hL,hbound⟩ := originalOrbifoldCore_normal_slab_patch
      S hS s 1 (S.order-1) n hp
    refine ⟨V,L,hV,hpV,hL,?_⟩
    intro a
    rw [nativeActualFirstJetTensor_eq_covariant ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis a.val.val a.val.property.1]
    exact hbound a
  · let q : ASDGeometry.Complement S.completion := ⟨p,hsurface⟩
    obtain ⟨V,L,hV,hqV,hL,hbound⟩ := nativeAdjointTensor_ordinary_slab_patch
      S.completion S.metricData.metric S.measure S.bundle S.adjoint ASDDomains.coefficientBasis
      hS.volume S.nativeAdjoint.val S.nativeAdjoint.property.1 q 1 n hp
    refine ⟨V,L,hV,hqV,hL,?_⟩
    intro a
    have hwa := (originalCore_zero_coefficient_memLp S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint S.order a).aestronglyMeasurable
    have hwd := (originalCore_actualCovariantTensor_memLp S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint S.order
        (le_trans (by decide : 2 ≤ 4) hS.order_admissible) a).aestronglyMeasurable
    rw [nativeActualFirstJetTensor_eq_covariant ASDAdjoint.AdjointModel S.metricData.metric
      S.nativeAdjoint.val ASDDomains.coefficientBasis a.val.val a.val.property.1]
    exact hbound a.val.val a.val.property.1 hwa hwd

end KnotHolonomy.ContractRevision20261020.NativeOriginalCoreSlabSobolev
