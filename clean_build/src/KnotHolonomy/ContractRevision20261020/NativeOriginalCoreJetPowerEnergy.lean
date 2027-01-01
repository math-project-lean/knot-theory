import KnotHolonomy.ContractRevision20261020.NativeTensorGlobalPowerEnergy
import KnotHolonomy.ContractRevision20261020.NativeOriginalCoreGlobalJetL4

/-! The power-energy inequality for every SAME literal original core
jet. The adjacent native tensor is exactly the next original weighted jet.
All smoothness, cover extension, and measurable-array inputs are discharged
by the original core and its verified single recursive tensor family. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalCoreJetPowerEnergy
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeCovariantCalculus NativeOriginalOrbifoldJetPropagation NativeTensorGlobalPowerEnergy

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeCoreJetPowerMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

include hS in
theorem originalCoreJet_global_power_energy_bound (p k j : ℕ) (hj : j < k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k,
      ∀ m : ℕ,
      (∫⁻ q, ‖weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) a.val.val j q‖ₑ^(4*(m+1)) ∂S.measure) ≤ B *
      (∫⁻ q, ‖weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) a.val.val j q‖ₑ^(2*(m+1)) +
        ENNReal.ofReal (2*(1+(m : ℝ)^2)) *
        ‖weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) a.val.val j q‖ₑ^(2*m) *
        ‖weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) a.val.val (j+1) q‖ₑ^2 ∂S.measure)^2 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨B,hB,hbound⟩ := originalOrbifoldTensor_global_power_energy_bound S hS (tensorRank p j)
  refine ⟨B,hB,?_⟩
  intro a m
  let T := nativeSmoothTensorJet ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
    S.metricData.metric S.nativeAdjoint.val S.nativeAdjoint.property.1
    a.val.val a.val.property.1 j
  have hzero : weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis (fun _ => 1) T.val =
      weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) a.val.val j :=
    nativeSmoothTensorJet_weighted_eq ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
      S.metricData.metric S.nativeAdjoint.val S.nativeAdjoint.property.1
      a.val.val a.val.property.1 (fun _ => 1) j
  have hfirst : weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis (fun _ => 1)
        (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val T.val T.property) =
      weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) a.val.val (j+1) :=
    nativeSmoothTensorJet_weighted_eq ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
      S.metricData.metric S.nativeAdjoint.val S.nativeAdjoint.property.1
      a.val.val a.val.property.1 (fun _ => 1) (j+1)
  have hOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas (tensorRank p j) T.val :=
    originalSmoothTensorJet_orbifold S hS p a.val.val a.val.property.1 a.property j
  have hmT : AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis (fun _ => 1) T.val) S.measure := by
    rw [hzero]
    exact (a.val.property.2 ⟨j,Nat.lt_succ_of_lt hj⟩).aestronglyMeasurable
  have hmDT : AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
      ASDDomains.coefficientBasis (fun _ => 1)
        (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val T.val T.property)) S.measure := by
    rw [hfirst]
    exact (a.val.property.2 ⟨j+1,Nat.succ_lt_succ hj⟩).aestronglyMeasurable
  simpa only [hzero,hfirst] using hbound m T.val T.property hOrb hmT hmDT

end KnotHolonomy.ContractRevision20261020.NativeOriginalCoreJetPowerEnergy
