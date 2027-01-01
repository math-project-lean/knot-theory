import KnotHolonomy.ContractRevision20261021.CoreJetPowerEnergy
import KnotHolonomy.ContractRevision20261020.NativePowerLpEstimates


/-!
E21 UNVERIFIED DRAFT. The same physical native tensor and its full covariant
jet family are used. All global vector coefficient norms and core carriers
are the E21 Borel versions. Only pointwise scalar bounds are reused across
the old/new representation boundary. No new Raw assumption, old/new MemLp
equivalence, boundedness conclusion as input, or index conclusion is added.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.CoreGlobalJetL8
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261021.CoreGlobalJetL4 KnotHolonomy.ContractRevision20261021.CoreJetPowerEnergy KnotHolonomy.ContractRevision20261020.NativePowerLpEstimates

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeCoreJetL8Measurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

include hS in
theorem originalCoreJet_global_L8_norm_bound (p k j : ℕ) (hj : j+1 < k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ L : ℝ≥0∞, L < ⊤ ∧ ∀ a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k,
      eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val j) 8 S.measure ≤ L *
      (eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val j) 2 S.measure +
        eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val (j+1)) 2 S.measure +
        eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val (j+2)) 2 S.measure) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hj0 : j < k := by omega
  obtain ⟨B,hB,hpower⟩ := KnotHolonomy.ContractRevision20261021.CoreJetPowerEnergy.originalCoreJet_global_power_energy_bound S hS p k j hj0
  obtain ⟨L0,hL0,h0⟩ := KnotHolonomy.ContractRevision20261021.CoreGlobalJetL4.originalCoreJet_global_L4_norm_bound S hS p k j hj0
  obtain ⟨L1,hL1,h1⟩ := KnotHolonomy.ContractRevision20261021.CoreGlobalJetL4.originalCoreJet_global_L4_norm_bound S hS p k (j+1) hj
  refine ⟨nativeLpEightConstant B * (L0+L1),
    ENNReal.mul_lt_top (nativeLpEightConstant_lt_top B hB) (ENNReal.add_lt_top.mpr ⟨hL0,hL1⟩),?_⟩
  intro a
  let a0 := KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val j
  let a1 := KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val (j+1)
  let a2 := KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val (j+2)
  have h02 : MemLp a0 2 S.measure := a.val.property.2 ⟨j,by omega⟩
  have h12 : MemLp a1 2 S.measure := a.val.property.2 ⟨j+1,by omega⟩
  have h04 : MemLp a0 4 S.measure := KnotHolonomy.ContractRevision20261021.CoreGlobalJetL4.originalCoreJet_global_memLp_four S hS p k j hj0 a
  have h14 : MemLp a1 4 S.measure := KnotHolonomy.ContractRevision20261021.CoreGlobalJetL4.originalCoreJet_global_memLp_four S hS p k (j+1) hj a
  have h8 := nativeLpEight_bound_of_power_energy S.measure a0 a1
    h02.aestronglyMeasurable h12.aestronglyMeasurable h04 h14 B (hpower a)
  let Y := eLpNorm a0 2 S.measure + eLpNorm a1 2 S.measure + eLpNorm a2 2 S.measure
  have hy0 : eLpNorm a0 2 S.measure + eLpNorm a1 2 S.measure ≤ Y := le_self_add
  have hy1 : eLpNorm a1 2 S.measure + eLpNorm a2 2 S.measure ≤ Y := by
    change eLpNorm a1 2 S.measure + eLpNorm a2 2 S.measure ≤
      eLpNorm a0 2 S.measure + eLpNorm a1 2 S.measure + eLpNorm a2 2 S.measure
    rw [add_assoc]
    exact le_add_self
  have h0' : eLpNorm a0 4 S.measure ≤ L0 * Y :=
    (h0 a).trans (_root_.mul_le_mul_right hy0 L0)
  have h1a : eLpNorm a1 4 S.measure ≤ L1 *
      (eLpNorm a1 2 S.measure + eLpNorm a2 2 S.measure) := by
    simpa only [a1,a2,Nat.add_assoc] using h1 a
  have h1' : eLpNorm a1 4 S.measure ≤ L1 * Y :=
    h1a.trans (_root_.mul_le_mul_right hy1 L1)
  have hs : eLpNorm a0 4 S.measure + eLpNorm a1 4 S.measure ≤ (L0+L1) * Y := by
    rw [add_mul]
    exact add_le_add h0' h1'
  exact h8.trans (by
    simpa only [mul_assoc] using _root_.mul_le_mul_right hs (nativeLpEightConstant B))

include hS in
theorem originalCoreJet_global_memLp_eight (p k j : ℕ) (hj : j+1 < k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k,
      MemLp (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val j) 8 S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨L,hL,hbound⟩ := KnotHolonomy.ContractRevision20261021.CoreGlobalJetL8.originalCoreJet_global_L8_norm_bound S hS p k j hj
  intro a
  exact (hbound a).trans_lt (ENNReal.mul_lt_top hL (ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨(a.val.property.2 ⟨j,by omega⟩).eLpNorm_lt_top,
      (a.val.property.2 ⟨j+1,by omega⟩).eLpNorm_lt_top⟩,
      (a.val.property.2 ⟨j+2,by omega⟩).eLpNorm_lt_top⟩))

#print axioms originalCoreJet_global_L8_norm_bound
#print axioms originalCoreJet_global_memLp_eight

end KnotHolonomy.ContractRevision20261021.CoreGlobalJetL8
