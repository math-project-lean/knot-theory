import KnotHolonomy.ContractRevision20261021.CoreGlobalJetL8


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

namespace KnotHolonomy.ContractRevision20261021.CoreGlobalJetLinfty
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261021.CoreJetPowerEnergy KnotHolonomy.ContractRevision20261021.CoreGlobalJetL8 KnotHolonomy.ContractRevision20261020.NativePowerLpEstimates
open KnotHolonomy.ContractRevision20261020.NativeMoserConstants

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeCoreJetLinftyMeasurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

include hS in
theorem originalCoreJet_global_Linfty_norm_bound (p k j : ℕ) (hj : j+2 < k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ L : ℝ≥0∞, L < ⊤ ∧ ∀ a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k,
      eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val j) ⊤ S.measure ≤ L *
      (eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val j) 2 S.measure +
        eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val (j+1)) 2 S.measure +
        eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val (j+2)) 2 S.measure +
        eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val (j+3)) 2 S.measure) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  have hj0 : j < k := by omega
  have hj1 : j+1 < k := by omega
  have hj2 : (j+1)+1 < k := by omega
  obtain ⟨B,hB,hpower⟩ := KnotHolonomy.ContractRevision20261021.CoreJetPowerEnergy.originalCoreJet_global_power_energy_bound S hS p k j hj0
  obtain ⟨L0,hL0,h0⟩ := KnotHolonomy.ContractRevision20261021.CoreGlobalJetL8.originalCoreJet_global_L8_norm_bound S hS p k j hj1
  obtain ⟨L1,hL1,h1⟩ := KnotHolonomy.ContractRevision20261021.CoreGlobalJetL8.originalCoreJet_global_L8_norm_bound S hS p k (j+1) hj2
  have hM := nativeMoserConstant_lt_top B hB
  have hM2 : (nativeMoserConstant B)^2 < ⊤ := by
    simpa only [pow_two] using ENNReal.mul_lt_top hM hM
  refine ⟨(nativeMoserConstant B)^2 * (1+L0+L1),
    ENNReal.mul_lt_top hM2 (ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨by norm_num,hL0⟩,hL1⟩),?_⟩
  intro a
  let a0 := KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val j
  let a1 := KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val (j+1)
  let a2 := KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val (j+2)
  let a3 := KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val (j+3)
  have h02 : MemLp a0 2 S.measure := a.val.property.2 ⟨j,by omega⟩
  have h12 : MemLp a1 2 S.measure := a.val.property.2 ⟨j+1,by omega⟩
  have h08 : MemLp a0 8 S.measure := KnotHolonomy.ContractRevision20261021.CoreGlobalJetL8.originalCoreJet_global_memLp_eight S hS p k j hj1 a
  have h18 : MemLp a1 8 S.measure := KnotHolonomy.ContractRevision20261021.CoreGlobalJetL8.originalCoreJet_global_memLp_eight S hS p k (j+1) hj2 a
  have htop := nativeLpTop_bound_of_power_energy S.measure a0 a1
    h02.aestronglyMeasurable h12.aestronglyMeasurable h02 h08 h18 B hB (hpower a)
  let Y := eLpNorm a0 2 S.measure + eLpNorm a1 2 S.measure +
    eLpNorm a2 2 S.measure + eLpNorm a3 2 S.measure
  have hy0 : eLpNorm a0 2 S.measure + eLpNorm a1 2 S.measure + eLpNorm a2 2 S.measure ≤ Y :=
    le_self_add
  have hy1 : eLpNorm a1 2 S.measure + eLpNorm a2 2 S.measure + eLpNorm a3 2 S.measure ≤ Y := by
    change eLpNorm a1 2 S.measure + eLpNorm a2 2 S.measure + eLpNorm a3 2 S.measure ≤
      eLpNorm a0 2 S.measure + eLpNorm a1 2 S.measure + eLpNorm a2 2 S.measure + eLpNorm a3 2 S.measure
    simp only [add_assoc]
    exact le_add_self
  have hy00 : eLpNorm a0 2 S.measure ≤ Y :=
    ((show eLpNorm a0 2 S.measure ≤ eLpNorm a0 2 S.measure + eLpNorm a1 2 S.measure from
      le_self_add).trans le_self_add).trans le_self_add
  have h0' : eLpNorm a0 8 S.measure ≤ L0 * Y :=
    (h0 a).trans (_root_.mul_le_mul_right hy0 L0)
  have h1a : eLpNorm a1 8 S.measure ≤ L1 *
      (eLpNorm a1 2 S.measure + eLpNorm a2 2 S.measure + eLpNorm a3 2 S.measure) := by
    simpa only [a1,a2,a3,Nat.add_assoc] using h1 a
  have h1' : eLpNorm a1 8 S.measure ≤ L1 * Y :=
    h1a.trans (_root_.mul_le_mul_right hy1 L1)
  have hs : eLpNorm a0 2 S.measure + eLpNorm a0 8 S.measure + eLpNorm a1 8 S.measure ≤
      (1+L0+L1) * Y := by
    calc
      _ ≤ Y+L0*Y+L1*Y := add_le_add (add_le_add hy00 h0') h1'
      _ = _ := by rw [add_mul,add_mul,one_mul]
  exact htop.trans (by
    simpa only [mul_assoc] using _root_.mul_le_mul_right hs ((nativeMoserConstant B)^2))

include hS in
theorem originalCoreJet_global_memLp_top (p k j : ℕ) (hj : j+2 < k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k,
      MemLp (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val j) ⊤ S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨L,hL,hbound⟩ := KnotHolonomy.ContractRevision20261021.CoreGlobalJetLinfty.originalCoreJet_global_Linfty_norm_bound S hS p k j hj
  intro a
  exact (hbound a).trans_lt (ENNReal.mul_lt_top hL (ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨(a.val.property.2 ⟨j,by omega⟩).eLpNorm_lt_top,
        (a.val.property.2 ⟨j+1,by omega⟩).eLpNorm_lt_top⟩,
        (a.val.property.2 ⟨j+2,by omega⟩).eLpNorm_lt_top⟩,
        (a.val.property.2 ⟨j+3,by omega⟩).eLpNorm_lt_top⟩))

#print axioms originalCoreJet_global_Linfty_norm_bound
#print axioms originalCoreJet_global_memLp_top

end KnotHolonomy.ContractRevision20261021.CoreGlobalJetLinfty
