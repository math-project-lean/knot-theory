import KnotHolonomy.ContractRevision20261020.NativeOrbifoldTensorGlobalSobolev
import KnotHolonomy.ContractRevision20261020.NativeOriginalOrbifoldJetPropagation

/-! Global L4 for every actual original core jet with one remaining
derivative. The SAME recursively constructed native tensor has the
original orbifold lift, and its two coefficients are literally the
original j and j+1 weighted jets. Constants precede all core tensors. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalCoreGlobalJetL4
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeCovariantCalculus NativeOriginalOrbifoldJetPropagation NativeOrbifoldTensorGlobalSobolev

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeOriginalGlobalJetL4Measurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

include hS in
theorem originalCoreJet_global_L4_norm_bound (p k j : ℕ) (hj : j < k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ L : ℝ≥0∞, L < ⊤ ∧ ∀ a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k,
      eLpNorm (weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) a.val.val j) 4 S.measure ≤ L *
      (eLpNorm (weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) a.val.val j) 2 S.measure +
        eLpNorm (weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) a.val.val (j+1)) 2 S.measure) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨L,hL,hbound⟩ := originalOrbifoldTensor_global_L4_norm_bound S hS (tensorRank p j)
  refine ⟨L,hL,?_⟩
  intro a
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
  have hzeroMeas : AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel
      S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1) T.val) S.measure := by
    rw [hzero]
    exact (a.val.property.2 ⟨j,Nat.lt_succ_of_lt hj⟩).aestronglyMeasurable
  have hfirstMeas : AEStronglyMeasurable (weightedTensor ASDAdjoint.AdjointModel
      S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
        (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val T.val T.property)) S.measure := by
    rw [hfirst]
    exact (a.val.property.2 ⟨j+1,Nat.succ_lt_succ hj⟩).aestronglyMeasurable
  simpa only [hzero,hfirst] using hbound T.val T.property hOrb hzeroMeas hfirstMeas

include hS in
theorem originalCoreJet_global_memLp_four (p k j : ℕ) (hj : j < k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k,
      MemLp (weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) a.val.val j) 4 S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨L,hL,hbound⟩ := originalCoreJet_global_L4_norm_bound S hS p k j hj
  intro a
  exact (hbound a).trans_lt (ENNReal.mul_lt_top hL (ENNReal.add_lt_top.mpr
    ⟨(a.val.property.2 ⟨j,Nat.lt_succ_of_lt hj⟩).eLpNorm_lt_top,
      (a.val.property.2 ⟨j+1,Nat.succ_lt_succ hj⟩).eLpNorm_lt_top⟩))

end KnotHolonomy.ContractRevision20261020.NativeOriginalCoreGlobalJetL4
