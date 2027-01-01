import KnotHolonomy.ContractRevision20261021.OrbifoldTensorGlobalSobolev
import KnotHolonomy.ContractRevision20261020.NativeOriginalOrbifoldJetPropagation
import KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission
import KnotHolonomy.ContractRevision20261021.ASDDomains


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

namespace KnotHolonomy.ContractRevision20261021.CoreGlobalJetL4
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus KnotHolonomy.ContractRevision20261020.NativeOriginalOrbifoldJetPropagation KnotHolonomy.ContractRevision20261021.OrbifoldTensorGlobalSobolev

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeOriginalGlobalJetL4Measurable : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

include hS in
theorem originalCoreJet_global_L4_norm_bound (p k j : ℕ) (hj : j < k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ L : ℝ≥0∞, L < ⊤ ∧ ∀ a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k,
      eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val j) 4 S.measure ≤ L *
      (eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val j) 2 S.measure +
        eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val (j+1)) 2 S.measure) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨L,hL,hbound⟩ := KnotHolonomy.ContractRevision20261021.OrbifoldTensorGlobalSobolev.originalOrbifoldTensor_global_L4_norm_bound S hS (KnotHolonomy.FullContracts20261013.CovariantSobolev.tensorRank p j)
  refine ⟨L,hL,?_⟩
  intro a
  let T := nativeSmoothTensorJet ASDAdjoint.AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    S.metricData.metric S.nativeAdjoint.val S.nativeAdjoint.property.1
    a.val.val a.val.property.1 j
  have hzero : KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) T.val =
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val j :=
    KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission.nativeSmoothTensorJet_weighted_eq ASDAdjoint.AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      S.metricData.metric S.nativeAdjoint.val S.nativeAdjoint.property.1
      a.val.val a.val.property.1 (fun _ => 1) j
  have hfirst : KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
        (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val T.val T.property) =
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val (j+1) :=
    KnotHolonomy.ContractRevision20261021.NativeSmoothCoreWeakAdmission.nativeSmoothTensorJet_weighted_eq ASDAdjoint.AdjointModel KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      S.metricData.metric S.nativeAdjoint.val S.nativeAdjoint.property.1
      a.val.val a.val.property.1 (fun _ => 1) (j+1)
  have hOrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas (KnotHolonomy.FullContracts20261013.CovariantSobolev.tensorRank p j) T.val :=
    originalSmoothTensorJet_orbifold S hS p a.val.val a.val.property.1 a.property j
  have hzeroMeas : AEStronglyMeasurable (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
      S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) T.val) S.measure := by
    rw [hzero]
    exact (a.val.property.2 ⟨j,Nat.lt_succ_of_lt hj⟩).aestronglyMeasurable
  have hfirstMeas : AEStronglyMeasurable (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
      S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
        (nativeCovariantTensor ASDAdjoint.AdjointModel S.metricData.metric
          S.nativeAdjoint.val T.val T.property)) S.measure := by
    rw [hfirst]
    exact (a.val.property.2 ⟨j+1,Nat.succ_lt_succ hj⟩).aestronglyMeasurable
  simpa only [hzero,hfirst] using hbound T.val T.property hOrb hzeroMeas hfirstMeas

include hS in
theorem originalCoreJet_global_memLp_four (p k j : ℕ) (hj : j < k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ a : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k,
      MemLp (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a.val.val j) 4 S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨L,hL,hbound⟩ := KnotHolonomy.ContractRevision20261021.CoreGlobalJetL4.originalCoreJet_global_L4_norm_bound S hS p k j hj
  intro a
  exact (hbound a).trans_lt (ENNReal.mul_lt_top hL (ENNReal.add_lt_top.mpr
    ⟨(a.val.property.2 ⟨j,Nat.lt_succ_of_lt hj⟩).eLpNorm_lt_top,
      (a.val.property.2 ⟨j+1,Nat.succ_lt_succ hj⟩).eLpNorm_lt_top⟩))

#print axioms originalCoreJet_global_L4_norm_bound
#print axioms originalCoreJet_global_memLp_four

end KnotHolonomy.ContractRevision20261021.CoreGlobalJetL4
