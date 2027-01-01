import KnotHolonomy.ContractRevision20261021.CoreGlobalJetL4
import KnotHolonomy.ContractRevision20261021.CoreApproximation
import KnotHolonomy.ContractRevision20261021.CoreGraphSequence
import KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily

/-! SOURCE CANDIDATE. Quantitative global L4 bounds pass to every SAME E21 completion
jet. The bound uses its two adjacent E21 L2 classes and an actual whole-jet
core sequence. The canonical physical family is the same proved E21 witness.
No old preferred-frame vector measurability or old/new vector Lp equality is
used. The imported varying-bound limit theorem is generic in its function
space and measure. Exact new core L4 estimates must be proved separately. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.GlobalJetL4Completion
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.CoreGlobalJetL4
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily
open KnotHolonomy.ContractRevision20261020.NativeLpVaryingBoundLimit

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeOriginalGlobalJetL4CompletionMeasurable : MeasurableSpace
    (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)

include hS in
theorem originalSobolevJet_global_L4_norm_bound (p k j : ℕ) (hj : j < k) :
    ∃ L : ℝ≥0∞, L < ⊤ ∧ ∀ u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k,
      eLpNorm (u.val ⟨j,Nat.lt_succ_of_lt hj⟩ : ASDGeometry.Complement S.completion → _)
        4 S.measure ≤ L *
      (eLpNorm (u.val ⟨j,Nat.lt_succ_of_lt hj⟩ : ASDGeometry.Complement S.completion → _)
        2 S.measure +
        eLpNorm (u.val ⟨j+1,Nat.succ_lt_succ hj⟩ : ASDGeometry.Complement S.completion → _)
          2 S.measure) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨L,hL,hbound⟩ := originalCoreJet_global_L4_norm_bound S hS p k j hj
  refine ⟨L,hL,?_⟩
  intro u
  obtain ⟨a,hconv⟩ := KnotHolonomy.ContractRevision20261021.CoreApproximation.sobolev_core_sequence S p k u
  let ja : Fin (k+1) := ⟨j,Nat.lt_succ_of_lt hj⟩
  let jb : Fin (k+1) := ⟨j+1,Nat.succ_lt_succ hj⟩
  have hnorm (i : Fin (k+1)) : Tendsto (fun N =>
      eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) (a N).val.val i.val) 2 S.measure)
      atTop (𝓝 (eLpNorm (u.val i : ASDGeometry.Complement S.completion → _) 2 S.measure)) := by
    have hc := ((PiLp.continuous_apply 2 _ i).tendsto u.val).comp hconv
    have hn : Tendsto (fun N => ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k (a N) i‖ₑ)
        atTop (𝓝 ‖u.val i‖ₑ) := by
      simpa only [Function.comp_def,ofReal_norm] using
        (ENNReal.continuous_ofReal.tendsto ‖u.val i‖).comp hc.norm
    have heq (N : ℕ) : ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k (a N) i‖ₑ =
        eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) (a N).val.val i.val) 2 S.measure :=
      Lp.enorm_toLp ((a N).val.property.2 i)
    simpa only [heq,Lp.enorm_def] using hn
  have hzero := originalCoreJet_coefficient_tendsto S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint p k a u.val hconv ja
  exact nativeLp_bound_of_tendstoInMeasure S.measure 4
    (fun N => KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) (a N).val.val j)
    (u.val ja : ASDGeometry.Complement S.completion → _)
    (fun N => ((a N).val.property.2 ja).aestronglyMeasurable)
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hzero)
    (fun N => L *
      (eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) (a N).val.val j) 2 S.measure +
        eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) (a N).val.val (j+1)) 2 S.measure))
    (L * (eLpNorm (u.val ja : ASDGeometry.Complement S.completion → _) 2 S.measure +
      eLpNorm (u.val jb : ASDGeometry.Complement S.completion → _) 2 S.measure))
    (ENNReal.Tendsto.const_mul ((hnorm ja).add (hnorm jb)) (Or.inr hL.ne))
    (fun N => hbound (a N))

include hS in
theorem originalSobolev_canonical_global_L4_norm_bound (p k j : ℕ) (hj : j < k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ L : ℝ≥0∞, L < ⊤ ∧ ∀ u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k,
      let W := originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume p k u
      eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) (W.val ⟨j,Nat.lt_succ_of_lt hj⟩)) 4 S.measure ≤ L *
      (eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) (W.val ⟨j,Nat.lt_succ_of_lt hj⟩)) 2 S.measure +
        eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun _ => 1) (W.val ⟨j+1,Nat.succ_lt_succ hj⟩)) 2 S.measure) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨L,hL,hbound⟩ := originalSobolevJet_global_L4_norm_bound S hS p k j hj
  refine ⟨L,hL,?_⟩
  intro u
  dsimp only
  simpa only [originalSobolev_canonicalWeakWitness_weighted] using hbound u

include hS in
theorem originalSobolev_canonical_global_memLp_four (p k j : ℕ) (hj : j < k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k,
      let W := originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume p k u
      MemLp (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) (W.val ⟨j,Nat.lt_succ_of_lt hj⟩)) 4 S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨L,hL,hbound⟩ := originalSobolevJet_global_L4_norm_bound S hS p k j hj
  intro u
  dsimp only
  rw [originalSobolev_canonicalWeakWitness_weighted]
  exact (hbound u).trans_lt (ENNReal.mul_lt_top hL (ENNReal.add_lt_top.mpr
    ⟨Lp.eLpNorm_lt_top (u.val ⟨j,Nat.lt_succ_of_lt hj⟩),
      Lp.eLpNorm_lt_top (u.val ⟨j+1,Nat.succ_lt_succ hj⟩)⟩))

#print axioms originalSobolevJet_global_L4_norm_bound
#print axioms originalSobolev_canonical_global_L4_norm_bound
#print axioms originalSobolev_canonical_global_memLp_four

end KnotHolonomy.ContractRevision20261021.GlobalJetL4Completion
