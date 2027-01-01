import KnotHolonomy.ContractRevision20261021.CoreGlobalJetLinfty
import KnotHolonomy.ContractRevision20261021.GlobalJetL4Completion

/-! E21 SOURCE CANDIDATE. Quantitative global Linfinity bounds transfer along
one SAME whole-jet E21 core sequence to each original completed E21 jet.
The physical canonical representative is the E21 witness; all vector
coefficient norms use the Borel tangent-and-bundle coordinates. The generic
varying-bound Lp limit theorem is reused without old/new vector Lp equality.
No bound, Realizes, Fredholm or index conclusion is added to Raw inputs.
This module needs its own SOURCE and fresh all-owned audit before adoption. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261021.GlobalJetLinftyCompletion
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.CoreGlobalJetLinfty
open KnotHolonomy.ContractRevision20261021.CoreApproximation
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalWeakFamily
open KnotHolonomy.ContractRevision20261020.NativeLpVaryingBoundLimit

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeOriginalGlobalJetLinftyCompletionMeasurable : MeasurableSpace
    (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)

include hS in
theorem originalSobolevJet_global_Linfty_norm_bound (p k j : ℕ) (hj : j+2 < k) :
    ∃ L : ℝ≥0∞, L < ⊤ ∧ ∀ u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k,
      eLpNorm (u.val ⟨j,by omega⟩ : ASDGeometry.Complement S.completion → _)
        ⊤ S.measure ≤ L *
      (eLpNorm (u.val ⟨j,by omega⟩ : ASDGeometry.Complement S.completion → _)
          2 S.measure +
        eLpNorm (u.val ⟨j+1,by omega⟩ : ASDGeometry.Complement S.completion → _)
          2 S.measure +
        eLpNorm (u.val ⟨j+2,by omega⟩ : ASDGeometry.Complement S.completion → _)
          2 S.measure +
        eLpNorm (u.val ⟨j+3,by omega⟩ : ASDGeometry.Complement S.completion → _)
          2 S.measure) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨L,hL,hbound⟩ := originalCoreJet_global_Linfty_norm_bound S hS p k j hj
  refine ⟨L,hL,?_⟩
  intro u
  obtain ⟨a,hconv⟩ := KnotHolonomy.ContractRevision20261021.CoreApproximation.sobolev_core_sequence S p k u
  let ja : Fin (k+1) := ⟨j,by omega⟩
  let jb : Fin (k+1) := ⟨j+1,by omega⟩
  let jc : Fin (k+1) := ⟨j+2,by omega⟩
  let jd : Fin (k+1) := ⟨j+3,by omega⟩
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
  exact nativeLp_bound_of_tendstoInMeasure S.measure ⊤
    (fun N => KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) (a N).val.val j)
    (u.val ja : ASDGeometry.Complement S.completion → _)
    (fun N => ((a N).val.property.2 ja).aestronglyMeasurable)
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hzero)
    (fun N => L *
      (eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) (a N).val.val j) 2 S.measure +
        eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) (a N).val.val (j+1)) 2 S.measure +
        eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) (a N).val.val (j+2)) 2 S.measure +
        eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) (a N).val.val (j+3)) 2 S.measure))
    (L * (eLpNorm (u.val ja : ASDGeometry.Complement S.completion → _) 2 S.measure +
      eLpNorm (u.val jb : ASDGeometry.Complement S.completion → _) 2 S.measure +
      eLpNorm (u.val jc : ASDGeometry.Complement S.completion → _) 2 S.measure +
      eLpNorm (u.val jd : ASDGeometry.Complement S.completion → _) 2 S.measure))
    (ENNReal.Tendsto.const_mul ((((hnorm ja).add (hnorm jb)).add (hnorm jc)).add (hnorm jd))
      (Or.inr hL.ne))
    (fun N => hbound (a N))

include hS in
theorem originalSobolevJet_global_Linfty_jet_norm_bound (p k j : ℕ) (hj : j+2 < k) :
    ∃ L : ℝ≥0∞, L < ⊤ ∧ ∀ u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k,
      eLpNorm (u.val ⟨j,by omega⟩ : ASDGeometry.Complement S.completion → _)
        ⊤ S.measure ≤ L * ‖u.val‖ₑ := by
  obtain ⟨L,hL,hbound⟩ := originalSobolevJet_global_Linfty_norm_bound S hS p k j hj
  refine ⟨L*4,ENNReal.mul_lt_top hL (by norm_num),?_⟩
  intro u
  have hcoord (i : Fin (k+1)) :
      eLpNorm (u.val i : ASDGeometry.Complement S.completion → _) 2 S.measure ≤ ‖u.val‖ₑ := by
    simpa only [Lp.enorm_def] using PiLp.enorm_apply_le u.val i
  have hsum := add_le_add (add_le_add (add_le_add
    (hcoord ⟨j,by omega⟩) (hcoord ⟨j+1,by omega⟩))
      (hcoord ⟨j+2,by omega⟩)) (hcoord ⟨j+3,by omega⟩)
  have hsum' :
      eLpNorm (u.val ⟨j,by omega⟩ : ASDGeometry.Complement S.completion → _) 2 S.measure +
        eLpNorm (u.val ⟨j+1,by omega⟩ : ASDGeometry.Complement S.completion → _) 2 S.measure +
        eLpNorm (u.val ⟨j+2,by omega⟩ : ASDGeometry.Complement S.completion → _) 2 S.measure +
        eLpNorm (u.val ⟨j+3,by omega⟩ : ASDGeometry.Complement S.completion → _) 2 S.measure ≤
      4*‖u.val‖ₑ := by
    convert hsum using 1 <;> ring
  exact (hbound u).trans (by
    simpa only [mul_assoc] using _root_.mul_le_mul_right hsum' L)

include hS in
theorem originalSobolev_canonical_global_Linfty_norm_bound (p k j : ℕ) (hj : j+2 < k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ L : ℝ≥0∞, L < ⊤ ∧ ∀ u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k,
      let W := originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume p k u
      eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) (W.val ⟨j,by omega⟩)) ⊤ S.measure ≤ L * ‖u.val‖ₑ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨L,hL,hbound⟩ := originalSobolevJet_global_Linfty_jet_norm_bound S hS p k j hj
  refine ⟨L,hL,?_⟩
  intro u
  dsimp only
  simpa only [originalSobolev_canonicalWeakWitness_weighted] using hbound u

include hS in
theorem originalSobolev_canonical_global_memLp_top (p k j : ℕ) (hj : j+2 < k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k,
      let W := originalSobolev_canonicalWeakWitness S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume p k u
      MemLp (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) (W.val ⟨j,by omega⟩)) ⊤ S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨L,hL,hbound⟩ := originalSobolev_canonical_global_Linfty_norm_bound S hS p k j hj
  intro u
  exact (hbound u).trans_lt (ENNReal.mul_lt_top hL (by finiteness))

#print axioms originalSobolevJet_global_Linfty_norm_bound
#print axioms originalSobolevJet_global_Linfty_jet_norm_bound
#print axioms originalSobolev_canonical_global_Linfty_norm_bound
#print axioms originalSobolev_canonical_global_memLp_top

end KnotHolonomy.ContractRevision20261021.GlobalJetLinftyCompletion
