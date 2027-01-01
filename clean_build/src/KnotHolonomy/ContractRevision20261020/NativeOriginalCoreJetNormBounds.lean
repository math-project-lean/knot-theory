import KnotHolonomy.ContractRevision20261020.NativeOriginalCoreGlobalJetLinfty

/-! The global Sobolev constants are attached to the exact original jet
Hilbert norm. The finite coordinate projections contract that same norm,
so these bounds are uniform before the original core tensor is chosen. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalCoreJetNormBounds
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeOriginalCoreGlobalJetL4 NativeOriginalCoreGlobalJetLinfty

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
local instance nativeOriginalCoreJetNormBoundsMeasurable : MeasurableSpace
    (ASDGeometry.Complement S.completion) := borel (ASDGeometry.Complement S.completion)

theorem originalCoreJet_L2_le_jet_norm (p k : ℕ) (i : Fin (k+1)) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k,
      eLpNorm (weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) a.val.val i.val) 2 S.measure ≤
      ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k a‖ₑ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro a
  have heq : ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k a i‖ₑ =
      eLpNorm (weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) a.val.val i.val) 2 S.measure :=
    Lp.enorm_toLp (a.val.property.2 i)
  exact heq.symm.le.trans (PiLp.enorm_apply_le _ i)

variable (hS : S.GeometryConditions)

include hS in
theorem originalCoreJet_global_L4_jet_norm_bound (p k j : ℕ) (hj : j < k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ L : ℝ≥0∞, L < ⊤ ∧ ∀ a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k,
      eLpNorm (weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) a.val.val j) 4 S.measure ≤
      L * ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k a‖ₑ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨L,hL,hbound⟩ := originalCoreJet_global_L4_norm_bound S hS p k j hj
  refine ⟨L*2,ENNReal.mul_lt_top hL (by norm_num),?_⟩
  intro a
  have hsum := add_le_add (originalCoreJet_L2_le_jet_norm S p k ⟨j,by omega⟩ a)
    (originalCoreJet_L2_le_jet_norm S p k ⟨j+1,by omega⟩ a)
  exact (hbound a).trans (by
    simpa only [mul_assoc,two_mul] using _root_.mul_le_mul_right hsum L)

include hS in
theorem originalCoreJet_global_Linfty_jet_norm_bound (p k j : ℕ) (hj : j+2 < k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ L : ℝ≥0∞, L < ⊤ ∧ ∀ a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k,
      eLpNorm (weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) a.val.val j) ⊤ S.measure ≤
      L * ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k a‖ₑ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨L,hL,hbound⟩ := originalCoreJet_global_Linfty_norm_bound S hS p k j hj
  refine ⟨L*4,ENNReal.mul_lt_top hL (by norm_num),?_⟩
  intro a
  have hsum := add_le_add (add_le_add (add_le_add
    (originalCoreJet_L2_le_jet_norm S p k ⟨j,by omega⟩ a)
    (originalCoreJet_L2_le_jet_norm S p k ⟨j+1,by omega⟩ a))
    (originalCoreJet_L2_le_jet_norm S p k ⟨j+2,by omega⟩ a))
    (originalCoreJet_L2_le_jet_norm S p k ⟨j+3,by omega⟩ a)
  have hsum' :
      eLpNorm (weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) a.val.val j) 2 S.measure +
      eLpNorm (weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) a.val.val (j+1)) 2 S.measure +
      eLpNorm (weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) a.val.val (j+2)) 2 S.measure +
      eLpNorm (weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) a.val.val (j+3)) 2 S.measure ≤
      4 * ‖ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint p k a‖ₑ := by
    convert hsum using 1 <;> ring
  exact (hbound a).trans (by
    simpa only [mul_assoc] using _root_.mul_le_mul_right hsum' L)

end KnotHolonomy.ContractRevision20261020.NativeOriginalCoreJetNormBounds
