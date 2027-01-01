import P053N12OriginalChannelCoreInsertions

/-! Integration of actual covariant-energy inequalities in the unchanged
physical measure. Compact-core integrability is the existing I02 theorem.
These lemmas do not replace the required pointwise Leibniz estimates. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 200000
open Set Function MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeEnergyIntegration
open NativeFiniteJets NativeSobolevCompletion NativeExteriorJets NativeExteriorCompletion
open NativeTargetJets P036OriginalTargetDensity
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {A : NativeAtlasData M} (L : NativeAtlasLaws A)
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
  (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hG : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hCov : ActualFirstCovariantArrowLaw B C)
  (m : ℕ) (mu : Measure M) [IsFiniteMeasureOnCompacts mu]
  {q : ℕ} {R : NativeOrderedTensorData A V B q}
local notation "Core" => NativeCompactCore.Core A
  (fun i => NativeOrdered A.dimension q (V i)) R.toNativeLinearTransport
local notation "F" => globalJetPairingField L C g hA hG hCov m mu
local notation "G" => globalFiniteJetPreInner (R:=R) L C g hA hG hCov m mu

theorem ordered_form_bound (s t : Core) (K : ℝ)
    (hpoint : ∀ i z, z∈A.domain i →
      nativeJetEnergy C g t m i z ≤ K * nativeJetEnergy C g s m i z) :
    (G).inner t t ≤ K * (G).inner s s := by
  change (∫ p, F t t p ∂mu) ≤ K * (∫ p, F s s p ∂mu)
  rw [←integral_const_mul]
  apply integral_mono (globalJetPairingField_spec L C g hA hG hCov m mu t t).2.2.1
    ((globalJetPairingField_spec L C g hA hG hCov m mu s s).2.2.1.const_mul K)
  intro p
  obtain ⟨i,z,hz,rfl⟩ := A.covers p
  change F t t (A.projection i z) ≤ K * F s s (A.projection i z)
  rw [globalJetPairingField_read L C g hA hG hCov m mu t t i z hz,
    globalJetPairingField_read L C g hA hG hCov m mu s s i z hz,
    nativeJetPairing_self_eq_energy C g t m i z hz,
    nativeJetPairing_self_eq_energy C g s m i z hz]
  exact hpoint i z hz

section Channel
variable (D : OriginalNativeAnalyticChannel.{u,v})

theorem source_insertion_norm_bound (m : ℕ) (s t : D.SourceCore) (K : ℝ) (hK : 0≤K)
    (hpoint : ∀ i z, z∈D.atlas.domain i →
      nativeJetEnergy D.connection D.metric t m i z ≤
        K^2 * nativeJetEnergy D.connection D.metric s m i z) :
    ‖D.sourceInsertion m t‖ ≤ K * ‖D.sourceInsertion m s‖ := by
  have h := ordered_form_bound D.atlasLaws D.connection D.metric D.reference_smooth
    D.lc_smooth D.actual_first_covariant m D.measure s t (K^2) hpoint
  rw [←P039OriginalChannelDensity.sourceInsertion_norm_sq D m t,
    ←P039OriginalChannelDensity.sourceInsertion_norm_sq D m s] at h
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp
  simpa only [mul_pow] using h

def targetTwo : (ActualNativeCores.selfDualSubmodule D.atlas D.colour D.adjoint
    D.alternating2 D.hodge) →ₗ[ℝ]
    NativeCompactCore.Core D.atlas (fun i=>NativeOrdered D.atlas.dimension 2 (D.colour i))
      (D.ordered 2).toNativeLinearTransport :=
  (alternatingCoreToOrdered D.alternating2 (D.ordered 2)).comp
    (ActualNativeCores.selfDualSubmodule D.atlas D.colour D.adjoint D.alternating2 D.hodge).subtype

theorem target_form_bound (m : ℕ) (s t : D.TargetCore) (K : ℝ)
    (hscalar : ∀ i z, z∈D.atlas.domain i →
      nativeJetEnergy D.connection D.metric t.1 m i z ≤
        K * nativeJetEnergy D.connection D.metric s.1 m i z)
    (htwo : ∀ i z, z∈D.atlas.domain i →
      nativeJetEnergy D.connection D.metric (targetTwo D t.2) m i z ≤
        K * nativeJetEnergy D.connection D.metric (targetTwo D s.2) m i z) :
    (globalExteriorFiniteJetPreInner D.atlasLaws D.connection D.metric
      D.reference_smooth D.lc_smooth D.actual_first_covariant m D.measure
      (D.ordered 0) D.alternating2 (D.ordered 2) D.hodge).inner t t ≤
    K * (globalExteriorFiniteJetPreInner D.atlasLaws D.connection D.metric
      D.reference_smooth D.lc_smooth D.actual_first_covariant m D.measure
      (D.ordered 0) D.alternating2 (D.ordered 2) D.hodge).inner s s := by
  have h0 := ordered_form_bound D.atlasLaws D.connection D.metric D.reference_smooth
    D.lc_smooth D.actual_first_covariant m D.measure s.1 t.1 K hscalar
  have h2 := ordered_form_bound D.atlasLaws D.connection D.metric D.reference_smooth
    D.lc_smooth D.actual_first_covariant m D.measure (targetTwo D s.2) (targetTwo D t.2) K htwo
  change (globalFiniteJetPreInner D.atlasLaws D.connection D.metric D.reference_smooth
    D.lc_smooth D.actual_first_covariant m D.measure).inner t.1 t.1 +
      (1/2:ℝ) * (globalFiniteJetPreInner D.atlasLaws D.connection D.metric D.reference_smooth
        D.lc_smooth D.actual_first_covariant m D.measure).inner (targetTwo D t.2) (targetTwo D t.2) ≤
    K * ((globalFiniteJetPreInner D.atlasLaws D.connection D.metric D.reference_smooth
      D.lc_smooth D.actual_first_covariant m D.measure).inner s.1 s.1 +
        (1/2:ℝ) * (globalFiniteJetPreInner D.atlasLaws D.connection D.metric D.reference_smooth
          D.lc_smooth D.actual_first_covariant m D.measure).inner (targetTwo D s.2) (targetTwo D s.2))
  nlinarith

theorem target_insertion_norm_bound (m : ℕ) (s t : D.TargetCore) (K : ℝ) (hK : 0≤K)
    (hscalar : ∀ i z, z∈D.atlas.domain i →
      nativeJetEnergy D.connection D.metric t.1 m i z ≤
        K^2 * nativeJetEnergy D.connection D.metric s.1 m i z)
    (htwo : ∀ i z, z∈D.atlas.domain i →
      nativeJetEnergy D.connection D.metric (targetTwo D t.2) m i z ≤
        K^2 * nativeJetEnergy D.connection D.metric (targetTwo D s.2) m i z) :
    ‖D.targetInsertion m t‖ ≤ K * ‖D.targetInsertion m s‖ := by
  have h := target_form_bound D m s t (K^2) hscalar htwo
  rw [←P043NativeChannelCores.targetInsertion_norm_sq D m t,
    ←P043NativeChannelCores.targetInsertion_norm_sq D m s] at h
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp
  simpa only [mul_pow] using h
end Channel

#print axioms ordered_form_bound
#print axioms source_insertion_norm_bound
#print axioms target_form_bound
#print axioms target_insertion_norm_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeEnergyIntegration
