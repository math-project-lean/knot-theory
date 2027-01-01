import P043ChannelMeasureTransport


/-! Exact integral bookkeeping for the fixed physical graph norms.
All fields are the actual original global native energy; changing a chart
presentation for a local calculation does not change these norm spaces. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
open Set Function MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalChannelEnergy
open NativeFiniteJets P043ChannelMeasureTransport P043NativeEnergyIntegration P036OriginalTargetDensity
universe u v w
variable (D : OriginalNativeAnalyticChannel.{u,v}) (m : ℕ)

theorem source_nonneg (s : D.SourceCore) (p : D.Base) :
    0≤sourceEnergy D m s p := by
  obtain ⟨i,z,hz,rfl⟩ := D.atlas.covers p
  rw [sourceEnergy_read D m s i z hz]
  exact Finset.sum_nonneg (fun _ _=>orderedCoefficientEnergy_nonneg _ _)

theorem target_read (s : D.TargetCore) (i : D.atlas.Chart) (z : D.atlas.Model)
    (hz : z∈D.atlas.domain i) :
    targetEnergy D m s (D.atlas.projection i z)=
      nativeJetEnergy D.connection D.metric s.1 m i z+
      (1/2:ℝ)*nativeJetEnergy D.connection D.metric (targetTwo D s.2) m i z := by
  unfold targetEnergy
  rw [globalJetPairingField_read D.atlasLaws D.connection D.metric
      D.reference_smooth D.lc_smooth D.actual_first_covariant m D.measure s.1 s.1 i z hz,
    globalJetPairingField_read D.atlasLaws D.connection D.metric
      D.reference_smooth D.lc_smooth D.actual_first_covariant m D.measure
      (targetTwo D s.2) (targetTwo D s.2) i z hz,
    nativeJetPairing_self_eq_energy D.connection D.metric s.1 m i z hz,
    nativeJetPairing_self_eq_energy D.connection D.metric (targetTwo D s.2) m i z hz]

theorem target_nonneg (s : D.TargetCore) (p : D.Base) :
    0≤targetEnergy D m s p := by
  obtain ⟨i,z,hz,rfl⟩ := D.atlas.covers p
  rw [target_read D m s i z hz]
  exact add_nonneg
    (Finset.sum_nonneg (fun _ _=>orderedCoefficientEnergy_nonneg _ _))
    (mul_nonneg (by norm_num)
      (Finset.sum_nonneg (fun _ _=>orderedCoefficientEnergy_nonneg _ _)))

variable {X : Type w} [MeasurableSpace X] (pi : X→D.Base) (mu : Measure X)
  (hpi : Measurable pi) (hmu : D.measure=Measure.map pi mu)

include hpi hmu in
theorem source_pull_integrable (s : D.SourceCore) :
    Integrable (fun p=>sourceEnergy D m s (pi p)) mu := by
  have h := sourceEnergy_integrable D m s
  rw [hmu] at h
  exact (integrable_map_measure (sourceEnergy_continuous D m s).aestronglyMeasurable
    hpi.aemeasurable).mp h

include hpi hmu in
theorem target_pull_integrable (s : D.TargetCore) :
    Integrable (fun p=>targetEnergy D m s (pi p)) mu := by
  have h := targetEnergy_integrable D m s
  rw [hmu] at h
  exact (integrable_map_measure (targetEnergy_continuous D m s).aestronglyMeasurable
    hpi.aemeasurable).mp h

include hpi hmu in
theorem source_norm_sq_pullback (s : D.SourceCore) :
    ‖D.sourceInsertion m s‖^2=∫ p,sourceEnergy D m s (pi p) ∂mu := by
  rw [source_norm_sq_integral D m s,hmu,
    integral_map_of_stronglyMeasurable hpi (sourceEnergy_continuous D m s).stronglyMeasurable]

include hpi hmu in
theorem target_norm_sq_pullback (s : D.TargetCore) :
    ‖D.targetInsertion m s‖^2=∫ p,targetEnergy D m s (pi p) ∂mu := by
  rw [target_norm_sq_integral D m s,hmu,
    integral_map_of_stronglyMeasurable hpi (targetEnergy_continuous D m s).stronglyMeasurable]

include hpi hmu in
theorem source_norm_bound_of_pulled_energy
    (s : D.SourceCore) (e : X→ℝ) (he : Integrable e mu)
    (B N : ℝ) (hB : 0≤B) (hN : 0≤N)
    (hpoint : ∀p,sourceEnergy D m s (pi p)≤B^2*e p)
    (hint : (∫p,e p ∂mu)≤N^2) :
    ‖D.sourceInsertion m s‖≤B*N := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB hN)).mp
  rw [source_norm_sq_pullback D m pi mu hpi hmu s,mul_pow]
  calc
    _ ≤ ∫p,B^2*e p ∂mu :=
      integral_mono (source_pull_integrable D m pi mu hpi hmu s) (he.const_mul _) hpoint
    _ = B^2*(∫p,e p ∂mu) := integral_const_mul _ _
    _ ≤ B^2*N^2 := mul_le_mul_of_nonneg_left hint (sq_nonneg _)

include hpi hmu in
theorem target_norm_bound_of_pulled_energy
    (s : D.TargetCore) (e : X→ℝ) (he : Integrable e mu)
    (B N : ℝ) (hB : 0≤B) (hN : 0≤N)
    (hpoint : ∀p,targetEnergy D m s (pi p)≤B^2*e p)
    (hint : (∫p,e p ∂mu)≤N^2) :
    ‖D.targetInsertion m s‖≤B*N := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB hN)).mp
  rw [target_norm_sq_pullback D m pi mu hpi hmu s,mul_pow]
  calc
    _ ≤ ∫p,B^2*e p ∂mu :=
      integral_mono (target_pull_integrable D m pi mu hpi hmu s) (he.const_mul _) hpoint
    _ = B^2*(∫p,e p ∂mu) := integral_const_mul _ _
    _ ≤ B^2*N^2 := mul_le_mul_of_nonneg_left hint (sq_nonneg _)

#print axioms source_norm_sq_pullback
#print axioms target_norm_sq_pullback
#print axioms source_norm_bound_of_pulled_energy
#print axioms target_norm_bound_of_pulled_energy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalChannelEnergy
