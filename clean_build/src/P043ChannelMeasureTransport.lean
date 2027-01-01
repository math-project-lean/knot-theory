import P043NativeEnergyIntegration

/-! Exact finite-energy transport through an actual physical pushforward.
The required pointwise covariant-energy readback is proved by the geometric
copy modules. The existing I13 graphs and the genuine half-exterior target
normalization are kept throughout. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043ChannelMeasureTransport
open NativeFiniteJets NativeSobolevCompletion NativeExteriorJets NativeExteriorCompletion
open NativeTargetJets P036OriginalTargetDensity P043NativeEnergyIntegration

universe u v w a
variable (D : OriginalNativeAnalyticChannel.{u,v}) (m : ℕ)

def sourceEnergy (s : D.SourceCore) : D.Base → ℝ :=
  globalJetPairingField D.atlasLaws D.connection D.metric D.reference_smooth
    D.lc_smooth D.actual_first_covariant m D.measure s s

theorem sourceEnergy_continuous (s : D.SourceCore) : Continuous (sourceEnergy D m s) :=
  (globalJetPairingField_spec D.atlasLaws D.connection D.metric D.reference_smooth
    D.lc_smooth D.actual_first_covariant m D.measure s s).1

theorem sourceEnergy_integrable (s : D.SourceCore) : Integrable (sourceEnergy D m s) D.measure :=
  (globalJetPairingField_spec D.atlasLaws D.connection D.metric D.reference_smooth
    D.lc_smooth D.actual_first_covariant m D.measure s s).2.2.1

theorem sourceEnergy_read (s : D.SourceCore) (i : D.atlas.Chart) (z : D.atlas.Model)
    (hz : z∈D.atlas.domain i) :
    sourceEnergy D m s (D.atlas.projection i z)=nativeJetEnergy D.connection D.metric s m i z := by
  rw [sourceEnergy,globalJetPairingField_read D.atlasLaws D.connection D.metric
    D.reference_smooth D.lc_smooth D.actual_first_covariant m D.measure s s i z hz]
  exact nativeJetPairing_self_eq_energy D.connection D.metric s m i z hz

theorem source_norm_sq_integral (s : D.SourceCore) :
    ‖D.sourceInsertion m s‖^2=∫ p, sourceEnergy D m s p ∂D.measure :=
  P039OriginalChannelDensity.sourceInsertion_norm_sq D m s

def targetEnergy (s : D.TargetCore) : D.Base → ℝ := fun p =>
  globalJetPairingField D.atlasLaws D.connection D.metric D.reference_smooth
    D.lc_smooth D.actual_first_covariant m D.measure s.1 s.1 p +
  (1/2:ℝ) * globalJetPairingField D.atlasLaws D.connection D.metric D.reference_smooth
    D.lc_smooth D.actual_first_covariant m D.measure (targetTwo D s.2) (targetTwo D s.2) p

theorem targetEnergy_continuous (s : D.TargetCore) : Continuous (targetEnergy D m s) :=
  (globalJetPairingField_spec D.atlasLaws D.connection D.metric D.reference_smooth
    D.lc_smooth D.actual_first_covariant m D.measure s.1 s.1).1.add
      ((globalJetPairingField_spec D.atlasLaws D.connection D.metric D.reference_smooth
        D.lc_smooth D.actual_first_covariant m D.measure (targetTwo D s.2) (targetTwo D s.2)).1.const_mul _)

theorem targetEnergy_integrable (s : D.TargetCore) : Integrable (targetEnergy D m s) D.measure :=
  (globalJetPairingField_spec D.atlasLaws D.connection D.metric D.reference_smooth
    D.lc_smooth D.actual_first_covariant m D.measure s.1 s.1).2.2.1.add
      ((globalJetPairingField_spec D.atlasLaws D.connection D.metric D.reference_smooth
        D.lc_smooth D.actual_first_covariant m D.measure (targetTwo D s.2) (targetTwo D s.2)).2.2.1.const_mul _)

theorem target_norm_sq_integral (s : D.TargetCore) :
    ‖D.targetInsertion m s‖^2=∫ p, targetEnergy D m s p ∂D.measure := by
  rw [P043NativeChannelCores.targetInsertion_norm_sq]
  change _ = ∫ p, globalJetPairingField D.atlasLaws D.connection D.metric D.reference_smooth
    D.lc_smooth D.actual_first_covariant m D.measure s.1 s.1 p +
    (1/2:ℝ) * globalJetPairingField D.atlasLaws D.connection D.metric D.reference_smooth
      D.lc_smooth D.actual_first_covariant m D.measure (targetTwo D s.2) (targetTwo D s.2) p ∂D.measure
  rw [integral_add
    (globalJetPairingField_spec D.atlasLaws D.connection D.metric D.reference_smooth
      D.lc_smooth D.actual_first_covariant m D.measure s.1 s.1).2.2.1
    ((globalJetPairingField_spec D.atlasLaws D.connection D.metric D.reference_smooth
      D.lc_smooth D.actual_first_covariant m D.measure (targetTwo D s.2) (targetTwo D s.2)).2.2.1.const_mul _),
    integral_const_mul]
  rfl

variable (Q : OriginalNativeAnalyticChannel.{w,a})

theorem source_norm_transport (pi : D.Base → Q.Base) (hpi : Measurable pi)
    (hmu : Q.measure=Measure.map pi D.measure) (s : D.SourceCore) (t : Q.SourceCore)
    (henergy : ∀ p, sourceEnergy Q m t (pi p)=sourceEnergy D m s p) :
    ‖Q.sourceInsertion m t‖=‖D.sourceInsertion m s‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [source_norm_sq_integral Q m t,source_norm_sq_integral D m s,hmu,
    integral_map_of_stronglyMeasurable hpi (sourceEnergy_continuous Q m t).stronglyMeasurable]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall henergy

theorem target_norm_transport (pi : D.Base → Q.Base) (hpi : Measurable pi)
    (hmu : Q.measure=Measure.map pi D.measure) (s : D.TargetCore) (t : Q.TargetCore)
    (henergy : ∀ p, targetEnergy Q m t (pi p)=targetEnergy D m s p) :
    ‖Q.targetInsertion m t‖=‖D.targetInsertion m s‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [target_norm_sq_integral Q m t,target_norm_sq_integral D m s,hmu,
    integral_map_of_stronglyMeasurable hpi (targetEnergy_continuous Q m t).stronglyMeasurable]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall henergy

#print axioms source_norm_sq_integral
#print axioms target_norm_sq_integral
#print axioms source_norm_transport
#print axioms target_norm_transport
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043ChannelMeasureTransport
