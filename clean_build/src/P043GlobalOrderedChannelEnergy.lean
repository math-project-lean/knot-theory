import P043GlobalChannelEnergy
import P043GlobalCoreEnergySupport


/-! A common all-rank energy field for the unchanged physical channels.
Ranks zero and two later assemble the genuine half-exterior target. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 200000
open Set Function MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOrderedChannelEnergy
open NativeFiniteJets P036OriginalTargetDensity
universe u v
variable (D : OriginalNativeAnalyticChannel.{u,v}) (r : ℕ)
abbrev Core := NativeCompactCore.Core D.atlas
  (fun i=>NativeOrdered D.atlas.dimension r (D.colour i)) (D.ordered r).toNativeLinearTransport


def energy (m : ℕ) (s : Core D r) : D.Base→ℝ :=
  globalJetPairingField D.atlasLaws D.connection D.metric D.reference_smooth D.lc_smooth
    D.actual_first_covariant m D.measure s s


theorem energy_continuous (m : ℕ) (s : Core D r) : Continuous (energy D r m s) :=
  (globalJetPairingField_spec D.atlasLaws D.connection D.metric D.reference_smooth D.lc_smooth
    D.actual_first_covariant m D.measure s s).1


theorem energy_integrable (m : ℕ) (s : Core D r) : Integrable (energy D r m s) D.measure :=
  (globalJetPairingField_spec D.atlasLaws D.connection D.metric D.reference_smooth D.lc_smooth
    D.actual_first_covariant m D.measure s s).2.2.1


theorem energy_read (m : ℕ) (s : Core D r) (i : D.atlas.Chart) (z : D.atlas.Model)
    (hz : z∈D.atlas.domain i) :
    energy D r m s (D.atlas.projection i z)=nativeJetEnergy D.connection D.metric s m i z :=
  (globalJetPairingField_read D.atlasLaws D.connection D.metric D.reference_smooth D.lc_smooth
    D.actual_first_covariant m D.measure s s i z hz).trans
      (nativeJetPairing_self_eq_energy D.connection D.metric s m i z hz)


theorem energy_nonneg (m : ℕ) (s : Core D r) (p : D.Base) : 0≤energy D r m s p := by
  obtain ⟨i,z,hz,rfl⟩ := D.atlas.covers p
  rw [energy_read D r m s i z hz]
  exact Finset.sum_nonneg (fun _ _=>orderedCoefficientEnergy_nonneg _ _)


theorem energy_zero (m : ℕ) (s : Core D r) (K : Set D.Base) (hK : IsCompact K)
    (hs : ∀i z,z∈D.atlas.domain i→D.atlas.projection i z∉K→s.val i z=0)
    (p : D.Base) (hp : p∉K) : energy D r m s p=0 :=
  P043GlobalCoreEnergySupport.global_zero D.connection D.metric D.reference_smooth D.lc_smooth
    s K hK hs D.atlasLaws D.actual_first_covariant D.measure m p hp


theorem source_read (m : ℕ) (s : D.SourceCore) :
    energy D 1 m s=P043ChannelMeasureTransport.sourceEnergy D m s := rfl


theorem target_read (m : ℕ) (s : D.TargetCore) (p : D.Base) :
    P043ChannelMeasureTransport.targetEnergy D m s p=energy D 0 m s.1 p+
      (1/2:ℝ)*energy D 2 m (P043NativeEnergyIntegration.targetTwo D s.2) p := rfl



theorem target_norm_sq_split (m : ℕ) (s : D.TargetCore) :
    ‖D.targetInsertion m s‖^2=(∫p,energy D 0 m s.1 p ∂D.measure)+
      (1/2:ℝ)*(∫p,energy D 2 m (P043NativeEnergyIntegration.targetTwo D s.2) p ∂D.measure) := by
  rw [P043ChannelMeasureTransport.target_norm_sq_integral]
  change (∫p,energy D 0 m s.1 p+(1/2:ℝ)*energy D 2 m
    (P043NativeEnergyIntegration.targetTwo D s.2) p ∂D.measure)=_
  rw [integral_add (energy_integrable D 0 m s.1)
    ((energy_integrable D 2 m (P043NativeEnergyIntegration.targetTwo D s.2)).const_mul (1/2:ℝ)),
    integral_const_mul]

#print axioms energy_read
#print axioms energy_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOrderedChannelEnergy
