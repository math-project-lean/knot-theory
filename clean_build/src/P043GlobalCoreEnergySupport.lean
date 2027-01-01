import P043NativeEnergyIntegration

/-! The actual scalar finite-jet energy vanishes off any genuine common
compact support of the original core fields. The same compact set works
for every derivative order; no higher-jet support is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option maxHeartbeats 160000
open Set Function MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCoreEnergySupport
open NativeFiniteJets
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {V : A.Chart→Type v}
  [∀i,NormedAddCommGroup (V i)] [∀i,InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V} {q : ℕ} {R : NativeOrderedTensorData A V B q}
  (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  (hA : ∀i,ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hG : ∀i,ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (s : NativeCompactCore.Core A (fun i=>NativeOrdered A.dimension q (V i)) R.toNativeLinearTransport)
  (K : Set M) (hK : IsCompact K)
  (hs : ∀i z,z∈A.domain i→A.projection i z∉K→s.val i z=0)

include hA hG hK hs

theorem tensor_zero (m : ℕ) (i : A.Chart) (z : A.Model)
    (hz : z∈A.domain i) (hnot : A.projection i z∉K) :
    orderedCovariantTensorJet C s m i z=0 := by
  apply ContinuousMultilinearMap.ext
  intro v
  rw [orderedCovariantTensorJet_eq_raw C s hA hG m i z hz v]
  exact orderedCovariantJetReadout_preserves_support C s K hK hs m i z hz hnot v

theorem energy_zero (m : ℕ) (i : A.Chart) (z : A.Model)
    (hz : z∈A.domain i) (hnot : A.projection i z∉K) :
    nativeJetEnergy C g s m i z=0 := by
  unfold nativeJetEnergy
  apply Finset.sum_eq_zero
  intro k hk
  rw [tensor_zero C hA hG s K hK hs k i z hz hnot,orderedCoefficientEnergy_zero]

variable [MeasurableSpace M] [BorelSpace M]
  (L : NativeAtlasLaws A) (hCov : ActualFirstCovariantArrowLaw B C)
  (mu : Measure M) [IsFiniteMeasureOnCompacts mu]

theorem global_zero (m : ℕ) (p : M) (hp : p∉K) :
    globalJetPairingField L C g hA hG hCov m mu s s p=0 := by
  obtain ⟨i,z,hz,rfl⟩ := A.covers p
  rw [globalJetPairingField_read L C g hA hG hCov m mu s s i z hz,
    nativeJetPairing_self_eq_energy C g s m i z hz]
  exact energy_zero C g hA hG s K hK hs m i z hz hp

#print axioms tensor_zero
#print axioms global_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCoreEnergySupport
