import P043NativeTensorEnergy
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02

/-! The all-order scalar multiplier estimate for the literal native I02
tensor jets and their actual metric coefficient energy. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
open Set Function Filter
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeMultiplierEnergy
open NativeFiniteJets P026TensorAllSlots P043NativeTensorAlgebra
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]
variable {B : NativeAdjointData A V} {q : ℕ} {R : NativeOrderedTensorData A V B q}
variable (C : LocalConnectionCoefficients A V)

theorem orderedCovariantTensor_eq_derivative {r : ℕ} (i : A.Chart)
    (T : A.Model → NativeOrdered A.dimension r (V i)) (z : A.Model) :
    orderedCovariantTensor C i T z =
      derivative (C.christoffel i) (C.coefficient i) T z := by
  ext v
  rw [orderedCovariantTensor_apply, tangentSlotDifferential_apply, derivative_apply]
  rfl

theorem orderedCovariantTensorJet_eq_jet
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      R.toNativeLinearTransport) (m : ℕ) (i : A.Chart) :
    orderedCovariantTensorJet C s m i =
      jet (C.christoffel i) (C.coefficient i) (s.val i) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext z
    rw [orderedCovariantTensorJet_succ, jet_succ, ih]
    exact orderedCovariantTensor_eq_derivative C i _ z

theorem nativeJetEnergy_eq_jetEnergy (g : NativeMetricData A)
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      R.toNativeLinearTransport) (m : ℕ) (i : A.Chart) (z : A.Model) :
    nativeJetEnergy C g s m i z =
      jetEnergy (C.christoffel i) (C.coefficient i) (s.val i) m
        (Geometry.GG37.nativeMetricFrame A g i z) z := by
  unfold nativeJetEnergy jetEnergy
  apply Finset.sum_congr rfl
  intro j hj
  rw [orderedCovariantTensorJet_eq_jet C s j i]
  rfl

def scalarJetL1 (g : NativeMetricData A) (rho : M → ℝ)
    (k : ℕ) (i : A.Chart) (z : A.Model) : ℝ :=
  coefficientL1 (Geometry.GG37.nativeMetricFrame A g i z)
    (jet (C.christoffel i) (0 : A.Model → A.Model →L[ℝ] ℝ →L[ℝ] ℝ)
      (scalarSeed (fun y => rho (A.projection i y))) k z)

theorem native_scalar_multiplier_energy (g : NativeMetricData A)
    (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (rho : M → ℝ)
    (hrho : ∀ i, ContDiffOn ℝ ∞ (fun z => rho (A.projection i z)) (A.domain i))
    (s t : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      R.toNativeLinearTransport)
    (hvalue : ∀ i z, z ∈ A.domain i → t.val i z = rho (A.projection i z) • s.val i z)
    (m : ℕ) (K : ℝ) (hK : 0 ≤ K)
    (hjets : ∀ k ≤ m, ∀ i z, z ∈ A.domain i → scalarJetL1 C g rho k i z ≤ K)
    (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
    nativeJetEnergy C g t m i z ≤
      (multiplierBudget A.dimension q m K)^2 * nativeJetEnergy C g s m i z := by
  rw [nativeJetEnergy_eq_jetEnergy C g t, nativeJetEnergy_eq_jetEnergy C g s]
  have heq : jetEnergy (C.christoffel i) (C.coefficient i) (t.val i) m
      (Geometry.GG37.nativeMetricFrame A g i z) z =
      jetEnergy (C.christoffel i) (C.coefficient i)
        (fun y => rho (A.projection i y) • s.val i y) m
        (Geometry.GG37.nativeMetricFrame A g i z) z := by
    unfold jetEnergy
    apply Finset.sum_congr rfl
    intro j hj
    rw [jet_congrOn (C.christoffel i) (C.coefficient i) (t.val i)
      (fun y => rho (A.projection i y) • s.val i y) (A.domain_open i)
      (fun y hy => hvalue i y hy) j hz]
  rw [heq]
  exact scalar_mul_jet_energy_bound (C.christoffel i) (C.coefficient i)
    (A.domain_open i) (hΓ i) (hA i) (fun y => rho (A.projection i y)) (s.val i)
    (hrho i) (NativeCompactCore.core_smooth s i) m z hz
    (Geometry.GG37.nativeMetricFrame A g i z) K hK (fun k hk => hjets k hk i z hz)

#print axioms orderedCovariantTensorJet_eq_jet
#print axioms native_scalar_multiplier_energy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeMultiplierEnergy
end
