import P043NativeAtlasProjectionReadback

/-! The original native jet energy descends along equal native projections.
The arrow premise is the existing native self-pairing invariance, with the
same atlas, fibre dictionaries, tensor transport, connection, metric and core.
The self-pairing-to-energy conversion is checked before physical substitution. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeEnergyProjectionReadback
open NativeFiniteJets
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V} {q : ℕ} {R : NativeOrderedTensorData A V B q}

theorem nativeJetEnergy_eq_of_projection_eq
    (L : NativeAtlasLaws A) (C : LocalConnectionCoefficients A V)
    (g : NativeMetricData A)
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i))
      R.toNativeLinearTransport) (m : ℕ)
    (hArrow : ∀ b z, z ∈ A.arrowDomain b →
      nativeJetPairing C g s s m (A.targetChart b) (A.arrow b z) =
        nativeJetPairing C g s s m (A.sourceChart b) z)
    (i j : A.Chart) (z y : A.Model)
    (hz : z ∈ A.domain i) (hy : y ∈ A.domain j)
    (hp : A.projection i z = A.projection j y) :
    nativeJetEnergy C g s m i z = nativeJetEnergy C g s m j y := by
  have hPairing := P043NativeAtlasProjectionReadback.invariant_value_eq_of_projection_eq
    A L (fun k u => nativeJetPairing C g s s m k u) hArrow i j z y hz hy hp
  have hLeft := nativeJetPairing_self_eq_energy C g s m i z hz
  have hRight := nativeJetPairing_self_eq_energy C g s m j y hy
  exact hLeft.symm.trans (hPairing.trans hRight)

#print axioms nativeJetEnergy_eq_of_projection_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeEnergyProjectionReadback
