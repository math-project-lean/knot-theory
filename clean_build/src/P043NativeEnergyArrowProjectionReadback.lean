import P043NativeEnergyProjectionReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02JetArrowAndEnergy

/-! Original all-order native jet energy at equal native projections.
The original all-orders arrow supplier is applied while the native atlas,
fibre dictionaries, tensor transport, connection, metric and core are variables.
Physical callers supply their existing coefficient, LC and first-arrow proofs. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
open Set
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeEnergyArrowProjectionReadback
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
    (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (hCov : ActualFirstCovariantArrowLaw B C)
    (i j : A.Chart) (z y : A.Model)
    (hz : z ∈ A.domain i) (hy : y ∈ A.domain j)
    (hp : A.projection i z = A.projection j y) :
    nativeJetEnergy C g s m i z = nativeJetEnergy C g s m j y := by
  exact P043NativeEnergyProjectionReadback.nativeJetEnergy_eq_of_projection_eq
    (R := R) L C g s m
    (fun b u hu => nativeJetPairing_all_orders_arrow (R := R)
      B C hA hΓ hCov g s s m b u hu)
    i j z y hz hy hp

#print axioms nativeJetEnergy_eq_of_projection_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeEnergyArrowProjectionReadback
