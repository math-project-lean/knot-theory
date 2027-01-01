import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02JetArrowAndEnergy
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.PhysicalCompactPartition
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {A : NativeAtlasData M}
variable (L : NativeAtlasLaws A)

include L in
theorem globalScalar_descent_integrable
    (F : A.Chart → A.Model → ℝ)
    (hF : ∀ t x, x ∈ A.arrowDomain t →
      F (A.targetChart t) (A.arrow t x) = F (A.sourceChart t) x)
    (hcont : ∀ i, ContinuousOn (F i) (A.domain i))
    (K : Set M) (hK : IsCompact K)
    (hzero : ∀ i x, x ∈ A.domain i → A.projection i x ∉ K → F i x=0)
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ] :
    ∃ f : M → ℝ, Continuous f ∧ HasCompactSupport f ∧ Integrable f μ ∧
      ∀ i x, x ∈ A.domain i → f (A.projection i x)=F i x := by
  classical
  let h (p : M) := A.covers p
  let f (p : M) := F (h p).choose (h p).choose_spec.choose
  have read (i : A.Chart) (x : A.Model) (hx : x∈A.domain i) : f (A.projection i x)=F i x := by
    let p := A.projection i x
    let j := (h p).choose
    let y := (h p).choose_spec.choose
    have hy : y∈A.domain j := (h p).choose_spec.choose_spec.1
    have eq : A.projection i x=A.projection j y := (h p).choose_spec.choose_spec.2.symm
    obtain ⟨t,hi,hj,ht,hy'⟩ := L.lift_complete i j x y hx hy eq
    have e := hF t x ht
    rw [hi,hj,hy'] at e
    exact e
  have hf : Continuous f := NativePositiveWeights.continuous_of_chartwise (A:=A) (fun i =>
    (hcont i).congr (fun x hx => read i x hx))
  have hc : HasCompactSupport f := by
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    intro p hp
    by_contra hnot
    obtain ⟨i,x,hx,rfl⟩ := A.covers p
    exact hp ((read i x hx).trans (hzero i x hx hnot))
  exact ⟨f,hf,hc,hf.integrable_of_hasCompactSupport hc,read⟩

variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]
variable (B : NativeAdjointData A V) {q : ℕ} {R : NativeOrderedTensorData A V B q}

include L in
theorem nativeAllJetEnergy_on_same_measure
    (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
    (s : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i)) R.toNativeLinearTransport)
    (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (hCov : ActualFirstCovariantArrowLaw B C)
    (m : ℕ) (μ : Measure M) [IsFiniteMeasureOnCompacts μ] :
    ∃ f : M → ℝ, Continuous f ∧ HasCompactSupport f ∧ Integrable f μ ∧
      ∀ i x, x ∈ A.domain i → f (A.projection i x)=nativeJetEnergy C g s m i x := by
  obtain ⟨K,hK,hzero⟩ := nativeJetEnergy_common_support C g s hA hΓ
  apply globalScalar_descent_integrable L (nativeJetEnergy C g s m) _ _ K hK (hzero m) μ
  · intro t x hx
    rw [← nativeJetPairing_self_eq_energy C g s m (A.targetChart t) (A.arrow t x) (A.arrow_mem t x hx),
      ← nativeJetPairing_self_eq_energy C g s m (A.sourceChart t) x (A.arrowDomain_subset t hx)]
    exact nativeJetPairing_all_orders_arrow B C hA hΓ hCov g s s m t x hx
  · intro i
    exact (nativeJetEnergy_smooth C g s hA hΓ m i).continuousOn


include L in
theorem nativeAllJetPairing_on_same_measure
    (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
    (s u : NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i)) R.toNativeLinearTransport)
    (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
    (hCov : ActualFirstCovariantArrowLaw B C)
    (m : ℕ) (μ : Measure M) [IsFiniteMeasureOnCompacts μ] :
    ∃ f : M → ℝ, Continuous f ∧ HasCompactSupport f ∧ Integrable f μ ∧
      ∀ i x, x ∈ A.domain i → f (A.projection i x)=nativeJetPairing C g s u m i x := by
  obtain ⟨K,hK,hzero⟩ := orderedCovariantTensorJet_common_compactSupport C s hA hΓ
  refine globalScalar_descent_integrable L (nativeJetPairing C g s u m)
    (nativeJetPairing_all_orders_arrow B C hA hΓ hCov g s u m)
    (fun i => (nativeJetPairing_smooth C g s u hA hΓ m i).continuousOn) K hK ?_ μ
  intro i x hx hk
  unfold nativeJetPairing
  apply Finset.sum_eq_zero
  intro n _
  rw [hzero n i x hx hk]
  simp [nativeOrderedPairing]

#print axioms nativeAllJetPairing_on_same_measure
#print axioms globalScalar_descent_integrable
#print axioms nativeAllJetEnergy_on_same_measure
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets
