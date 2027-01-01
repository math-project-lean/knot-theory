import GeometryCovariantEnergy
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set Function Filter
open scoped Topology BigOperators ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets
namespace P038.CompactJetSupport
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  {Adj : NativeAdjointData A V} {q : ℕ} {Rq : NativeOrderedTensorData A V Adj q}
  (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  (i : A.Chart) (K : Set A.Model) (hK : IsClosed K)
  (s : NativeCompactCore.Core A (fun j => NativeOrdered A.dimension q (V j)) Rq.toNativeLinearTransport)
  (hsupp : ∀ x ∉ K, s.val i x = 0)

include hK hsupp in
theorem covariant_zero_outside (n : ℕ) (x : A.Model) (hx : x ∉ K) :
    orderedCovariantTensorJet C s n i x = 0 := by
  induction n generalizing x with
  | zero => exact hsupp x hx
  | succ n ih =>
    have hzero : orderedCovariantTensorJet C s n i x = 0 := ih x hx
    have heq : orderedCovariantTensorJet C s n i =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
      exact ih y hy
    have hd : fderiv ℝ (orderedCovariantTensorJet C s n i) x = 0 := by
      rw [heq.fderiv_eq]
      exact (hasFDerivAt_const (𝕜:=ℝ) (x:=x) (c:=(0 : NativeOrdered A.dimension (q+n) (V i)))).fderiv
    change orderedCovariantTensor C i (orderedCovariantTensorJet C s n i) x = 0
    ext w
    change (fderiv ℝ (orderedCovariantTensorJet C s n i) x (w 0)) (Fin.tail w) +
      C.coefficient i x (w 0) (orderedCovariantTensorJet C s n i x (Fin.tail w)) -
      tangentSlotDifferential i (orderedCovariantTensorJet C s n i x)
        (fun _ => C.christoffel i x (w 0)) (Fin.tail w) = 0
    rw [hd,hzero,tangentSlotDifferential_apply]
    simp

include hK hsupp in
theorem covariant_energy_zero_outside (m : ℕ) (x : A.Model) (hx : x ∉ K) :
    nativeJetPairing C g s s m i x = 0 := by
  unfold nativeJetPairing
  apply Finset.sum_eq_zero
  intro n hn
  rw [covariant_zero_outside C i K hK s hsupp n x hx]
  simp [nativeOrderedPairing]

include hK hsupp in
theorem ordinary_energy_zero_outside (m : ℕ) (x : A.Model) (hx : x ∉ K) :
    P038.CovariantEnergy.ordinaryEnergy Adj C i q m Rq s x = 0 := by
  classical
  unfold P038.CovariantEnergy.ordinaryEnergy
  apply Finset.sum_eq_zero
  intro p hp
  have hts : tsupport (P038.CovariantExpansion.nativeBasis Adj C i q Rq s 0 p.2.1) ⊆ K := by
    apply closure_minimal _ hK
    intro y hy
    by_contra hyK
    apply hy
    change Geometry.GG37.nativeColour A V Adj i (s.val i y _) = 0
    rw [hsupp y hyK]
    simp
  have hd : iteratedFDeriv ℝ p.1.val (P038.CovariantExpansion.nativeBasis Adj C i q Rq s 0 p.2.1) x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    exact hx (hts (tsupport_iteratedFDeriv_subset (𝕜:=ℝ) p.1.val hm))
  rw [hd]
  simp

include hK hsupp in
theorem localized_integrand (m : ℕ) (χ ρ : A.Model → ℝ)
    (hKU : K ⊆ A.domain i) (hχ : ∀ x ∈ K, χ x = 1) :
    localizedChartEnergy (A.domain i) χ ρ (nativeJetPairing C g s s m i) =
      fun x => ρ x * nativeJetPairing C g s s m i x := by
  funext x
  by_cases hx : x ∈ K
  · rw [localizedChartEnergy,Set.indicator_of_mem (hKU hx),hχ x hx,one_mul]
  · have hz := covariant_energy_zero_outside C g i K hK s hsupp m x hx
    by_cases hU : x ∈ A.domain i
    · simp only [localizedChartEnergy,Set.indicator_of_mem hU,hz,mul_zero]
    · simp only [localizedChartEnergy,Set.indicator_of_notMem hU,hz,mul_zero]

end P038.CompactJetSupport
