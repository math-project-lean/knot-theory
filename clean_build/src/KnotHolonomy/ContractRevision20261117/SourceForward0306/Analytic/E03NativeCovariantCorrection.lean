import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03NativeLowerOrderBound
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ContDiff ENNReal
open MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeChartWeakJets
open NativeFiniteJets NativeCompactTestStages NativeEuclideanL2
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
variable {V : A.Chart → Type v} [∀i,NormedAddCommGroup (V i)] [∀i,InnerProductSpace ℝ (V i)]
  {B : NativeAdjointData A V} {q : ℕ}
variable (R : NativeOrderedTensorData A V B q) (i : A.Chart) (w : Fin q → A.Model)
  (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i)
theorem nativeCovariant_minus_fderiv_compact_bound (C : LocalConnectionCoefficients A V)
    (hA : ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i)) (v : A.Model) :
    ∃D : ℝ, 0 < D ∧ ∀s : nativeChartStage R.toNativeLinearTransport i K, ∀x ∈ K,
      ‖Geometry.GG37.nativeColour A V B i (orderedCovariantTensor C i (s.val.val i) x (Fin.cons v w)) -
        fderiv ℝ (coefficientField R i w 1 K hK hKU s) x v‖ ≤ D * ‖s.val.val i x‖ := by
  obtain ⟨D,hD,hb⟩ := nativeLowerOrderCLM_compact_bound B C i v w hA hΓ K hK hKU
  refine ⟨D,hD,?_⟩
  intro s x hx
  have h := hb x hx (s.val.val i x)
  rw [nativeLowerOrderCLM_apply] at h
  rw [← nativeCovariantPrincipal_eq_derivative R i w K hK hKU C s v x]
  unfold nativeCovariantPrincipal
  simp only [map_add, map_sub] at h ⊢
  exact (by abel_nf at h ⊢; exact h)
end NativeChartWeakJets
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeChartWeakJets.nativeCovariant_minus_fderiv_compact_bound
