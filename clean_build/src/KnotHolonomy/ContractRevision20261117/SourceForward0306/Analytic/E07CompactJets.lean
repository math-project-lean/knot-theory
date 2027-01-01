import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E07DecodedReadback
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeInvariantSmoothing
universe u v w

/-- Each requested finite budget has its own compact bound; no uniform
all-order bound or extra coefficient regularity is assumed. -/
theorem compactRequestedJetBound {d : ℕ} {W : Type w}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (U K : Set (NativeE d)) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (f : NativeE d → W) (hf : ContDiffOn ℝ ∞ f U) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≤ N, ∀ x ∈ K, ‖iteratedFDerivWithin ℝ n f U x‖ ≤ C := by
  have hb : ∀ n : Fin (N+1), ∃ C : ℝ,
      ∀ x ∈ K, ‖iteratedFDerivWithin ℝ n.val f U x‖ ≤ C := by
    intro n
    exact hK.exists_bound_of_continuousOn
      ((hf.continuousOn_iteratedFDerivWithin (by simp) hU.uniqueDiffOn).mono hKU)
  choose C hC using hb
  let S : ℝ := ∑ n : Fin (N+1), |C n|
  have hS : 0 ≤ S := Finset.sum_nonneg (fun n _ => abs_nonneg (C n))
  refine ⟨S+1,by linarith,?_⟩
  intro n hn x hx
  let a : Fin (N+1) := ⟨n,Nat.lt_succ_of_le hn⟩
  have ha : |C a| ≤ S := Finset.single_le_sum (fun k _ => abs_nonneg (C k)) (Finset.mem_univ a)
  have hh := hC a x hx
  have hca := le_abs_self (C a)
  change ‖iteratedFDerivWithin ℝ n f U x‖ ≤ C a at hh
  linarith

variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
  (V : A.Chart → Type v) [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (H : NativeHodgeTwoData A V)

theorem nativeHodge_requestedJetBound (i : A.Chart) (K : Set A.Model)
    (hK : IsCompact K) (hKU : K ⊆ A.domain i) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≤ N, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ n (H.star i) (A.domain i) x‖ ≤ C :=
  compactRequestedJetBound (A.domain i) K (A.domain_open i) hK hKU (H.star i) (H.smooth i) N

theorem nativeInverseDeck_requestedJetBound (i : A.Chart) (g : ZMod (A.order i))
    (K : Set A.Model) (hK : IsCompact K) (hKU : K ⊆ A.domain i) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≤ N, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ n (fun y => (A.deckDerivative i g y).symm.toContinuousLinearMap)
        (A.domain i) x‖ ≤ C :=
  compactRequestedJetBound (A.domain i) K (A.domain_open i) hK hKU _
    (nativeDeckInverseDerivative_smooth A i g) N

end NativeInvariantSmoothing
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeInvariantSmoothing.nativeHodge_requestedJetBound
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeInvariantSmoothing.nativeInverseDeck_requestedJetBound
