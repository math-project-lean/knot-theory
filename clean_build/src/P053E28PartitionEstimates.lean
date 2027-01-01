import P053PartitionLocallyFinite

/-! Finite derivative sums and enlarged support overlap on actual compact
native coordinate closures. The finite cover is constructed from the
original atlas and the original compact set. -/
noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 600000
open Set Function Metric
open scoped Topology BigOperators ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
open GG39bNativeLocallyFinite
universe u v
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
  {ι : Type v} [Fintype ι] (chi eta : ι → M → ℝ)
  (hchi : ∀ a i, ContDiffOn ℝ ∞ (chi a ∘ A.projection i) (A.domain i))
  (heta : ∀ a i, ContDiffOn ℝ ∞ (eta a ∘ A.projection i) (A.domain i))
  {K : Set M} (P : Closures A K)

include hchi heta in
theorem finite_partition_jet_sum (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : P.labels, ∀ k ≤ m,
      ∀ z ∈ closedBall (P.center j) (P.radius j),
        (∑ a, (‖iteratedFDeriv ℝ k (chi a ∘ A.projection (P.chart j)) z‖ +
          ‖iteratedFDeriv ℝ k (eta a ∘ A.projection (P.chart j)) z‖)) ≤ C := by
  obtain ⟨C,hC,hCb⟩ := exists_bound A P chi hchi
    (locallyFinite_of_finite _) m
  obtain ⟨D,hD,hDb⟩ := exists_bound A P eta heta
    (locallyFinite_of_finite _) m
  refine ⟨(Fintype.card ι : ℝ) * (C+D), by positivity, ?_⟩
  intro j k hk z hz
  calc
    _ ≤ ∑ _a : ι, (C+D) := Finset.sum_le_sum
      (fun a _ => add_le_add (hCb a j k hk z hz) (hDb a j k hk z hz))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The enlarged support is the support of the actual supplied guard;
the bound is independent of the evaluation point and of derivative order. -/
theorem finite_partition_enlarged_overlap (x : M) :
    (Finset.univ.filter (fun a => x ∈ tsupport (eta a))).card ≤ Fintype.card ι :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_univ)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
