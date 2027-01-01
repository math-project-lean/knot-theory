import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08ActualInteriorPrismHomology

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Metric Filter
open scoped ContDiff Topology Manifold unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08

variable {M Y Z ι : Type*} [TopologicalSpace M] [TopologicalSpace Y]
  [PseudoMetricSpace Z]

/-- The finite patch induction keeps a budget measured only on endpoints;
every intermediate track is in Y by construction, and the joined track
fixes the same closed seam pointwise. -/
theorem finitePatchRelativeIteration (p : Y → Z)
    (f : C(M,Y)) (S A : Set M) (B : ι → Set M) (T : Finset ι)
    (Good : C(M,Y) → Set M → Prop) (hGood : Good f A)
    (D δ : ℝ) (hδ : 0 < δ) (hDT : (T.card : ℝ) * δ < D)
    (hstep : ∀ i ∈ T, ∀ (g : C(M,Y)) (U : Set M), Good g U →
      (∀ a, dist (p (g a)) (p (f a)) < D) →
      ∃ (k : C(M,Y)) (H : g.Homotopy k),
        Good k (B i ∪ U) ∧ (∀ t : I, ∀ a ∈ S, H (t,a)=g a) ∧
        (∀ a, dist (p (k a)) (p (g a)) < δ)) :
    ∃ (g : C(M,Y)) (H : f.Homotopy g),
      Good g ((⋃ i ∈ T, B i) ∪ A) ∧ (∀ t : I, ∀ a ∈ S, H (t,a)=f a) ∧
      ∀ a, dist (p (g a)) (p (f a)) ≤ (T.card : ℝ) * δ := by
  classical
  suffices H : ∀ t ⊆ T, ∃ (g : C(M,Y)) (H : f.Homotopy g),
    Good g ((⋃ i ∈ t, B i) ∪ A) ∧ (∀ s : I, ∀ a ∈ S, H (s,a)=f a) ∧
      ∀ a, dist (p (g a)) (p (f a)) ≤ (t.card : ℝ) * δ by
    exact H T (Finset.Subset.refl T)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨f,ContinuousMap.Homotopy.refl f,?_,fun _ _ _ => rfl,fun a => ?_⟩
    · simpa using hGood
    · simp
  | insert i t hi ih =>
    intro hsub
    have ht : t⊆T := (Finset.subset_insert _ _).trans hsub
    obtain ⟨g,H,hg,hH,hbound⟩ := ih ht
    have hiT := hsub (Finset.mem_insert_self _ _)
    have hnear (a : M) : dist (p (g a)) (p (f a)) < D :=
      (hbound a).trans_lt ((mul_le_mul_of_nonneg_right
        (by exact_mod_cast Finset.card_le_card ht) hδ.le).trans_lt hDT)
    obtain ⟨k,L,hk,hL,hclose⟩ := hstep i hiT g _ hg hnear
    have heq : (⋃ j ∈ insert i t, B j) ∪ A = B i ∪ ((⋃ j ∈ t, B j) ∪ A) := by
      rw [Finset.set_biUnion_insert,union_assoc]
    refine ⟨k,H.trans L,heq.symm ▸ hk,?_,?_⟩
    · intro s a ha
      have hgf : g a=f a := (H.map_one_left a).symm.trans (hH 1 a ha)
      rw [ContinuousMap.Homotopy.trans_apply]
      split_ifs
      · exact hH _ a ha
      · exact (hL _ a ha).trans hgf
    · intro a
      calc
        dist (p (k a)) (p (f a)) ≤ dist (p (k a)) (p (g a)) + dist (p (g a)) (p (f a)) :=
          dist_triangle _ _ _
        _ ≤ δ + (t.card : ℝ) * δ := add_le_add (hclose a).le (hbound a)
        _ = ((insert i t).card : ℝ) * δ := by
          rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
          ring

#print axioms finitePatchRelativeIteration
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
