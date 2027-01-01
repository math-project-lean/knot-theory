import Reparam710TimedLengthEquality
noncomputable section
set_option autoImplicit false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
 theorem exists719_uniform_finite_partition {A B δ : ℝ} (hab : A<B) (hδ : 0<δ) :
    ∃ (τ : ℕ → ℝ) (n : ℕ),τ 0=A ∧ τ (n+1)=B ∧
      ∀ k≤n,A≤τ k ∧ τ (k+1)≤B ∧ τ k<τ (k+1) ∧ τ (k+1)-τ k<δ := by
  have hw : 0<B-A := sub_pos.mpr hab
  obtain ⟨N,hN⟩ := exists_nat_gt ((B-A)/δ)
  have hnreal : 0<(N:ℝ) := (div_pos hw hδ).trans hN
  have hn : 0<N := by exact_mod_cast hnreal
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let τ : ℕ → ℝ := fun k=>A+(k:ℝ)*(B-A)/(n+1:ℕ)
  have hden : (0:ℝ)<(n+1:ℕ) := by positivity
  have hdne : ((n+1:ℕ):ℝ)≠0 := ne_of_gt hden
  refine ⟨τ,n,by simp [τ],?_,?_⟩
  · dsimp [τ]
    field_simp
    ring
  · intro k hk
    have hkr : ((k+1:ℕ):ℝ)≤(n+1:ℕ) := by exact_mod_cast Nat.succ_le_succ hk
    have hdiff : τ (k+1)-τ k=(B-A)/(n+1:ℕ) := by
      dsimp [τ]
      push_cast
      ring
    have hlast : ((k+1:ℕ):ℝ)*(B-A)/(n+1:ℕ)≤B-A := by
      apply (div_le_iff₀ hden).mpr
      nlinarith [mul_le_mul_of_nonneg_right hkr hw.le]
    refine ⟨?_,?_,sub_pos.mp (by rw [hdiff]; exact div_pos hw hden),?_⟩
    · dsimp [τ]
      have : 0≤(k:ℝ)*(B-A)/(n+1:ℕ) := by positivity
      linarith
    · dsimp [τ]
      linarith
    · rw [hdiff]
      apply (div_lt_iff₀ hden).mpr
      have := (div_lt_iff₀ hδ).mp hN
      nlinarith

theorem physical_open_cover_time_fragmentation
    {M ι : Type*} [TopologicalSpace M] (α : ℝ → M)
    (hα : ∀ t ∈ Icc (0:ℝ) 1, ContinuousAt α t)
    (U : ι → Set M) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ t ∈ Icc (0:ℝ) 1, ∃ i, α t ∈ U i) :
    ∃ (τ : ℕ → ℝ) (n : ℕ), τ 0 = 0 ∧ τ (n+1) = 1 ∧
      ∀ k ≤ n, 0 ≤ τ k ∧ τ (k+1) ≤ 1 ∧ τ k < τ (k+1) ∧
        ∃ i, MapsTo α (Icc (τ k) (τ (k+1))) (U i) := by
  have cov : Icc (0:ℝ) 1 ⊆ ⋃ i, interior (α ⁻¹' U i) := by
    intro t ht
    obtain ⟨i,hi⟩ := hc t ht
    exact mem_iUnion.mpr ⟨i, mem_interior_iff_mem_nhds.mpr
      ((hα t ht).preimage_mem_nhds ((ho i).mem_nhds hi))⟩
  obtain ⟨δ,hδ,hd⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun i => isOpen_interior (s := α ⁻¹' U i)) cov
  obtain ⟨τ,n,h0,h1,hτ⟩ := exists719_uniform_finite_partition (by norm_num : (0:ℝ)<1) hδ
  refine ⟨τ,n,h0,h1,?_⟩
  intro k hk
  obtain ⟨ha,hb,hab,hsmall⟩ := hτ k hk
  obtain ⟨i,hi⟩ := hd (τ k) ⟨ha,hab.le.trans hb⟩
  refine ⟨ha,hb,hab,i,?_⟩
  intro t ht
  apply interior_subset (hi ?_)
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
  linarith [ht.2]
#print axioms physical_open_cover_time_fragmentation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
