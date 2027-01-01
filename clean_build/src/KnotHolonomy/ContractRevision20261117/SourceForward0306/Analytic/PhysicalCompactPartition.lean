import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.PhysicalPatchDescent
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePositiveWeights
variable {M : Type*} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
theorem continuous_of_chartwise {f : M → ℝ}
    (hf : ∀j, ContinuousOn (fun z => f (A.projection j z)) (A.domain j)) : Continuous f := by
  rw [continuous_def]
  intro U hU
  apply isOpen_iff_forall_mem_open.mpr
  intro p hp
  obtain ⟨i,x,hx,rfl⟩ := A.covers p
  let V := A.domain i ∩ (fun y => f (A.projection i y)) ⁻¹' U
  have hVo : IsOpen V := (hf i).isOpen_inter_preimage (A.domain_open i) hU
  refine ⟨A.projection i '' V,?_,A.projection_open i V hVo Set.inter_subset_left,⟨x,⟨hx,hp⟩,rfl⟩⟩
  rintro _ ⟨z,hz,rfl⟩; exact hz.2

structure PhysicalPartition {S : Set M} (J : Finset S) (P : S → CompactChartPatch A) where
  weight : J → M → ℝ
  nonneg : ∀ a p, 0 ≤ weight a p
  smooth : ∀ a j, ContDiffOn ℝ ∞ (fun y => weight a (A.projection j y)) (A.domain j)
  off : ∀ a p, p ∉ patchSupportBound (P a.val) → weight a p = 0
  positive : ∀ a p, p ∈ (P a.val).U → 0 < weight a p
  unity : ∀ p ∈ S, ∑ a, weight a p = 1

theorem physicalCompactPartition (L : NativeAtlasLaws A) {S : Set M} (hS : IsCompact S) :
    ∃ (J : Finset S) (P : S → CompactChartPatch A), S ⊆ ⋃ a ∈ J,(P a).U ∧ Nonempty (PhysicalPartition J P) := by
  classical
  obtain ⟨J,P,hcover⟩ := compact_positive_all_lifts A hS
  let D := fun p : M => ∑ a : J, patchBase (P a.val) p
  have hd (i : A.Chart) : ContDiffOn ℝ ∞ (fun y => D (A.projection i y)) (A.domain i) :=
    ContDiffOn.sum fun a _ => patchBase_chartSmooth _ L i
  have hcont : Continuous D := continuous_of_chartwise (fun j => (hd j).continuousOn)
  have hnn (p : M) : 0 ≤ D p := Finset.sum_nonneg fun _ _ => patchBase_nonneg _ _
  have hpos (p : M) (h : p ∈ S) : 0 < D p := by
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hcover h)
    obtain ⟨hj,hu⟩ := Set.mem_iUnion.mp hj
    exact (patchBase_positive (P j) hu).trans_le (Finset.single_le_sum (f := fun a : J => patchBase (P a.val) p) (fun _ _ => patchBase_nonneg _ _) (Finset.mem_univ ⟨j,hj⟩))
  have hfloor : ∃ c : ℝ, 0 < c ∧ ∀ p ∈ S,c ≤ D p := by
    by_cases hn : S.Nonempty
    · obtain ⟨p,hp,hmin⟩ := hS.exists_isMinOn hn hcont.continuousOn
      exact ⟨D p,hpos p hp,fun y hy => hmin hy⟩
    · exact ⟨1,one_pos,fun p hp => (hn ⟨p,hp⟩).elim⟩
  obtain ⟨c,hc,hmin⟩ := hfloor
  obtain ⟨b,hb,_,hs,hb0⟩ := GC01.compactSmoothCutoff (isCompact_singleton (x := (0:ℝ))) isOpen_Iio
    (show ({0} : Set ℝ) ⊆ Set.Iio c by simpa using hc)
  let G := fun p => D p + (b (D p))^2
  have hG (p : M) : 0 < G p := by
    by_cases h : D p = 0
    · simp only [G,h,hb0 0 (Set.mem_singleton _),one_pow,zero_add,zero_lt_one]
    · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hnn p) (Ne.symm h)) (sq_nonneg _)
  have hg (j : A.Chart) : ContDiffOn ℝ ∞ (fun y => G (A.projection j y)) (A.domain j) :=
    (hd j).add ((hb.comp_contDiffOn (hd j)).pow 2)
  refine ⟨J,P,hcover,⟨⟨fun a p => patchBase (P a.val) p / G p,fun a p => div_nonneg (patchBase_nonneg _ _) (hG p).le,
    fun a j => (patchBase_chartSmooth _ L j).div (hg j) (fun x _ => ne_of_gt (hG _)),?_,?_,?_⟩⟩⟩
  · intro a p hp; rw [patchBase_off _ hp,zero_div]
  · intro a p hp; exact div_pos (patchBase_positive _ hp) (hG _)
  · intro p hp
    rw [← Finset.sum_div]
    have hbz : b (D p) = 0 := by
      by_contra h
      exact (not_lt_of_ge (hmin p hp)) (hs (subset_closure h))
    change D p / (D p + (b (D p))^2) = 1
    rw [hbz,zero_pow (by decide),add_zero,div_self (ne_of_gt (hpos p hp))]
#print axioms physicalCompactPartition
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NativePositiveWeights
