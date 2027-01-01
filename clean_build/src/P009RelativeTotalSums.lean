import P009RelativeNaturality
import P009SupportSums
import P009RelativeSupportIdentity

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P009Relative
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059
open P009SupportedPacket
variable {Y : Type} [TopologicalSpace Y]
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y)

theorem rowInclusion_comp {K L M : (Singular (Y:=Y)).Subcomplex}
    (h : K ≤ L) (h' : L ≤ M) (p q : ℕ) :
    rowInclusion U h p q ≫ rowInclusion U h' p q = rowInclusion U (h.trans h') p q := by
  apply actual_row_hom_ext K U
  intro l s
  simp only [← Category.assoc, row_generator_inclusion]

theorem rowInclusion_iSup_range {J : Type}
    (K : J → (Singular (Y:=Y)).Subcomplex) (L : (Singular (Y:=Y)).Subcomplex)
    (h : ∀ j, K j ≤ L) (p q : ℕ) :
    (rowInclusion U (iSup_le h) p q).hom.range =
      ⨆ j, (rowInclusion U (h j) p q).hom.range := by
  let A := ⨆ j, K j
  let Q : Submodule ℚ (actualOrderedRow L U p q) :=
    ⨆ j, (rowInclusion U (h j) p q).hom.range
  apply le_antisymm
  · have hzero : rowInclusion U (iSup_le h) p q ≫ ModuleCat.ofHom Q.mkQ = 0 := by
      apply actual_row_hom_ext A U
      intro l s
      obtain ⟨j, hj⟩ : ∃ j, s.val ∈ (K j).obj (Opposite.op ⦋q⦌) := by
        simpa only [A, Subfunctor.iSup_obj, Set.mem_iUnion] using s.property.1.1
      let sj : (actualIntersectionSpecies (K j) U l).toSSet.obj (Opposite.op ⦋q⦌) :=
        ⟨s.val, ⟨⟨hj, s.property.1.2⟩, s.property.2⟩⟩
      have he : actualRowGenerator A U q l s ≫ rowInclusion U (iSup_le h) p q =
          actualRowGenerator (K j) U q l sj ≫ rowInclusion U (h j) p q := by
        rw [row_generator_inclusion, row_generator_inclusion]
      rw [← Category.assoc, he, Category.assoc]
      apply ConcreteCategory.hom_ext
      intro r
      change Q.mkQ ((rowInclusion U (h j) p q).hom
        ((actualRowGenerator (K j) U q l sj).hom r)) = 0
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact (le_iSup (fun j => (rowInclusion U (h j) p q).hom.range) j) ⟨_, rfl⟩
    have he : Q.mkQ.comp (rowInclusion U (iSup_le h) p q).hom = 0 :=
      congrArg ModuleCat.Hom.hom hzero
    have hr := (LinearMap.range_le_ker_iff).mpr he
    simpa only [Submodule.ker_mkQ] using hr
  · apply iSup_le
    intro j
    rintro _ ⟨x, rfl⟩
    refine ⟨(rowInclusion U (le_iSup K j) p q).hom x, ?_⟩
    exact ConcreteCategory.congr_hom (rowInclusion_comp U (le_iSup K j) (iSup_le h) p q) x

theorem totalInclusionLinear_comp {K L M : (Singular (Y:=Y)).Subcomplex}
    (h : K ≤ L) (h' : L ≤ M) (N : ℕ) (c : actualTotal K U N) :
    totalInclusionLinear U h' N (totalInclusionLinear U h N c) =
      totalInclusionLinear U (h.trans h') N c := by
  funext a
  exact ConcreteCategory.congr_hom (rowInclusion_comp U h h' (a.val.1+1) a.val.2) (c a)

theorem totalInclusionLinear_single {K L : (Singular (Y:=Y)).Subcomplex}
    (h : K ≤ L) (N : ℕ) (a : actualDiagonal N)
    (c : actualOrderedRow K U (a.val.1+1) a.val.2) :
    totalInclusionLinear U h N (Pi.single a c) =
      Pi.single a ((rowInclusion U h (a.val.1+1) a.val.2).hom c) := by
  funext b
  by_cases hb : b = a
  · subst b
    simp [totalInclusionLinear]
  · simp [totalInclusionLinear, Pi.single_eq_of_ne hb]

/-- The finite diagonal total retains exactly the sum of the given support images. -/
theorem totalInclusion_iSup_range {J : Type}
    (K : J → (Singular (Y:=Y)).Subcomplex) (L : (Singular (Y:=Y)).Subcomplex)
    (h : ∀ j, K j ≤ L) (N : ℕ) :
    (totalInclusionLinear U (iSup_le h) N).range =
      ⨆ j, (totalInclusionLinear U (h j) N).range := by
  let Q : Submodule ℚ (actualTotal L U N) :=
    ⨆ j, (totalInclusionLinear U (h j) N).range
  apply le_antisymm
  · have hs : ∀ a : actualDiagonal N,
        (⨆ j, (rowInclusion U (h j) (a.val.1+1) a.val.2).hom.range) ≤
          Q.comap (LinearMap.single ℚ
            (fun a : actualDiagonal N => actualOrderedRow L U (a.val.1+1) a.val.2) a) := by
      intro a
      apply iSup_le
      intro j
      rintro _ ⟨c, rfl⟩
      exact (le_iSup (fun j => (totalInclusionLinear U (h j) N).range) j)
        ⟨Pi.single a c, totalInclusionLinear_single U (h j) N a c⟩
    rintro _ ⟨c, rfl⟩
    rw [← actual_total_finite_decomposition L U N (totalInclusionLinear U (iSup_le h) N c)]
    apply Q.sum_mem
    intro a _
    apply hs a
    rw [← rowInclusion_iSup_range U K L h]
    exact ⟨c a, rfl⟩
  · apply iSup_le
    intro j
    rintro _ ⟨c, rfl⟩
    exact ⟨totalInclusionLinear U (le_iSup K j) N c,
      totalInclusionLinear_comp U (le_iSup K j) (iSup_le h) N c⟩

theorem supportFamily_total_image (K : (Singular (Y:=Y)).Subcomplex)
    {J : Type} (t : Finset J) (B : J → Set Y) (N : ℕ) :
    (totalInclusionLinear U (supportFamilySpecies_le K t B) N).range =
      ⨆ j : {j // j ∈ t},
        (totalInclusionLinear U (show supported K (B j.val) ≤ K from inf_le_left) N).range :=
  totalInclusion_iSup_range U _ K (fun _ => inf_le_left) N

/-- The finite family row denominator is literally the sum of the original
support-forget images, with each simplex supported in one member of the family. -/
theorem original_supportFamily_row_image (K : (Singular (Y:=Y)).Subcomplex)
    {J : Type} (t : Finset J) (B : J → Set Y) (p q : ℕ) :
    (rowInclusion U (supportFamilySpecies_le K t B) p q).hom.range =
      ⨆ j : {j // j ∈ t}, (actualOrderedSupportForget K U (B j.val) p q).hom.range := by
  rw [show (rowInclusion U (supportFamilySpecies_le K t B) p q).hom.range =
      ⨆ j : {j // j ∈ t},
        (rowInclusion U (show supported K (B j.val) ≤ K from inf_le_left) p q).hom.range from
      rowInclusion_iSup_range U _ K (fun _ => inf_le_left) p q]
  simp only [original_row_support_image]

/-- The finite family total denominator is literally the sum of the original
total support-forget images; the finite diagonal is retained. -/
theorem original_supportFamily_total_image (K : (Singular (Y:=Y)).Subcomplex)
    {J : Type} (t : Finset J) (B : J → Set Y) (N : ℕ) :
    (totalInclusionLinear U (supportFamilySpecies_le K t B) N).range =
      ⨆ j : {j // j ∈ t}, (actualTotalSupportForget K U (B j.val) N).range := by
  rw [supportFamily_total_image]
  simp only [original_total_support_image]

#print axioms original_supportFamily_row_image
#print axioms original_supportFamily_total_image

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P009Relative
