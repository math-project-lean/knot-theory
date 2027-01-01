import P009SupportedPacket

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P009SupportedPacket
open SC20Actual AD02Reentry1015 AD03Reentry1023
variable {Y : Type} [TopologicalSpace Y]

def subcomplexChainInclusion {K L : (Singular (Y:=Y)).Subcomplex} (h : K ≤ L) :
    chains K ⟶ chains L :=
  SSet.chainComplexMap (SSet.Subcomplex.homOfLE h) rationalCoeff

theorem subcomplexChainInclusion_comp {K L M : (Singular (Y:=Y)).Subcomplex}
    (h : K ≤ L) (h' : L ≤ M) (q : ℕ) :
    (subcomplexChainInclusion h).f q ≫ (subcomplexChainInclusion h').f q =
      (subcomplexChainInclusion (h.trans h')).f q := by
  apply K.toSSet.chainComplex_hom_ext
  intro s
  simp only [subcomplexChainInclusion, SSet.ι_chainComplexMap_f_assoc,
    SSet.ι_chainComplexMap_f]
  rfl

/-- The chain image of a union of simplex subcomplexes is exactly the sum of
    their original chain images. This proves the actual support-sum quotient
    is retained; it does not replace it by chains in a physical union. -/
theorem subcomplexChainInclusion_iSup_range {J : Type}
    (K : J → (Singular (Y:=Y)).Subcomplex) (L : (Singular (Y:=Y)).Subcomplex)
    (h : ∀ j, K j ≤ L) (q : ℕ) :
    ((subcomplexChainInclusion (iSup_le h)).f q).hom.range =
      ⨆ j, ((subcomplexChainInclusion (h j)).f q).hom.range := by
  let A := ⨆ j, K j
  let Q : Submodule ℚ ((chains L).X q) :=
    ⨆ j, ((subcomplexChainInclusion (h j)).f q).hom.range
  apply le_antisymm
  · have hzero : (subcomplexChainInclusion (iSup_le h)).f q ≫ ModuleCat.ofHom Q.mkQ = 0 := by
      apply A.toSSet.chainComplex_hom_ext
      intro s
      obtain ⟨j, hj⟩ : ∃ j, s.val ∈ (K j).obj (Opposite.op ⦋q⦌) := by
        simpa only [A, Subfunctor.iSup_obj, Set.mem_iUnion] using s.property
      let sj : (K j).toSSet.obj (Opposite.op ⦋q⦌) := ⟨s.val, hj⟩
      have he : A.toSSet.ιChainComplex (R:=rationalCoeff) s ≫
          (subcomplexChainInclusion (iSup_le h)).f q =
          (K j).toSSet.ιChainComplex (R:=rationalCoeff) sj ≫
            (subcomplexChainInclusion (h j)).f q := by
        simp only [subcomplexChainInclusion, SSet.ι_chainComplexMap_f]
        rfl
      rw [← Category.assoc, he, Category.assoc]
      apply ConcreteCategory.hom_ext
      intro r
      change Q.mkQ (((subcomplexChainInclusion (h j)).f q).hom
        (((K j).toSSet.ιChainComplex (R:=rationalCoeff) sj).hom r)) = 0
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact (le_iSup (fun j => ((subcomplexChainInclusion (h j)).f q).hom.range) j)
        ⟨_, rfl⟩
    have he : Q.mkQ.comp ((subcomplexChainInclusion (iSup_le h)).f q).hom = 0 :=
      congrArg ModuleCat.Hom.hom hzero
    have hr := (LinearMap.range_le_ker_iff).mpr he
    simpa only [Submodule.ker_mkQ] using hr
  · apply iSup_le
    intro j
    rintro _ ⟨x, rfl⟩
    refine ⟨((subcomplexChainInclusion (le_iSup K j)).f q).hom x, ?_⟩
    exact ConcreteCategory.congr_hom
      (subcomplexChainInclusion_comp (le_iSup K j) (iSup_le h) q) x

theorem supportFamily_chain_image (K : (Singular (Y:=Y)).Subcomplex)
    {J : Type} (t : Finset J) (B : J → Set Y) (q : ℕ) :
    ((subcomplexChainInclusion (supportFamilySpecies_le K t B)).f q).hom.range =
      ⨆ j : {j // j ∈ t},
        ((subcomplexChainInclusion (show supported K (B j.val) ≤ K from inf_le_left)).f q).hom.range :=
  subcomplexChainInclusion_iSup_range _ K (fun _ => inf_le_left) q

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P009SupportedPacket
