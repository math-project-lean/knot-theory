import P040DG11CoefficientSupportBase

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function CategoryTheory Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11.Coefficient
variable {R : Type} [Ring R] (M : ModuleCat R)
variable {X : Type} [TopologicalSpace X]
theorem nativeHomologyT_as_MV (n : ℕ) (K L : Set X) :
    nativeHomologyT M n K L = (complementUnionHIso M n K L).hom ≫
      TopCat.relativeMayerVietorisToBiprod (C:=ModuleCat R) M (X:=TopCat.of X) Kᶜ Lᶜ n := by
  let G := TopPair.singularHomologyFunctor M n
  let tK : TopPair.ofSubset (X:=TopCat.of X) (Kᶜ ∩ Lᶜ) ⟶ PD05.supportPair K :=
    TopPair.ofSubsetMap (𝟙 (TopCat.of X)) (fun _ hx => hx.1)
  let tL : TopPair.ofSubset (X:=TopCat.of X) (Kᶜ ∩ Lᶜ) ⟶ PD05.supportPair L :=
    TopPair.ofSubsetMap (𝟙 (TopCat.of X)) (fun _ hx => hx.2)
  have eK : (complementUnionIso K L).hom ≫ tK =
      PD05.supportRestrictPair (Set.subset_union_left (s:=K) (t:=L)) := by
    ext <;> rfl
  have eL : (complementUnionIso K L).hom ≫ tL =
      PD05.supportRestrictPair (Set.subset_union_right (s:=K) (t:=L)) := by
    ext <;> rfl
  apply biprod.hom_ext
  · simp only [nativeHomologyT,Category.assoc,biprod.lift_fst,
      TopCat.relativeMayerVietorisToBiprod_fst]
    exact (congrArg G.map eK).symm.trans (G.map_comp _ _)
  · simp only [nativeHomologyT,Category.assoc,biprod.lift_snd,
      TopCat.relativeMayerVietorisToBiprod_snd,Preadditive.comp_neg]
    exact congrArg Neg.neg ((congrArg G.map eL).symm.trans (G.map_comp _ _))

theorem nativeHomologyF_as_MV (n : ℕ) (K L : Set X) :
    nativeHomologyF M n K L ≫ (complementInterHIso M n K L).hom =
      TopCat.relativeMayerVietorisFromBiprod (C:=ModuleCat R) M (X:=TopCat.of X) Kᶜ Lᶜ n := by
  let G := TopPair.singularHomologyFunctor M n
  let fK : PD05.supportPair K ⟶ TopPair.ofSubset (X:=TopCat.of X) (Kᶜ ∪ Lᶜ) :=
    TopPair.ofSubsetMap (𝟙 (TopCat.of X)) (fun _ hx => Or.inl hx)
  let fL : PD05.supportPair L ⟶ TopPair.ofSubset (X:=TopCat.of X) (Kᶜ ∪ Lᶜ) :=
    TopPair.ofSubsetMap (𝟙 (TopCat.of X)) (fun _ hx => Or.inr hx)
  have eK : PD05.supportRestrictPair (Set.inter_subset_left (s:=K) (t:=L)) ≫
      (complementInterIso K L).hom = fK := by ext <;> rfl
  have eL : PD05.supportRestrictPair (Set.inter_subset_right (s:=K) (t:=L)) ≫
      (complementInterIso K L).hom = fL := by ext <;> rfl
  apply biprod.hom_ext'
  · simp only [nativeHomologyF,biprod.inl_desc_assoc,
      TopCat.inl_relativeMayerVietorisFromBiprod]
    exact (G.map_comp _ _).symm.trans (congrArg G.map eK)
  · simp only [nativeHomologyF,biprod.inr_desc_assoc,
      TopCat.inr_relativeMayerVietorisFromBiprod]
    exact (G.map_comp _ _).symm.trans (congrArg G.map eL)

/-- Native relative Mayer--Vietoris with the original complement pair maps.
It applies directly to integral as well as rational coefficients. -/
theorem supportHomologyRow_exact (n : ℕ) (K L : Set X)
    (hK : IsClosed K) (hL : IsClosed L) :
    (supportHomologyRow M n K L).Exact := by
  have E := TopCat.relativeMayerVietoris_exact₂ M (X:=TopCat.of X)
    (U:=Kᶜ) (V:=Lᶜ) hK.isOpen_compl hL.isOpen_compl n
  refine (ShortComplex.exact_iff_of_iso ?_).2 E
  refine ShortComplex.isoMk (complementUnionHIso M n K L) (Iso.refl _)
    (complementInterHIso M n K L) ?_ ?_
  · exact (nativeHomologyT_as_MV M n K L).symm.trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (nativeHomologyF_as_MV M n K L).symm

theorem supportHomologyT_mono_of_overlap_zero (n : ℕ) (K L : Set X)
    (hK : IsClosed K) (hL : IsClosed L)
    (h : Subsingleton (supportH M (n+1) (K ∩ L))) :
    Mono (nativeHomologyT M n K L) := by
  have hz : IsZero ((TopPair.ofSubset (X:=TopCat.of X) (Kᶜ ∪ Lᶜ)).singularHomology M (n+1)) := by
    letI := h
    exact (ModuleCat.isZero_of_subsingleton (supportH M (n+1) (K ∩ L))).of_iso
      (complementInterHIso M (n+1) K L).symm
  letI := TopCat.mono_relativeMayerVietorisToBiprod M (X:=TopCat.of X)
    (U:=Kᶜ) (V:=Lᶜ) hK.isOpen_compl hL.isOpen_compl hz
  rw [nativeHomologyT_as_MV]
  infer_instance

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11.Coefficient
