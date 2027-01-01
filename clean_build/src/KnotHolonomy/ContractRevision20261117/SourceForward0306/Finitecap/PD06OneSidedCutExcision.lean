import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ActualClosedCutSquare
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open DG01 GC01
variable {X : Type} [TopologicalSpace X] {A V : Set X} (S : Set X)
abbrev innerDenom (A S : Set X) := (Subtype.val ⁻¹' S : Set A)
def cutInclusion (h : A ⊆ V) : TopPair.interPair (X:=TopCat.of X) A S ⟶ TopPair.interPair (X:=TopCat.of X) V S :=
  TopPair.ofSubsetMap (TopCat.ofHom (subsetEmbedding h)) (fun _ hz => hz)
def cutDomainInclusion (h : A ⊆ V) : C(innerDenom A S,innerDenom V S) :=
  ⟨fun a => ⟨subsetEmbedding h a.val,a.property⟩,
    ((subsetEmbedding h).continuous.comp continuous_subtype_val).subtype_mk _⟩
theorem denom_deformation (h : A ⊆ V) (K : C(ScaleTime × V,V))
    (h0 : ∀ u,K (scaleTimeZero,u) = u) (h1 : ∀ u,(K (scaleTimeOne,u)).val ∈ A)
    (hf : ∀ t u,u.val ∈ A → K (t,u) = u) (hs : ∀ t u,u.val ∈ S → (K (t,u)).val ∈ S) :
    ∃ e : ContinuousMap.HomotopyEquiv (innerDenom A S) (innerDenom V S), e.toFun = cutDomainInclusion S h := by
  let i := cutDomainInclusion S h
  let r : C(innerDenom V S,innerDenom A S) := ⟨fun u => ⟨⟨(K (scaleTimeOne,u.val)).val,h1 _⟩,hs _ _ u.property⟩,by fun_prop⟩
  have hl : r.comp i = ContinuousMap.id _ := by
    apply ContinuousMap.ext;intro p;apply Subtype.ext;apply Subtype.ext
    exact congrArg (fun v : V => v.val) (hf scaleTimeOne (subsetEmbedding h p.val) p.val.property)
  let L : C(ScaleTime × innerDenom V S,innerDenom V S) := ⟨fun z => ⟨K (z.1,z.2.val),hs _ _ z.2.property⟩,by fun_prop⟩
  have hr : (ContinuousMap.id _).Homotopy (i.comp r) := ⟨L,fun u => Subtype.ext (h0 u.val),fun _ => rfl⟩
  exact ⟨⟨i,r,hl ▸ ContinuousMap.Homotopic.refl _,ContinuousMap.Homotopic.symm ⟨hr⟩⟩,rfl⟩
theorem oneSided_cut_iso (h : A ⊆ V) (K : C(ScaleTime × V,V))
    (h0 : ∀ u,K (scaleTimeZero,u) = u) (h1 : ∀ u,(K (scaleTimeOne,u)).val ∈ A)
    (hf : ∀ t u,u.val ∈ A → K (t,u) = u) (hs : ∀ t u,u.val ∈ S → (K (t,u)).val ∈ S)
    (cov : interior V ∪ interior S = univ) (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (TopPair.excisionMap (X:=TopCat.of X) A S) coeff k) := by
  let H := TopPair.singularHomologyFunctor coeff k
  let f := cutInclusion S h
  obtain ⟨e,eq⟩ := denom_deformation S h K h0 h1 hf hs
  have a (j : ℕ) : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst f)) coeff j) :=
    absoluteSupportEquiv (verticalEquiv h K h0 h1 hf) j
  have b (j : ℕ) : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd f)) coeff j) := by
    have hh := absoluteSupportEquiv e j; rw [eq] at hh;exact hh
  haveI : IsIso (H.map f) := TopPair.isIso_singularHomologyMap_of_isIso coeff f k (a k) (b k) (fun i _ => a i) (fun i _ => b i)
  let E := TopPair.excisionMap (X:=TopCat.of X) V S
  haveI : IsIso (H.map E) := TopPair.isIso_singularHomologyMap_excisionMap coeff _ _ cov k
  change IsIso (H.map _)
  rw [show TopPair.excisionMap (X:=TopCat.of X) A S = f ≫ E by apply TopPair.hom_ext_of_fst;rfl,H.map_comp]
  infer_instance
#print axioms oneSided_cut_iso
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
