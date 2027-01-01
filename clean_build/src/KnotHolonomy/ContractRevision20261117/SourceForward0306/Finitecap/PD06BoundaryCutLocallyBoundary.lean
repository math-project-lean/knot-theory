import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ActualClosedCutSquare
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open PD05 GC01 DG01
variable {F : Type} [TopologicalSpace F] [T2Space F] (B K : Set F)
abbrev cutDenom := B ∪ Kᶜ
def boundaryInCut : B → cutDenom B K := fun b => ⟨b.val,Or.inl b.property⟩
def boundaryRegion : Set (cutDenom B K) := Subtype.val ⁻¹' B
def boundaryRegionIso : B ≃ₜ boundaryRegion B K :=
  { toFun := fun b => ⟨boundaryInCut B K b,b.property⟩
    invFun := fun w => ⟨w.val.val,w.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by unfold boundaryInCut;fun_prop
    continuous_invFun := by fun_prop }
theorem boundaryRegion_near (p : B) (inside : p.val ∈ interior K) :
    boundaryInCut B K p ∈ interior (boundaryRegion B K) := by
  let U : Set (cutDenom B K) := Subtype.val ⁻¹' interior K
  have sub : U ⊆ boundaryRegion B K := by
    intro z hz;rcases z.property with hb|hn
    · exact hb
    · exact (hn (interior_subset hz)).elim
  exact interior_maximal sub (isOpen_interior.preimage continuous_subtype_val) inside
def cutLocalInclusion (p : B) : supportPair ({p} : Set B) ⟶ supportPair ({boundaryInCut B K p} : Set (cutDenom B K)) :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨boundaryInCut B K,by unfold boundaryInCut;fun_prop⟩) (fun z hz hh => hz (Subtype.ext (congrArg (fun a : cutDenom B K => a.val) hh)))
theorem localBoundaryCut_isIso (p : B) (inside : p.val ∈ interior K) (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (cutLocalInclusion B K p) coeff k) := by
  let W := TopCat.of (cutDenom B K)
  let S := boundaryRegion B K
  let V : Set W := {boundaryInCut B K p}ᶜ
  let e : supportPair ({p} : Set B) ≅ TopPair.interPair (X:=W) S V :=
    TopPair.ofSubsetIso (boundaryRegionIso B K) (fun z => by
      change z ≠ p ↔ boundaryInCut B K z ≠ boundaryInCut B K p
      constructor
      · exact fun h eq => h (Subtype.ext (congrArg (fun v : cutDenom B K => v.val) eq))
      · exact fun h eq => h (congrArg _ eq))
  let E := TopPair.excisionMap (X:=W) S V
  have fact : e.hom ≫ E = cutLocalInclusion B K p := by apply TopPair.hom_ext_of_fst;rfl
  have cov : interior S ∪ interior V = univ := by
    have op : IsOpen V := isClosed_singleton.isOpen_compl
    rw [op.interior_eq];apply eq_univ_of_forall;intro z
    by_cases eq : z = boundaryInCut B K p
    · exact Or.inl (eq ▸ boundaryRegion_near B K p inside)
    · exact Or.inr eq
  let H := TopPair.singularHomologyFunctor coeff k
  haveI : IsIso (H.map E) := TopPair.isIso_singularHomologyMap_excisionMap coeff _ _ cov k
  change IsIso (H.map (cutLocalInclusion B K p))
  rw [←fact,H.map_comp];infer_instance
#print axioms localBoundaryCut_isIso
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
