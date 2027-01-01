import P040ProjectedCapSupportReadback
import P040OriginalCompactProductFamily

/-! Exact original excision for Delta(C) inside the same open tube,
including its natural restriction from the whole diagonal. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8000
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Glue
open DG01 DG01.RationalCap DG07 P040DG06 P040DG06Product
variable (Y : TopCat.{0}) [T2Space Y] (T : Set (Y × Y)) (C : Set Y)

theorem tubeFullSupport_set :
    tubeOffDiagonal Y T ∪ (tubeBaseSupport Y T C)ᶜ =
      Subtype.val ⁻¹' (compactDiagonal C)ᶜ := by
  ext q
  change (q.val.1 ≠ q.val.2 ∨ q.val.1 ∉ C) ↔ q.val ∉ compactDiagonal C
  constructor
  · rintro h ⟨p,hp,he⟩
    rcases h with h|h
    · exact h ((congrArg Prod.fst he).symm.trans (congrArg Prod.snd he))
    · exact h ((congrArg Prod.fst he) ▸ hp)
  · intro h
    by_cases he : q.val.1 = q.val.2
    · right
      intro hc
      exact h ⟨q.val.1,hc,Prod.ext rfl he⟩
    · exact Or.inl he

def tubeSupportAmbient : tubeFullSupportPair Y T C ⟶ PD05.supportPair (compactDiagonal C) :=
  subsetMap (⟨Subtype.val,continuous_subtype_val⟩ : C(T,Y × Y))
    (fun q hq => (show q ∈ Subtype.val ⁻¹' (compactDiagonal C)ᶜ from
      (tubeFullSupport_set Y T C) ▸ hq))

theorem tubeSupportAmbient_isIso (hT : IsOpen T) (hC : IsCompact C)
    (inside : compactDiagonal C ⊆ T) (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (tubeSupportAmbient Y T C) coeff k) := by
  let E : tubeFullSupportPair Y T C ≅
      TopPair.interPair (X:=TopCat.of (Y × Y)) T (compactDiagonal C)ᶜ :=
    eqToIso (congrArg (fun A : Set T => TopPair.ofSubset (X:=TopCat.of T) A)
      (tubeFullSupport_set Y T C))
  have he : tubeSupportAmbient Y T C = E.hom ≫
      TopPair.excisionMap (X:=TopCat.of (Y × Y)) T (compactDiagonal C)ᶜ := by
    apply TopPair.hom_ext_of_fst
    change TopPair.Hom.fst (tubeSupportAmbient Y T C) = TopPair.Hom.fst E.hom ≫
      TopPair.Hom.fst (TopPair.excisionMap (X:=TopCat.of (Y × Y)) T (compactDiagonal C)ᶜ)
    rw [show TopPair.Hom.fst E.hom = 𝟙 (TopCat.of T) from subsetEquality_fst (tubeFullSupport_set Y T C)]
    rfl
  letI : IsIso ((TopPair.singularHomologyFunctor coeff k).map
      (TopPair.excisionMap (X:=TopCat.of (Y × Y)) T (compactDiagonal C)ᶜ)) :=
    TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset
      coeff (X:=TopCat.of (Y × Y)) hT (compactDiagonal_isCompact C hC).isClosed inside k
  change IsIso ((TopPair.singularHomologyFunctor coeff k).map (tubeSupportAmbient Y T C))
  rw [he,Functor.map_comp]
  infer_instance

def tubeSupportIso (hT : IsOpen T) (hC : IsCompact C)
    (inside : compactDiagonal C ⊆ T) (k : ℕ) :
    (relQ (tubeFullSupportPair Y T C)).homology k ≅ PD05.supportH k (compactDiagonal C) := by
  letI := tubeSupportAmbient_isIso Y T C hT hC inside k
  exact asIso (TopPair.singularHomologyMap (tubeSupportAmbient Y T C) coeff k)

open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

theorem compactDiagonal_subset_original (C : Set (doubleTop x d n hn)) :
    compactDiagonal C ⊆ originalDiagonal x d n hn := by
  rintro _ ⟨p,_,rfl⟩
  rfl

theorem tubeSupportAmbient_factor (T : Set (doubleTop x d n hn × doubleTop x d n hn))
    (C : Set (doubleTop x d n hn)) :
    letI := GC01.actualAuxiliaryDouble_hausdorff x d n hn
    tubeRelativeToSupport (doubleTop x d n hn) T C ≫
      tubeSupportAmbient (doubleTop x d n hn) T C =
    tubeToDiagonalPair x d n hn T ≫ PD05.supportRestrictPair (compactDiagonal_subset_original x d n hn C) := by
  letI := GC01.actualAuxiliaryDouble_hausdorff x d n hn
  apply TopPair.hom_ext_of_fst
  rfl

#print axioms tubeSupportAmbient_isIso
#print axioms tubeSupportAmbient_factor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Glue
