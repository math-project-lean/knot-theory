import P040PublicCapReadback
import P040NormalBoxBaseClass

/-! The actual point support and first-coordinate pair maps in the
original diagonal tube; their excision map is an isomorphism. -/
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
open DG01 DG01.RationalCap DG07 PD03Reentry1024 P040DG06
variable (Y : TopCat.{0}) [T2Space Y] (T : Set (Y × Y))

def tubeOffDiagonal : Set T := {q | q.val.1 ≠ q.val.2}
def tubeOffFirst (p : Y) : Set T := {q | q.val.1 ≠ p}

theorem tubeOffDiagonal_open : IsOpen (tubeOffDiagonal Y T) :=
  (isClosed_eq (continuous_fst.comp continuous_subtype_val)
    (continuous_snd.comp continuous_subtype_val)).isOpen_compl

theorem tubeOffFirst_open (p : Y) : IsOpen (tubeOffFirst Y T p) :=
  (isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const).isOpen_compl

def tubePointFullPair (p : Y) : TopPair.{0} :=
  TopPair.ofSubset (X:=TopCat.of T) (tubeOffDiagonal Y T ∪ tubeOffFirst Y T p)

theorem tubePointFull_support (p : Y) :
    tubeOffDiagonal Y T ∪ tubeOffFirst Y T p =
      Subtype.val ⁻¹' ({(p,p)}ᶜ : Set (Y × Y)) := by
  ext q
  change (q.val.1 ≠ q.val.2 ∨ q.val.1 ≠ p) ↔ q.val ≠ (p,p)
  constructor
  · intro h e
    rcases h with h|h
    · exact h ((congrArg Prod.fst e).trans (congrArg Prod.snd e).symm)
    · exact h (congrArg Prod.fst e)
  · intro h
    by_cases a : q.val.1 = p
    · left
      intro b
      exact h (Prod.ext a (b.symm.trans a))
    · exact Or.inr a

def tubePointAmbient (p : Y) : tubePointFullPair Y T p ⟶ PD05.supportPair ({(p,p)} : Set (Y × Y)) :=
  subsetMap (⟨Subtype.val,continuous_subtype_val⟩ : C(T,Y × Y))
    (by
      intro q hq
      exact (show q ∈ Subtype.val ⁻¹' ({(p,p)}ᶜ : Set (Y × Y)) from
        (tubePointFull_support Y T p) ▸ hq))

theorem subsetEquality_fst {X : TopCat.{0}} {A B : Set X} (h : A = B) :
    TopPair.Hom.fst (eqToHom (congrArg (fun U : Set X => TopPair.ofSubset (X:=X) U) h)) = 𝟙 X := by
  subst B
  rfl

theorem tubePointAmbient_isIso (hT : IsOpen T) (p : Y) (hp : (p,p) ∈ T) (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (tubePointAmbient Y T p) coeff k) := by
  let E : tubePointFullPair Y T p ≅
      TopPair.interPair (X:=TopCat.of (Y × Y)) T ({(p,p)}ᶜ) :=
    eqToIso (congrArg (fun A : Set T => TopPair.ofSubset (X:=TopCat.of T) A)
      (tubePointFull_support Y T p))
  have h : tubePointAmbient Y T p = E.hom ≫
      TopPair.excisionMap (X:=TopCat.of (Y × Y)) T ({(p,p)}ᶜ) := by
    apply TopPair.hom_ext_of_fst
    change TopPair.Hom.fst (tubePointAmbient Y T p) = TopPair.Hom.fst E.hom ≫
      TopPair.Hom.fst (TopPair.excisionMap (X:=TopCat.of (Y × Y)) T ({(p,p)}ᶜ))
    rw [show TopPair.Hom.fst E.hom = 𝟙 (TopCat.of T) from subsetEquality_fst (tubePointFull_support Y T p)]
    rfl
  letI : IsIso ((TopPair.singularHomologyFunctor coeff k).map
      (TopPair.excisionMap (X:=TopCat.of (Y × Y)) T ({(p,p)}ᶜ))) :=
    TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset
    coeff (X:=TopCat.of (Y × Y)) (U:=T) (K:={(p,p)}) hT isClosed_singleton
    (singleton_subset_iff.mpr hp) k
  change IsIso ((TopPair.singularHomologyFunctor coeff k).map (tubePointAmbient Y T p))
  rw [h,Functor.map_comp]
  infer_instance

def tubeRelativeFull (p : Y) : tubeDiagonalPair T ⟶ tubePointFullPair Y T p :=
  TopPair.ofSubsetMap (𝟙 (TopCat.of T)) subset_union_left

def tubeAmbientPoint (p : Y) : tubeDiagonalPair T ⟶ PD05.supportPair ({(p,p)} : Set (Y × Y)) :=
  subsetMap (⟨Subtype.val,continuous_subtype_val⟩ : C(T,Y × Y)) (by
    intro q hq he
    exact hq ((congrArg Prod.fst he).trans (congrArg Prod.snd he).symm))

theorem tubeRelativeFull_factor (p : Y) :
    tubeRelativeFull Y T p ≫ tubePointAmbient Y T p = tubeAmbientPoint Y T p := by
  ext <;> rfl

def tubePointFirst (p : Y) :
    TopPair.ofSubset (X:=TopCat.of T) (tubeOffFirst Y T p) ⟶ PD05.supportPair ({p} : Set Y) :=
  TopPair.ofSubsetMap (tubeFirst T) (fun _ h => h)

theorem tubePointFirst_forget (p : Y) :
    forgetChain (TopPair.ofSubset (X:=TopCat.of T) (tubeOffFirst Y T p)) ≫
      pairChainMap (tubePointFirst Y T p) =
    qPush (tubeFirst T) ≫ forgetChain (PD05.supportPair ({p} : Set Y)) := by
  apply HomologicalComplex.Hom.ext
  funext k
  exact (pairπ_natural_f (tubePointFirst Y T p) k).symm

#print axioms tubePointAmbient_isIso
#print axioms tubePointFirst_forget
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG06Glue
