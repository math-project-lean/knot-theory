import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05NativeSupportSigns
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Limits TopCat TauCeti
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open DG01
variable {X : Type} [TopologicalSpace X]

/-- The union denominator lives in the same native singular carrier as the
actual support intersection pair. Only its small cover is subdivided. -/
abbrev unionDenominator (K L : Set X) := TopCat.of ↥((K ∩ L)ᶜ)
def leftDenominatorOpen (K L : Set X) : Set (unionDenominator K L) :=
  Subtype.val ⁻¹' Kᶜ
def rightDenominatorOpen (K L : Set X) : Set (unionDenominator K L) :=
  Subtype.val ⁻¹' Lᶜ
def denominatorOpenFamily (K L : Set X) : Fin 2 → Set (unionDenominator K L) :=
  ![leftDenominatorOpen K L,rightDenominatorOpen K L]

theorem denominatorOpenFamily_isOpen (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) :
    ∀ i, IsOpen (denominatorOpenFamily K L i) := by
  intro i
  fin_cases i
  · exact hK.isOpen_compl.preimage continuous_subtype_val
  · exact hL.isOpen_compl.preimage continuous_subtype_val

theorem denominatorOpenFamily_cover (K L : Set X) :
    ⋃ i, denominatorOpenFamily K L i = univ := by
  ext p
  simp only [mem_iUnion,Fin.exists_fin_two,denominatorOpenFamily,Matrix.cons_val_zero,
    Matrix.cons_val_one,leftDenominatorOpen,rightDenominatorOpen,mem_preimage,mem_compl_iff,
    mem_univ,iff_true]
  by_cases hK : (p : X) ∈ K
  · exact Or.inr (fun hL => p.property ⟨hK,hL⟩)
  · exact Or.inl hK

abbrev smallUnionDenominator (K L : Set X) :=
  (unionDenominator K L).smallSingularSubcomplex (denominatorOpenFamily K L)

def denominatorHomologyIso (K L : Set X) (hK : IsClosed K) (hL : IsClosed L) (n : ℕ) :
    ((smallUnionDenominator K L).toSSet.chainComplex coeff).homology n ≅
      ((TopCat.toSSet.obj (unionDenominator K L)).chainComplex coeff).homology n :=
  smallSingularHomologyIso coeff _ (denominatorOpenFamily_isOpen K L hK hL)
    (denominatorOpenFamily_cover K L) n

theorem denominatorHomologyIso_hom (K L : Set X)
    (hK : IsClosed K) (hL : IsClosed L) (n : ℕ) :
    (denominatorHomologyIso K L hK hL n).hom = HomologicalComplex.homologyMap
      (SSet.chainComplexMap (smallUnionDenominator K L).ι coeff) n :=
  smallSingularHomologyIso_hom coeff _ _ _ n

#print axioms denominatorHomologyIso
#print axioms denominatorHomologyIso_hom
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
