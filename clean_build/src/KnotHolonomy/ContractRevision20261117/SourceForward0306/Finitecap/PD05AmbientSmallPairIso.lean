import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05AmbientSignedSupportRow
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Limits TopCat
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open DG01
variable {X : Type} [TopologicalSpace X] (K L : Set X)
local notation "P" => smallIntersectionPair K L
local notation "Q" => ambientSupportSmallPair K L
local notation "D" => ambientSmallDenominator (X:=TopCat.of X) K L

private theorem ambientDenominatorIso_exists :
    ∃ e : (P).left ≅ (D).toSSet, e.hom ≫ (D).ι = (P).hom := by
  rw [← smallDenominator_ambientRange K L]
  exact ⟨asIso (SSet.Subcomplex.toRange (P).hom),SSet.Subcomplex.toRange_ι (P).hom⟩

def ambientDenominatorIso : (P).left ≅ (D).toSSet :=
  (ambientDenominatorIso_exists K L).choose

theorem ambientDenominatorIso_ι :
    (ambientDenominatorIso K L).hom ≫ (D).ι = (P).hom :=
  (ambientDenominatorIso_exists K L).choose_spec

/-- The ambient open-small denominator and the small subcomplex in the
full denominator specify the same relative support pairs, over identity. -/
def ambientSupportPairIso : P ≅ Q where
  hom := SSetPair.homMk (ambientDenominatorIso K L).hom (𝟙 _) (by
    exact (ambientDenominatorIso_ι K L).trans (Category.comp_id ((P).hom)).symm)
  inv := SSetPair.homMk (ambientDenominatorIso K L).inv (𝟙 _) (by
    let e := ambientDenominatorIso K L
    have h := ambientDenominatorIso_ι K L
    change e.inv ≫ (P).hom = (D).ι ≫ 𝟙 (TopCat.toSSet.obj (TopCat.of X))
    calc
      e.inv ≫ (P).hom = e.inv ≫ e.hom ≫ (D).ι := congrArg (fun m => e.inv ≫ m) h.symm
      _ = (D).ι := Iso.inv_hom_id_assoc e (D).ι
      _ = _ := (Category.comp_id ((D).ι)).symm)
  hom_inv_id := by ext <;> simp [SSetPair.homMk]
  inv_hom_id := by ext <;> simp [SSetPair.homMk]

def actualAmbientSupportHomologyIso (hK : IsClosed K) (hL : IsClosed L) (n : ℕ) :
    ((Q).chainComplex coeff).homology n ≅ supportH n (K ∩ L) :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso
    (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff).mapIso
      (ambientSupportPairIso K L)).symm ≪≫ actualRelativeSubdivisionIso K L hK hL n

#print axioms ambientSupportPairIso
#print axioms actualAmbientSupportHomologyIso
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
