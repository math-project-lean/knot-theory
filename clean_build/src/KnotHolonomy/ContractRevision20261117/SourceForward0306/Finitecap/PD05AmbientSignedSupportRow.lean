import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05AmbientSmallRelativeBridge
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Limits TopCat
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open DG01 DG01.RationalCap
variable {X : Type} [TopologicalSpace X] (K L : Set X)
local notation "D" => ambientSmallDenominator (X:=TopCat.of X) K L
local notation "PK" => qSubsetPair Kᶜ
local notation "PL" => qSubsetPair Lᶜ

def ambientSupportSmallPair : SSetPair.{0} :=
  MorphismProperty.Arrow.mk (D).ι (show Mono (D).ι by infer_instance)

def leftSmallDenomMap : (PK).left ⟶ (D).toSSet :=
  toSmallSingularSubcomplex (X:=TopCat.of X) ![Kᶜ,Lᶜ] (Matrix.cons_val_zero Kᶜ ![Lᶜ]).superset

def rightSmallDenomMap : (PL).left ⟶ (D).toSSet :=
  toSmallSingularSubcomplex (X:=TopCat.of X) ![Kᶜ,Lᶜ]
    ((Matrix.cons_val_one Kᶜ ![Lᶜ]).trans (Matrix.cons_val_zero Lᶜ ![])).superset

def leftSupportToSmall : PK ⟶ ambientSupportSmallPair K L :=
  SSetPair.homMk (leftSmallDenomMap K L) (𝟙 _) (by
    change leftSmallDenomMap K L ≫ (D).ι = (PK).hom ≫ 𝟙 _
    rw [Category.comp_id]
    exact toSmallSingularSubcomplex_ι (X:=TopCat.of X) _ _)

def rightSupportToSmall : PL ⟶ ambientSupportSmallPair K L :=
  SSetPair.homMk (rightSmallDenomMap K L) (𝟙 _) (by
    change rightSmallDenomMap K L ≫ (D).ι = (PL).hom ≫ 𝟙 _
    rw [Category.comp_id]
    exact toSmallSingularSubcomplex_ι (X:=TopCat.of X) _ _)

def smallSupportF :
    supportChains K ⊞ supportChains L ⟶ (ambientSupportSmallPair K L).chainComplex coeff :=
  biprod.desc (SSetPair.chainComplexMap (leftSupportToSmall K L) coeff)
    (SSetPair.chainComplexMap (rightSupportToSmall K L) coeff)

#print axioms leftSupportToSmall
#print axioms rightSupportToSmall
#print axioms smallSupportF
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
