import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
import KnotHolonomy.Topology.CircleFundamentalGroup

/-! Actual integral singular H1 and the positive Circle character.
The coefficient is literally ModuleCat.of Z Z, as in the public Hurewicz
chain complex.  No path-connectedness of an arbitrary target is assumed.
The original rational SOURCE coefficient/functor is not redefined. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open CategoryTheory AlgebraicTopology

namespace KnotHolonomy.ContractRevision20261109.SourceIntegralHurewicz
open TauCeti TauCeti.HurewiczOne
open KnotHolonomy.Topology.CircleFundamentalGroup

abbrev integralCoefficient : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

abbrev integralHomologyFunctor (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj integralCoefficient

abbrev integralH1 (X : TopCat.{0}) : ModuleCat.{0} ℤ :=
  (integralHomologyFunctor 1).obj X

def integralHurewiczValue (X : TopCat.{0}) (x : X) (g : FundamentalGroup X x) : integralH1 X :=
  H₁AddEquivHomology X (hurewiczAb x (Additive.ofMul (Abelianization.of g)))

def integralHurewicz (X : TopCat.{0}) (x : X) :
    FundamentalGroup X x →* Multiplicative (integralH1 X) where
  toFun g := Multiplicative.ofAdd (integralHurewiczValue X x g)
  map_one' := by
    change Multiplicative.ofAdd (H₁AddEquivHomology X
      (hurewiczAb x (Additive.ofMul (Abelianization.of 1)))) = 1
    rw [map_one]
    change Multiplicative.ofAdd (H₁AddEquivHomology X (hurewiczAb x 0)) = 1
    rw [map_zero, map_zero]
    rfl
  map_mul' a b := by
    change Multiplicative.ofAdd (H₁AddEquivHomology X
      (hurewiczAb x (Additive.ofMul (Abelianization.of (a * b))))) = _
    rw [map_mul]
    change Multiplicative.ofAdd (H₁AddEquivHomology X
      (hurewiczAb x (Additive.ofMul (Abelianization.of a) +
        Additive.ofMul (Abelianization.of b)))) = _
    rw [map_add, map_add]
    rfl

theorem integralHurewicz_naturality {X Y : TopCat.{0}} (f : X ⟶ Y)
    (x : X) (g : FundamentalGroup X x) :
    ((integralHomologyFunctor 1).map f) (integralHurewiczValue X x g) =
      integralHurewiczValue Y (f x) (FundamentalGroup.map f.hom x g) := by
  change (HomologicalComplex.homologyMap ((singularChains ℤ).map f) 1).hom
    (H₁AddEquivHomology X (hurewiczAb x (Additive.ofMul (Abelianization.of g)))) = _
  simpa only [toMul_ofMul, Abelianization.map_of, integralHurewiczValue] using
    homologyMap_H₁AddEquivHomology_hurewiczAb f (Additive.ofMul (Abelianization.of g))

theorem integralHurewiczValue_loop (X : TopCat.{0}) {x : X} (γ : Path x x) :
    integralHurewiczValue X x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      H₁AddEquivHomology X (loopClass γ) := by
  unfold integralHurewiczValue
  rw [hurewiczAb_ofMul_of_mk]

def circleIntegralValue : integralH1 (TopCat.of Circle) →+ ℤ :=
  (MonoidHom.toAdditiveLeft (Abelianization.lift circlePi1EquivInt.toMonoidHom)).comp
    (hurewiczHomologyAddEquiv (X := TopCat.of Circle) (1 : Circle)).symm.toAddMonoidHom

theorem circleIntegralValue_hurewicz (g : FundamentalGroup Circle (1 : Circle)) :
    circleIntegralValue (integralHurewiczValue (TopCat.of Circle) 1 g) =
      Multiplicative.toAdd (circlePi1EquivInt g) := by
  change (MonoidHom.toAdditiveLeft (Abelianization.lift circlePi1EquivInt.toMonoidHom))
    ((hurewiczHomologyAddEquiv (X := TopCat.of Circle) (1 : Circle)).symm
      (H₁AddEquivHomology (TopCat.of Circle)
        (hurewiczAb (1 : Circle) (Additive.ofMul (Abelianization.of g))))) = _
  rw [← hurewiczHomologyAddEquiv_apply, AddEquiv.symm_apply_apply]
  simp

theorem circleIntegralValue_positive :
    circleIntegralValue (integralHurewiczValue (TopCat.of Circle) 1 positiveClass) = 1 := by
  rw [circleIntegralValue_hurewicz, positive_generator_normalization]
  rfl

#print axioms integralHurewicz
#print axioms integralHurewicz_naturality
#print axioms circleIntegralValue_positive
end KnotHolonomy.ContractRevision20261109.SourceIntegralHurewicz
