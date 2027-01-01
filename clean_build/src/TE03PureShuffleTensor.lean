import TE03PureShuffleStaircase

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

abbrev shuffleTarget (X Y : TopCat.{0}) (p q : ℕ) : ModuleCat ℚ :=
  (chainComplexQ (actualProduct X Y)).X (p+q)

abbrev shuffleCurryTarget (X Y : TopCat.{0}) (p q : ℕ) : ModuleCat ℚ :=
  ModuleCat.of ℚ (((chainComplexQ Y).X q) →ₗ[ℚ] shuffleTarget X Y p q)

/-- Extend the exact original signed staircase terms linearly in the
right factor, without quotienting out degenerate simplices. -/
def shuffleByLeftGenerator (X Y : TopCat.{0}) (p q : ℕ)
    (a : originalSimplex X p) :
    (chainComplexQ Y).X q ⟶ shuffleTarget X Y p q :=
  Sigma.desc (fun b : originalSimplex Y q =>
    fromCoefficient (shuffleAtUnits X Y a b))

theorem shuffleByLeftGenerator_ι (X Y : TopCat.{0}) (p q : ℕ)
    (a : originalSimplex X p) (b : originalSimplex Y q) :
    (TopCat.toSSet.obj Y).ιChainComplex (R := rationalCoefficient) b ≫
      shuffleByLeftGenerator X Y p q a = fromCoefficient (shuffleAtUnits X Y a b) := by
  simp [shuffleByLeftGenerator, SSet.ιChainComplex]

theorem shuffleByLeftGenerator_unit (X Y : TopCat.{0}) (p q : ℕ)
    (a : originalSimplex X p) (b : originalSimplex Y q) :
    shuffleByLeftGenerator X Y p q a (originalUnit Y b) =
      shuffleAtUnits X Y a b := by
  have h := congrArg
    (fun f : rationalCoefficient ⟶ shuffleTarget X Y p q => f (ULift.up (1:ℚ)))
    (shuffleByLeftGenerator_ι X Y p q a b)
  exact h.trans (fromCoefficient_one _)

/-- The second free-module extension, taking values in actual linear
maps on the right complex. -/
def shuffleCurryMap (X Y : TopCat.{0}) (p q : ℕ) :
    (chainComplexQ X).X p ⟶ shuffleCurryTarget X Y p q :=
  Sigma.desc (fun a : originalSimplex X p =>
    fromCoefficient ((shuffleByLeftGenerator X Y p q a).hom))

theorem shuffleCurryMap_ι (X Y : TopCat.{0}) (p q : ℕ)
    (a : originalSimplex X p) :
    (TopCat.toSSet.obj X).ιChainComplex (R := rationalCoefficient) a ≫
       shuffleCurryMap X Y p q =
     fromCoefficient ((shuffleByLeftGenerator X Y p q a).hom) := by
  simp [shuffleCurryMap, SSet.ιChainComplex]

theorem shuffleCurryMap_unit (X Y : TopCat.{0}) (p q : ℕ)
    (a : originalSimplex X p) :
    shuffleCurryMap X Y p q (originalUnit X a) =
      (shuffleByLeftGenerator X Y p q a).hom := by
  have h := congrArg
    (fun f : rationalCoefficient ⟶ shuffleCurryTarget X Y p q => f (ULift.up (1:ℚ)))
    (shuffleCurryMap_ι X Y p q a)
  exact h.trans (fromCoefficient_one _)

/-- Actual rational tensor map from the original two factor complexes
in bidegree (p,q) to the original literal product complex in degree p+q. -/
def actualShuffleBidegree (X Y : TopCat.{0}) (p q : ℕ) :
    awTarget X Y p q ⟶ shuffleTarget X Y p q :=
  ModuleCat.ofHom (TensorProduct.lift (shuffleCurryMap X Y p q).hom)

/-- Literal product-generator readback on the two original rational
unit simplices; the right side is the verified actual signed sum. -/
theorem actualShuffleBidegree_original_units (X Y : TopCat.{0}) (p q : ℕ)
    (a : originalSimplex X p) (b : originalSimplex Y q) :
    actualShuffleBidegree X Y p q
      (originalUnit X a ⊗ₜ[ℚ] originalUnit Y b) =
      shuffleAtUnits X Y a b := by
  change (TensorProduct.lift (shuffleCurryMap X Y p q).hom)
    (originalUnit X a ⊗ₜ[ℚ] originalUnit Y b) = _
  rw [TensorProduct.lift.tmul, shuffleCurryMap_unit]
  exact shuffleByLeftGenerator_unit X Y p q a b

#print axioms actualShuffleBidegree
#print axioms actualShuffleBidegree_original_units
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
