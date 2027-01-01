import TE03PureAWActualProductReceiver

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

abbrev awTarget (X Y : TopCat.{0}) (p q : ℕ) : ModuleCat ℚ :=
  ModuleCat.of ℚ (TensorProduct ℚ ((chainComplexQ X).X p) ((chainComplexQ Y).X q))

/-- The map from the original copy of the rational coefficient
object, sending its literal unit to an actual target tensor. -/
def fromCoefficient {N : ModuleCat.{0} ℚ} (v : N) : rationalCoefficient ⟶ N :=
  ModuleCat.ofHom
    { toFun := fun z => z.down • v
      map_add' := by
        intro x y
        change (x.down + y.down) • v = x.down • v + y.down • v
        exact add_smul _ _ _
      map_smul' := by
        intro c x
        change (c * x.down) • v = c • (x.down • v)
        exact mul_smul _ _ _ }

@[simp] theorem fromCoefficient_one {N : ModuleCat.{0} ℚ} (v : N) :
    (fromCoefficient v) (ULift.up (1:ℚ)) = v := by
  change (1:ℚ) • v = v
  exact one_smul ℚ v

/-- Linear extension on the genuine rational singular chains, without
a finite-dimensional assumption or deletion of degenerate simplices. -/
def awBidegreeFrom (X Y : TopCat.{0}) {p q n : ℕ}
    (a : ⦋p⦌ ⟶ ⦋n⦌) (b : ⦋q⦌ ⟶ ⦋n⦌) :
    (chainComplexQ (actualProduct X Y)).X n ⟶ awTarget X Y p q :=
  Sigma.desc (fun s : originalSimplex (actualProduct X Y) n =>
    fromCoefficient (productFaceTensor X Y s a b))

theorem awBidegreeFrom_on_generator (X Y : TopCat.{0}) {p q n : ℕ}
    (a : ⦋p⦌ ⟶ ⦋n⦌) (b : ⦋q⦌ ⟶ ⦋n⦌)
    (s : originalSimplex (actualProduct X Y) n) :
    (TopCat.toSSet.obj (actualProduct X Y)).ιChainComplex (R := rationalCoefficient) s ≫
        awBidegreeFrom X Y a b =
      fromCoefficient (productFaceTensor X Y s a b) := by
  simp [awBidegreeFrom, SSet.ιChainComplex]

def actualAWBidegree (X Y : TopCat.{0}) (p q : ℕ) :
    (chainComplexQ (actualProduct X Y)).X (p+q) ⟶ awTarget X Y p q :=
  awBidegreeFrom X Y (awFront p q) (awBack p q)

/-- The output really is the original product generator front/back
tensor on the literal unit basis of the original input complex. -/
theorem actualAWBidegree_original_unit (X Y : TopCat.{0}) (p q : ℕ)
    (s : originalSimplex (actualProduct X Y) (p+q)) :
    actualAWBidegree X Y p q
        (((TopCat.toSSet.obj (actualProduct X Y)).ιChainComplex
          (R := rationalCoefficient) s) (ULift.up (1:ℚ))) =
      productFaceTensor X Y s (awFront p q) (awBack p q) := by
  have h := awBidegreeFrom_on_generator X Y (awFront p q) (awBack p q) s
  have atOne := congrArg
    (fun f : rationalCoefficient ⟶ awTarget X Y p q => f (ULift.up (1:ℚ))) h
  exact atOne.trans (fromCoefficient_one _)

#print axioms awBidegreeFrom_on_generator
#print axioms actualAWBidegree_original_unit
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
