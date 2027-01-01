import KnotHolonomy.ContractRevision20261114.SmallBaseTargetCochainSimplexEvaluation074
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
SOURCE-FIRST / UNBUILT. Four finite absolute scalar-action heads, based
on actual Q003's unchanged Q-evaluation module (source84029d34).

F is any semiring, including R and C. ONE already specified target
T:ModuleCat.u Q carries a Module F T action commuting with its Q action.
These are CONDITIONAL data of an existing target module, not new geometric
SOURCE hypotheses or a claim that arbitrary T has a canonical F action.
The exact stock ModuleCat Hom module already uses these same conditions.
No global scalar instance is introduced, and no Q action on the chain
object is replaced by an F-chain construction.

The actual Q-linear target endomorphism acts by postcomposition; its
readback is the existing target-induced F scalar action on cochain Homs.
Evaluation on the actual lifted1 generator is pointwise F multiplication.
The actual Hom differential commutes in ALL degrees, by precomposition
and associativity, not by another sign or an assumed F-linear differential.

No Hom_F(C_F,E)=Hom_Q(U C_F,U E) identification, freeQ/freeF bridge,
finite-Q-rank condition, relative cokernel/support/eta/cohomology module
factory, varying local system/de Rham/PD or FullContract completion.
All four NEW heads remain unbuilt; actual elaboration/instances/tactics/
generated ALLowners/native binding UNKNOWN. Original SOURCE+1/SAME Raw,
operators/metric/all quantifiers and every old file remain unchanged.
No Lean/import/probe/guard/PC/network/download/transfer/spawn action.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261114.SmallBaseTargetCochainScalarPostcompose074

open CategoryTheory
open KnotHolonomy.Geometry.SurfaceHomology
open SmallBaseTargetCochainSimplexEvaluation074
open scoped Simplicial

universe u v
variable {F : Type v} [Semiring F]
variable (T : ModuleCat.{u} ℚ) [Module F T] [SMulCommClass ℚ F T]

/-- Scalar multiplication on the TARGET as an actual Q-linear morphism.
Only the stated commuting actions are used; no scalar action on chains. -/
def targetScalarEnd (c : F) : T ⟶ T :=
  ModuleCat.ofHom
    { toFun := fun x => c • x
      map_add' := by
        intro x y
        exact smul_add c x y
      map_smul' := by
        intro q x
        exact (smul_comm q c x).symm }

/-- Actual Hom F-module readback: postcomposition is precisely its existing
pointwise TARGET action, not multiplication of rational chain coefficients. -/
theorem cochainScalarPostcompose_eq_smul (X : SSet.{0}) (n : ℕ) (c : F)
    (a : (X.chainComplex rationalCoefficient.{u}).X n ⟶ T) :
    a ≫ targetScalarEnd T c = c • a := by
  apply ModuleCat.hom_ext
  ext x
  rfl

/-- The actual Q003 equivalence intertwines this operation with pointwise
F multiplication on ALL simplex functions. No finite-support hypothesis. -/
theorem simplexValuesLinearEquiv_postcompose_scalar
    (X : SSet.{0}) (n : ℕ) (c : F)
    (a : (X.chainComplex rationalCoefficient.{u}).X n ⟶ T) :
    simplexValuesLinearEquiv X T n (a ≫ targetScalarEnd T c) =
      fun σ => c • simplexValuesLinearEquiv X T n a σ := by
  funext σ
  change (a ≫ targetScalarEnd T c).hom
      ((X.ιChainComplex (R := rationalCoefficient.{u}) σ).hom (ULift.up (1 : ℚ))) =
    c • a.hom
      ((X.ιChainComplex (R := rationalCoefficient.{u}) σ).hom (ULift.up (1 : ℚ)))
  rfl

/-- Actual Hom differential commutes with postcomposition in ALL n,m.
At m=n+1 this is the same alternating-face differential from Q003.
Its F-compatibility is proved, not assumed; no extra degree sign. -/
theorem linearYoneda_d_postcompose_scalar
    (X : SSet.{0}) (n m : ℕ) (c : F)
    (a : (X.chainComplex rationalCoefficient.{u}).X n ⟶ T) :
    (((X.chainComplex rationalCoefficient.{u}).linearYonedaObj ℚ T).d n m).hom
        (a ≫ targetScalarEnd T c) =
      (((X.chainComplex rationalCoefficient.{u}).linearYonedaObj ℚ T).d n m).hom a ≫
        targetScalarEnd T c := by
  calc
    _ = (X.chainComplex rationalCoefficient.{u}).d m n ≫
        (a ≫ targetScalarEnd T c) := by
      exact TauCeti.ChainComplex.linearYonedaObj_d_apply
        (k := ℚ) (Y := T) (X := X.chainComplex rationalCoefficient.{u}) n m
        (a ≫ targetScalarEnd T c)
    _ = ((X.chainComplex rationalCoefficient.{u}).d m n ≫ a) ≫
        targetScalarEnd T c := (Category.assoc _ _ _).symm
    _ = _ := by
      exact congrArg
        (fun b : (X.chainComplex rationalCoefficient.{u}).X m ⟶ T => b ≫ targetScalarEnd T c)
        (TauCeti.ChainComplex.linearYonedaObj_d_apply
          (k := ℚ) (Y := T) (X := X.chainComplex rationalCoefficient.{u}) n m a).symm

end KnotHolonomy.ContractRevision20261114.SmallBaseTargetCochainScalarPostcompose074
