import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD07Normalization

/-! The actual topological standard simplex supplies a fixed universal
singular chain for the normalization homotopy.  Every singular simplex is
handled by its literal continuous map out of that simplex. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2500
set_option maxHeartbeats 1500000

open CategoryTheory Convexity
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD07.UniversalSingular

open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass
open Normalization

/-- The actual standard topological simplex used by the original singular
functor, with its original topology. -/
def standardTop (n : ℕ) : TopCat.{0} := TopCat.of (StdSimplex ℝ (Fin (n + 1)))

/-- Its identity continuous simplex, as an original singular generator. -/
def identitySimplex (n : ℕ) : (TopCat.toSSet.obj (standardTop n)) _⦋n⦌ :=
  singularSimplex (ContinuousMap.id (StdSimplex ℝ (Fin (n + 1))))

/-- The original continuous map corresponding to the original singular
simplex.  No replacement generator is introduced. -/
def realization (X : TopCat.{0}) (n : ℕ) (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    standardTop n ⟶ X :=
  TopCat.ofHom ((TopCat.toSSetObjEquiv X (Opposite.op ⦋n⦌)) s)

theorem identitySimplex_push (X : TopCat.{0}) (n : ℕ)
    (σ : C(StdSimplex ℝ (Fin (n + 1)), X)) :
    (TopCat.toSSet.map (TopCat.ofHom σ : standardTop n ⟶ X)).app (Opposite.op ⦋n⦌)
        (identitySimplex n) = singularSimplex σ := by
  rfl

theorem identitySimplex_realization (X : TopCat.{0}) (n : ℕ)
    (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.map (realization X n s)).app (Opposite.op ⦋n⦌)
        (identitySimplex n) = s := by
  change (TopCat.toSSetObjEquiv X (Opposite.op ⦋n⦌)).symm
    ((TopCat.toSSetObjEquiv X (Opposite.op ⦋n⦌)) s) = s
  exact Equiv.symm_apply_apply _ _

/-- Fixed universal singular chain operator on the actual topological
standard simplex.  Its construction uses the explicit degeneracy homotopy. -/
def universalSingularHMap (n : ℕ) :
    rationalCoefficient ⟶ (chainComplexQ (standardTop n)).X (n + 1) :=
  (TopCat.toSSet.obj (standardTop n)).ιChainComplex (identitySimplex n) ≫
    H (TopCat.toSSet.obj (standardTop n)) n (n + 1)

/-- The fixed universal chain with the original coefficient `1 : ULift ℚ`. -/
def universalSingularH (n : ℕ) : (chainComplexQ (standardTop n)).X (n + 1) :=
  universalSingularHMap n (ULift.up (1 : ℚ))

/-- Every original singular generator obtains its H-image by the literal
continuous pushforward of the fixed universal singular chain. -/
theorem H_on_singularSimplex (X : TopCat.{0}) (n : ℕ)
    (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex s ≫ H (TopCat.toSSet.obj X) n (n + 1) =
      universalSingularHMap n ≫
        (SSet.chainComplexMap (TopCat.toSSet.map (realization X n s)) rationalCoefficient).f
          (n + 1) := by
  unfold universalSingularHMap
  rw [Category.assoc,
    ← H_naturality (X := TopCat.toSSet.obj (standardTop n))
      (Y := TopCat.toSSet.obj X) (TopCat.toSSet.map (realization X n s)) n (n + 1),
    ← Category.assoc, SSet.ι_chainComplexMap_f, identitySimplex_realization]

/-- The same equality on actual rational chains, evaluated at the original
unit coefficient. -/
theorem H_on_singularUnit (X : TopCat.{0}) (n : ℕ)
    (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    H (TopCat.toSSet.obj X) n (n + 1)
        ((TopCat.toSSet.obj X).ιChainComplex (R := rationalCoefficient) s (ULift.up (1 : ℚ))) =
      (SSet.chainComplexMap (TopCat.toSSet.map (realization X n s)) rationalCoefficient).f
        (n + 1) (universalSingularH n) :=
  congrArg (fun L : rationalCoefficient ⟶ (chainComplexQ X).X (n + 1) =>
    L (ULift.up (1 : ℚ))) (H_on_singularSimplex X n s)

/-- A direct continuous-map form of the universal construction. -/
theorem H_on_continuousSimplex (X : TopCat.{0}) (n : ℕ)
    (σ : C(StdSimplex ℝ (Fin (n + 1)), X)) :
    (TopCat.toSSet.obj X).ιChainComplex (singularSimplex σ) ≫
        H (TopCat.toSSet.obj X) n (n + 1) =
      universalSingularHMap n ≫
        (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom σ : standardTop n ⟶ X))
          rationalCoefficient).f (n + 1) := by
  exact H_on_singularSimplex X n (singularSimplex σ)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD07.UniversalSingular
