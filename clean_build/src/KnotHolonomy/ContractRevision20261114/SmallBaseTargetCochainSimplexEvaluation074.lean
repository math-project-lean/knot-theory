import KnotHolonomy.Geometry.SurfaceHomology
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import TauCeti.Algebra.Homology.LinearYoneda
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Basic.UnivLE
import Mathlib.Logic.Small.Defs
import Mathlib.Tactic

/-!
SOURCE-FIRST REPAIR003 / UNBUILT. Same three full Q-side statements.
Original88da and repair002 remain unchanged. Parent47723 actual RC1
left two cofan-fac rewrite mismatches: categorical iota and cofan inj
were not folded alike under implicit transparency. This variant changes
ONLY those proof presentations to the actual cofan inj/desc composite.
All explicit .hom and named-record-field fixes from002 remain. No new
execution/check result is claimed; only parent may rerun Lean.
SSet has space universe0, while literal Runit.u=ULift.uQ and arbitrary
T:ModuleCat.uQ have independent carrier universeu. The actual Hom cochain
module is identified with ALL simplex-to-T functions, by evaluation on the
actual summand's lifted1 and the supplied PUBLIC coproduct extension.

No new cochain model/equivalence/Injective/nonempty/finite-rank SOURCE
premise is added. Every degree0 and unnormalized degenerate simplex is
retained. The inverse extends whole rank-one summand maps; equality is
proved by the actual cofan fac and chainComplex_hom_ext, not just a bare
assertion that one point determines an unexplained map.

The other two heads give actual simplicial-map naturality and the actual
linearYonedaObj differential/alternating-face readback, with INTEGER signs
and no extra degree sign. Relative/F-linear/colimit/deck-sector/PD factories
are subsequent finite nodes, not implemented by these three declarations.
Actual elaboration/tactics/instances/generated ALLowners/native coherence
remain UNKNOWN. No Lean/import/guard/probe/PC/network/download/transfer.
Old sources, ordinary055, SAME Raw/all SOURCE quantifiers/+1 unchanged.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261114.SmallBaseTargetCochainSimplexEvaluation074

open CategoryTheory CategoryTheory.Limits
open KnotHolonomy.Geometry.SurfaceHomology
open scoped Simplicial BigOperators

universe u

/-- Actual Hom cochains, not a caller-supplied replacement model. -/
def simplexValuesLinearEquiv (X : SSet.{0}) (T : ModuleCat.{u} ℚ) (n : ℕ) :
    ((X.chainComplex rationalCoefficient.{u}).X n ⟶ T) ≃ₗ[ℚ]
      (X _⦋n⦌ → T) := by
  let R : ModuleCat.{u} ℚ := rationalCoefficient.{u}
  let e : R := ULift.up (1 : ℚ)
  let ev : ((X.chainComplex R).X n ⟶ T) → (X _⦋n⦌ → T) :=
    fun a σ => a.hom ((X.ιChainComplex (R := R) σ).hom e)
  let summand (f : X _⦋n⦌ → T) (σ : X _⦋n⦌) : R ⟶ T :=
    ModuleCat.ofHom
      { toFun := fun r => r.down • f σ
        map_add' := by
          intro r s
          change (r.down + s.down) • f σ = r.down • f σ + s.down • f σ
          exact add_smul r.down s.down (f σ)
        map_smul' := by
          intro q r
          change (q * r.down) • f σ = q • (r.down • f σ)
          exact mul_smul q r.down (f σ) }
  let inv : (X _⦋n⦌ → T) → ((X.chainComplex R).X n ⟶ T) :=
    fun f => Cofan.IsColimit.desc (X.isColimitChainComplexXCofan R n) (summand f)
  exact
    { toFun := ev
      invFun := inv
      map_add' := by
        intro a b
        funext σ
        rfl
      map_smul' := by
        intro q a
        funext σ
        rfl
      left_inv := by
        intro a
        apply SSet.chainComplex_hom_ext
        intro σ
        change Cofan.inj (X.chainComplexXCofan R n) σ ≫
            Cofan.IsColimit.desc (X.isColimitChainComplexXCofan R n) (summand (ev a)) =
          X.ιChainComplex (R := R) σ ≫ a
        rw [Cofan.IsColimit.fac]
        ext r
        change r.down • a.hom ((X.ιChainComplex (R := R) σ).hom e) =
          a.hom ((X.ιChainComplex (R := R) σ).hom r)
        have hr : r.down • e = r := by
          apply ULift.ext
          change r.down * (1 : ℚ) = r.down
          exact mul_one r.down
        calc
          r.down • a.hom ((X.ιChainComplex (R := R) σ).hom e) =
              a.hom (r.down • ((X.ιChainComplex (R := R) σ).hom e)) :=
            (a.hom.map_smul _ _).symm
          _ = a.hom ((X.ιChainComplex (R := R) σ).hom (r.down • e)) :=
            congrArg a.hom ((X.ιChainComplex (R := R) σ).hom.map_smul _ _).symm
          _ = a.hom ((X.ιChainComplex (R := R) σ).hom r) :=
            congrArg (fun t : R => a.hom ((X.ιChainComplex (R := R) σ).hom t)) hr
      right_inv := by
        intro f
        funext σ
        change (Cofan.inj (X.chainComplexXCofan R n) σ ≫
          Cofan.IsColimit.desc (X.isColimitChainComplexXCofan R n) (summand f)).hom e = f σ
        rw [Cofan.IsColimit.fac]
        change (1 : ℚ) • f σ = f σ
        exact one_smul ℚ (f σ) }

/-- Actual chain pullback is simplex postcomposition on the SAME values. -/
theorem simplexValuesLinearEquiv_naturality
    {X Y : SSet.{0}} (f : X ⟶ Y) (T : ModuleCat.{u} ℚ) (n : ℕ)
    (a : (Y.chainComplex rationalCoefficient.{u}).X n ⟶ T) :
    simplexValuesLinearEquiv X T n
        ((SSet.chainComplexMap f rationalCoefficient.{u}).f n ≫ a) =
      fun σ => simplexValuesLinearEquiv Y T n a (f.app _ σ) := by
  funext σ
  change (X.ιChainComplex (R := rationalCoefficient.{u}) σ ≫
      (SSet.chainComplexMap f rationalCoefficient.{u}).f n ≫ a).hom
        (ULift.up (1 : ℚ)) =
    (Y.ιChainComplex (R := rationalCoefficient.{u}) (f.app _ σ) ≫ a).hom
      (ULift.up (1 : ℚ))
  rw [← Category.assoc, SSet.ι_chainComplexMap_f]

/-- The PUBLIC actual Hom differential is precomposition, then the PUBLIC
alternating boundary evaluates with exactly its integer signs. -/
theorem simplexValuesLinearEquiv_d
    (X : SSet.{0}) (T : ModuleCat.{u} ℚ) (n : ℕ)
    (a : (X.chainComplex rationalCoefficient.{u}).X n ⟶ T) :
    simplexValuesLinearEquiv X T (n + 1)
        (((X.chainComplex rationalCoefficient.{u}).linearYonedaObj ℚ T).d n (n + 1) a) =
      fun σ => ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        simplexValuesLinearEquiv X T n a (X.δ i σ) := by
  funext σ
  let R : ModuleCat.{u} ℚ := rationalCoefficient.{u}
  let e : R := ULift.up (1 : ℚ)
  have hb : ((X.chainComplex R).d (n + 1) n).hom
        ((X.ιChainComplex (R := R) σ).hom e) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        (X.ιChainComplex (R := R) (X.δ i σ)).hom e := by
    have h := SSet.ιChainComplex_d (C := ModuleCat.{u} ℚ) (X := X) (R := R) σ
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum,
      ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply] using
      congrArg (fun k : R ⟶ (X.chainComplex R).X n => k.hom e) h
  let b : (X.chainComplex R).X (n + 1) ⟶ T :=
    (((X.chainComplex R).linearYonedaObj ℚ T).d n (n + 1)).hom a
  have hd : b = (X.chainComplex R).d (n + 1) n ≫ a := by
    dsimp only [b]
    exact TauCeti.ChainComplex.linearYonedaObj_d_apply
      (k := ℚ) (Y := T) (X := X.chainComplex R) n (n + 1) a
  change b.hom ((X.ιChainComplex (R := R) σ).hom e) =
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
      a.hom ((X.ιChainComplex (R := R) (X.δ i σ)).hom e)
  rw [hd]
  change a.hom (((X.chainComplex R).d (n + 1) n).hom
        ((X.ιChainComplex (R := R) σ).hom e)) =
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
      a.hom ((X.ιChainComplex (R := R) (X.δ i σ)).hom e)
  rw [hb]
  simp only [map_sum, map_zsmul]

end KnotHolonomy.ContractRevision20261114.SmallBaseTargetCochainSimplexEvaluation074
