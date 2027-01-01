import P040DG11SignedSum
import P040DG11CubeCoefficient

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open Coefficient CurrentCoefficients DG01 DG01.RationalCap

section General
variable {R : Type} [Ring R]
variable {C D : ChainComplex (ModuleCat R) ℕ} {V : ModuleCat R}

theorem cocycle_sc_closed (k : ℕ) (a : C.X k ⟶ V) (closed : C.d (k+1) k ≫ a = 0) :
    (C.sc k).f ≫ a = 0 := by
  change C.dTo k ≫ a = 0
  rw [C.dTo_eq (show (ComplexShape.down ℕ).Rel (k+1) k from rfl)]
  simp only [Category.assoc, closed, comp_zero]

def cocycleEvaluation (k : ℕ) (a : C.X k ⟶ V) (closed : C.d (k+1) k ≫ a = 0) :
    C.homology k ⟶ V :=
  chainKronecker (C.sc k) a (cocycle_sc_closed k a closed)

theorem cocycleEvaluation_π (k : ℕ) (a : C.X k ⟶ V) (closed : C.d (k+1) k ≫ a = 0)
    (v : C.cycles k) :
    (cocycleEvaluation k a closed).hom ((C.homologyπ k).hom v) = a.hom ((C.iCycles k).hom v) :=
  ConcreteCategory.congr_hom (chainKronecker_π (C.sc k) a (cocycle_sc_closed k a closed)) v

theorem cocycleEvaluation_cycle (k j : ℕ) (next : (ComplexShape.down ℕ).next k = j)
    (a : C.X k ⟶ V) (closed : C.d (k+1) k ≫ a = 0)
    (c : C.X k) (hc : (C.d k j).hom c = 0) :
    (cocycleEvaluation k a closed).hom
      ((C.homologyπ k).hom (C.moduleCatCyclesMk c j next hc)) = a.hom c := by
  rw [cocycleEvaluation_π,HomologicalComplex.iCycles_moduleCatCyclesMk]

/-- Literal cochain/homology naturality of Kronecker evaluation. -/
theorem cocycleEvaluation_natural (f : C ⟶ D) (k : ℕ) (a : D.X k ⟶ V)
    (closed : D.d (k+1) k ≫ a = 0)
    (pull_closed : C.d (k+1) k ≫ f.f k ≫ a = 0) :
    HomologicalComplex.homologyMap f k ≫ cocycleEvaluation k a closed =
      cocycleEvaluation k (f.f k ≫ a) pull_closed := by
  exact (chainKronecker_natural (C.sc k)
    ((HomologicalComplex.shortComplexFunctor (ModuleCat R) (ComplexShape.down ℕ) k).map f)
    a (cocycle_sc_closed k a closed)).symm

end General

/-- The original rational coefficient value, without the later complex cast. -/
def rationalCoefficientValue : coeff →ₗ[ℚ] ℚ where
  toFun z := z.down
  map_add' := by intro a b; rfl
  map_smul' := by intro a b; rfl

/-- Evaluation of an actual relative rational cocycle on the original
relative homology quotient. -/
def rationalPairEvaluation (P : TopPair.{0}) (a : (dualQ P).X 4)
    (closed : ((dualQ P).d 4 5).hom a = 0) :
    P.singularHomology (C:=ModuleCat ℚ) coeff 4 →ₗ[ℚ] ℚ :=
  rationalCoefficientValue.comp (cocycleEvaluation 4 a closed).hom

theorem rationalPairEvaluation_cycle (P : TopPair.{0}) (a : (dualQ P).X 4)
    (closed : ((dualQ P).d 4 5).hom a = 0)
    (c : (relQ P).X 4) (hc : ((relQ P).d 4 3).hom c = 0) :
    rationalPairEvaluation P a closed
      (((relQ P).homologyπ 4).hom ((relQ P).moduleCatCyclesMk c 3 (by simp) hc)) =
        (a.hom c).down := by
  exact congrArg ULift.down (cocycleEvaluation_cycle 4 3 (by simp) a closed c hc)

/-- Pair-map naturality is the exact identity <u,F_*c>=<F^*u,c>. -/
theorem rationalPairEvaluation_natural {P Q : TopPair.{0}} (f : P ⟶ Q)
    (a : (dualQ Q).X 4) (closed : ((dualQ Q).d 4 5).hom a = 0)
    (c : P.singularHomology (C:=ModuleCat ℚ) coeff 4) :
    rationalPairEvaluation Q a closed ((TopPair.singularHomologyMap f coeff 4).hom c) =
      rationalPairEvaluation P ((pairChainMap f).f 4 ≫ a)
        (P040DG03.pullbackCochain4_closed f a closed) c := by
  exact congrArg ULift.down (ConcreteCategory.congr_hom
    (cocycleEvaluation_natural (pairChainMap f) 4 a closed
      (P040DG03.pullbackCochain4_closed f a closed)) c)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
