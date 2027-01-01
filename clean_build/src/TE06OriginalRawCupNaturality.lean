import TE06OriginalRawAWCup

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

theorem originalSimplexPush_select {X Y : TopCat.{0}} (f : X ⟶ Y) {r n : ℕ}
    (s : originalSimplex X n) (g : ⦋r⦌ ⟶ ⦋n⦌) :
    selectedSimplex Y (originalSimplexPush f s) g =
      originalSimplexPush f (selectedSimplex X s g) := by
  have h := (TopCat.toSSet.map f).naturality g.op
  exact (congrArg (fun F : (TopCat.toSSet.obj X) _⦋n⦌ ⟶
    (TopCat.toSSet.obj Y) _⦋r⦌ => F s) h).symm

theorem originalRawCup_pull {X Y : TopCat.{0}} (f : X ⟶ Y) (p q : ℕ)
    (a : RationalFunctional Y p) (b : RationalFunctional Y q) :
    originalRationalPull f (p+q) (originalRawCupFunctional Y p q a b) =
      originalRawCupFunctional X p q (originalRationalPull f p a) (originalRationalPull f q b) := by
  let A := originalRationalPull f (p+q) (originalRawCupFunctional Y p q a b)
  let B := originalRawCupFunctional X p q (originalRationalPull f p a) (originalRationalPull f q b)
  have h : (ModuleCat.ofHom A : (chainComplexQ X).X (p+q) ⟶ ModuleCat.of ℚ ℚ) = ModuleCat.ofHom B := by
    apply shuffleOriginalChainHom_ext_units
    intro s
    change A (originalUnit X s) = B (originalUnit X s)
    change originalRawCupFunctional Y p q a b
      ((originalChainPush f).f (p+q) (originalUnit X s)) = _
    rw [originalChainPush_unit, originalRawCup_generator]
    dsimp only [B]
    rw [originalRawCup_generator, originalSimplexPush_select, originalSimplexPush_select]
    change a (originalUnit Y (originalSimplexPush f (selectedSimplex X s (awFront p q)))) *
        b (originalUnit Y (originalSimplexPush f (selectedSimplex X s (awBack p q)))) =
      a ((originalChainPush f).f p (originalUnit X (selectedSimplex X s (awFront p q)))) *
        b ((originalChainPush f).f q (originalUnit X (selectedSimplex X s (awBack p q))))
    rw [originalChainPush_unit, originalChainPush_unit]
  exact congrArg (fun M : (chainComplexQ X).X (p+q) ⟶ ModuleCat.of ℚ ℚ => M.hom) h

theorem originalRawCross_eq_proj_cup (X Y : TopCat.{0}) (p q : ℕ)
    (a : RationalFunctional X p) (b : RationalFunctional Y q) :
    originalRawCrossFunctional X Y p q a b =
      originalRawCupFunctional (actualProduct X Y) p q
        (originalRationalPull (actualProductFst X Y) p a)
        (originalRationalPull (actualProductSnd X Y) q b) := by
  let V := actualProduct X Y
  let A := originalRawCrossFunctional X Y p q a b
  let B := originalRawCupFunctional V p q (originalRationalPull (actualProductFst X Y) p a)
    (originalRationalPull (actualProductSnd X Y) q b)
  have h : (ModuleCat.ofHom A : (chainComplexQ V).X (p+q) ⟶ ModuleCat.of ℚ ℚ) = ModuleCat.ofHom B := by
    apply shuffleOriginalChainHom_ext_units
    intro z
    change A (originalUnit V z) = B (originalUnit V z)
    dsimp only [A,B]
    rw [originalRawCross_generator, originalRawCup_generator,
      originalSimplexPush_select, originalSimplexPush_select]
    change a (originalUnit X (originalSimplexPush (actualProductFst X Y) (selectedSimplex V z (awFront p q)))) *
        b (originalUnit Y (originalSimplexPush (actualProductSnd X Y) (selectedSimplex V z (awBack p q)))) =
      a ((originalChainPush (actualProductFst X Y)).f p (originalUnit V (selectedSimplex V z (awFront p q)))) *
        b ((originalChainPush (actualProductSnd X Y)).f q (originalUnit V (selectedSimplex V z (awBack p q))))
    rw [originalChainPush_unit, originalChainPush_unit]
  exact congrArg (fun M : (chainComplexQ V).X (p+q) ⟶ ModuleCat.of ℚ ℚ => M.hom) h

#print axioms originalSimplexPush_select
#print axioms originalRawCup_pull
#print axioms originalRawCross_eq_proj_cup

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
