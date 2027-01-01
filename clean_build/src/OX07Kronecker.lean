import OX07CochainExtension
import SC24FiniteCupLeibniz

/-! Actual Kronecker descent through the existing chain homology quotient.
This fixes the scalar endpoint to the original homology class, independently
of the representative used by the native integration supplier. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.OX07
open SC24 SC20Actual SC22 CurrentCoefficients

theorem cochainClosed_sc (S : SSet.{0}) (k : ℕ) (a : Cochain S k)
    (ha : cochainD S k a = 0) : ((S.chainComplex rationalCoeff).sc k).f ≫ a = 0 := by
  change (S.chainComplex rationalCoeff).d ((ComplexShape.down ℕ).prev k) k ≫ a = 0
  rw [(ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel (k+1) k from rfl)]
  exact ha

def kronecker (S : SSet.{0}) (k : ℕ) (a : Cochain S k)
    (ha : cochainD S k a = 0) : (S.chainComplex rationalCoeff).homology k ⟶ complexCoeff :=
  chainKronecker ((S.chainComplex rationalCoeff).sc k) a (cochainClosed_sc S k a ha)

theorem kronecker_cycle (S : SSet.{0}) (k : ℕ) (a : Cochain S k)
    (ha : cochainD S k a = 0) (z : (S.chainComplex rationalCoeff).cycles k) :
    (kronecker S k a ha).hom (((S.chainComplex rationalCoeff).homologyπ k).hom z) =
      a.hom (((S.chainComplex rationalCoeff).iCycles k).hom z) :=
  ConcreteCategory.congr_hom
    (chainKronecker_π ((S.chainComplex rationalCoeff).sc k) a (cochainClosed_sc S k a ha)) z

theorem topCup_closed (S : SSet.{0}) (p : Fin 5)
    (a : Cochain S p.val) (b : Cochain S (4-p.val))
    (ha : cochainD S p.val a = 0) (hb : cochainD S (4-p.val) b = 0) :
    cochainD S 4 (topAbsoluteCup S p a b) = 0 := by
  fin_cases p
  · change cochainD S 4 (awCup S 0 4 a b) = 0
    exact finiteCup_closed S 0 4 a b ha hb
  · change cochainD S 4 (awCup S 1 3 a b) = 0
    exact finiteCup_closed S 1 3 a b ha hb
  · change cochainD S 4 (awCup S 2 2 a b) = 0
    exact finiteCup_closed S 2 2 a b ha hb
  · change cochainD S 4 (awCup S 3 1 a b) = 0
    exact finiteCup_closed S 3 1 a b ha hb
  · change cochainD S 4 (awCup S 4 0 a b) = 0
    exact finiteCup_closed S 4 0 a b ha hb

variable {M : Type} [TopologicalSpace M] (N : NativeAtlasData M)

def nativeCycleImage (k : ℕ) (z : ((nativeSSet N).chainComplex rationalCoeff).cycles k) :
    ((ordinarySSet (M := M)).chainComplex rationalCoeff).cycles k :=
  (HomologicalComplex.cyclesMap (SSet.chainComplexMap (nativeInclusion N) rationalCoeff) k).hom z

theorem nativeCycleImage_value (k : ℕ)
    (z : ((nativeSSet N).chainComplex rationalCoeff).cycles k) :
    (((ordinarySSet (M := M)).chainComplex rationalCoeff).iCycles k).hom (nativeCycleImage N k z) =
      ((SSet.chainComplexMap (nativeInclusion N) rationalCoeff).f k).hom
        ((((nativeSSet N).chainComplex rationalCoeff).iCycles k).hom z) :=
  ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (SSet.chainComplexMap (nativeInclusion N) rationalCoeff) k) z

theorem kronecker_nativeCycle (k : ℕ) (a : Cochain (ordinarySSet (M := M)) k)
    (ha : cochainD _ k a = 0)
    (z : ((nativeSSet N).chainComplex rationalCoeff).cycles k) :
    (kronecker _ k a ha).hom
      ((((ordinarySSet (M := M)).chainComplex rationalCoeff).homologyπ k).hom
        (nativeCycleImage N k z)) =
      (cochainPullback (nativeInclusion N) k a).hom
        ((((nativeSSet N).chainComplex rationalCoeff).iCycles k).hom z) := by
  rw [kronecker_cycle,nativeCycleImage_value]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.OX07
