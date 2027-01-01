import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05NativeSupportSigns
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.Limits.MonoCoprod
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Limits
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open DG01
abbrev QF := (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff

theorem qChainsMap_mono {S T : SSet.{0}} (f : S ⟶ T) [Mono f] :
    Mono (QF.map f) :=
  HomologicalComplex.mono_of_mono_f _ fun _ =>
    inferInstanceAs (Mono ((sigmaConst.obj coeff).map (f.app _)))

abbrev nativePairSES (P : SSetPair.{0}) :=
  ShortComplex.mk (QF.map P.hom) (P.chainComplexπ coeff)
    (P.cokernelCoforkChainComplex coeff).condition

theorem nativePairSES_shortExact (P : SSetPair.{0}) : (nativePairSES P).ShortExact where
  exact := (nativePairSES P).exact_of_g_is_cokernel (P.isColimitCokernelCoforkChainComplex coeff)
  mono_f := qChainsMap_mono P.hom
  epi_g := inferInstance

def nativePairSESMorphism {P T : SSetPair.{0}} (h : P ⟶ T) : nativePairSES P ⟶ nativePairSES T :=
  ShortComplex.homMk (QF.map h.left) (QF.map h.right) (SSetPair.chainComplexMap h coeff)
    (by
      rw [←Functor.map_comp,←Functor.map_comp]
      exact congrArg QF.map h.w)
    (SSetPair.chainComplexπ_naturality coeff h)

theorem nativePair_map_quasiIso {P T : SSetPair.{0}} (h : P ⟶ T)
    (hleft : QuasiIso (QF.map h.left)) (hright : QuasiIso (QF.map h.right)) :
    QuasiIso (SSetPair.chainComplexMap h coeff) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃ (nativePairSESMorphism h)
    (nativePairSES_shortExact P) (nativePairSES_shortExact T) hleft hright

#print axioms nativePairSES_shortExact
#print axioms nativePair_map_quasiIso
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
