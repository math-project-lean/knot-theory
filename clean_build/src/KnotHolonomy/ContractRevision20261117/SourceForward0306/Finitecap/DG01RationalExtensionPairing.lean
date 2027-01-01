import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01ForgetSupportCap
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.Opposite
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Over the retained rational coefficient category, an actual relative-chain
quasi-isomorphism dualizes naturally to the existing relative cochains.
Exactness here is proved because short exact sequences of rational vector
spaces split, not assumed as an extra geometric or cohomological axiom. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap

private theorem q_shortExact_splits (S : ShortComplex (ModuleCat.{0} ℚ))
    (hS : S.ShortExact) : Nonempty S.Splitting := by
  have hi := (ModuleCat.mono_iff_injective S.f).mp hS.mono_f
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective S.f.hom
    (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨ShortComplex.Splitting.ofExactOfRetraction S hS.exact
    (ModuleCat.ofHom r) ?_ hS.epi_g⟩
  ext v
  exact DFunLike.congr_fun hr v

private abbrev rationalDual := ((linearYoneda ℚ (ModuleCat.{0} ℚ)).obj coeff).rightOp

private theorem rationalDual_preservesHomology : rationalDual.PreservesHomology := by
  apply ((Functor.exact_tfae rationalDual).out 1 3).mp
  intro S hS
  obtain ⟨s⟩ := q_shortExact_splits S hS
  exact (s.map rationalDual).shortExact

theorem rational_linearYoneda_quasiIso {K L : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    (f : K ⟶ L) [QuasiIso f] :
    QuasiIso ((TauCeti.ChainComplex.linearYonedaFunctor ℚ coeff).map f.op) := by
  letI := rationalDual_preservesHomology
  have h := HomologicalComplex.quasiIso_map_of_preservesHomology f rationalDual
  exact (HomologicalComplex.quasiIso_unopFunctor_map_iff
    ((rationalDual.mapHomologicalComplex (ComplexShape.down ℕ)).map f)).mpr h

theorem relativeCohomologyMap_isIso_of_rationalHomology {P Q : TopPair.{0}}
    (f : P ⟶ Q) (h : ∀ k : ℕ, IsIso (TopPair.singularHomologyMap f coeff k)) (k : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := coeff) f k) := by
  let u := SSetPair.chainComplexMap (TopPair.toSSetPair.map f) coeff
  haveI : QuasiIso u := by
    constructor
    intro n
    first | exact ⟨⟨h n⟩⟩ | exact (quasiIsoAt_iff_isIso_homologyMap u n).mpr (h n)
  haveI : QuasiIso (SSetPair.cochainComplexMap
      (R := coeff) (k := ℚ) (M := coeff) (TopPair.toSSetPair.map f)) :=
    rational_linearYoneda_quasiIso u
  change IsIso (HomologicalComplex.homologyMap (SSetPair.cochainComplexMap
    (R := coeff) (k := ℚ) (M := coeff) (TopPair.toSSetPair.map f)) k)
  infer_instance


open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def originalRationalCohIso (j : ℕ) := by
  let F := HomologicalComplex.homologyMap (relCochainMap (actualFirstCopyPair x d n hn)) j
  letI : IsIso F := relativeCohomologyMap_isIso_of_rationalHomology _ (original_relative_homology_iso x d n hn) j
  exact asIso F

abbrev extendRationalH2 :=
  (originalRationalCohIso x d n hn 2).inv ≫ HomologicalComplex.homologyMap (forgetQ (actualDoublePair x d n hn)) 2

abbrev exciseH4 :=
  HomologicalComplex.homologyMap (forgetChain (actualDoublePair x d n hn)) 4 ≫ (originalFirstCopyHomologyIso x d n hn 4).inv

/-- Unconditional first-copy cap formula on the actual cap-relative rational H² and
absolute H₄ of its double. Only the specific fundamental-class comparison is left. -/
theorem original_extended_abs_cap (A : (dualQ (actualCapPair x d n hn)).homology 2)
    (Z : (awQChains (doubleTop x d n hn)).homology 4) :
    Absolute.capH24 (doubleTop x d n hn) ((extendRationalH2 x d n hn).hom A) Z =
    (HomologicalComplex.homologyMap (firstCopyChain x d n hn) 2).hom
      (capH24 (actualCapPair x d n hn) A ((exciseH4 x d n hn).hom Z)) := by
  let E := originalRationalCohIso x d n hn 2
  have h := original_double_abs_cap_excised x d n hn (E.inv.hom A) Z
  have hb : E.hom.hom (E.inv.hom A) = A := ConcreteCategory.congr_hom E.inv_hom_id A
  let t := (exciseH4 x d n hn).hom Z
  let result := fun a => (HomologicalComplex.homologyMap (firstCopyChain x d n hn) 2).hom
    (capH24 (actualCapPair x d n hn) a t)
  exact h.trans (congrArg result hb)

#print axioms originalRationalCohIso
#print axioms original_extended_abs_cap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
