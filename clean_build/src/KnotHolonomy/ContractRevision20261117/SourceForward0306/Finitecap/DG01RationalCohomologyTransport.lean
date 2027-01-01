import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01RelativeCochainRestriction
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01

private theorem q_shortExact_splits (S : ShortComplex (ModuleCat.{0} ℚ))
    (hS : S.ShortExact) : Nonempty S.Splitting := by
  have hi := (ModuleCat.mono_iff_injective S.f).mp hS.mono_f
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective S.f.hom
    (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨ShortComplex.Splitting.ofExactOfRetraction S hS.exact
    (ModuleCat.ofHom r) ?_ hS.epi_g⟩
  ext v
  exact DFunLike.congr_fun hr v

private abbrev rationalDual := ((linearYoneda ℚ (ModuleCat.{0} ℚ)).obj values).rightOp

private theorem rationalDual_preservesHomology : rationalDual.PreservesHomology := by
  apply ((Functor.exact_tfae rationalDual).out 1 3).mp
  intro S hS
  obtain ⟨s⟩ := q_shortExact_splits S hS
  exact (s.map rationalDual).shortExact

theorem rational_linearYoneda_quasiIso {K L : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    (f : K ⟶ L) [QuasiIso f] :
    QuasiIso ((TauCeti.ChainComplex.linearYonedaFunctor ℚ values).map f.op) := by
  letI := rationalDual_preservesHomology
  have h := HomologicalComplex.quasiIso_map_of_preservesHomology f rationalDual
  exact (HomologicalComplex.quasiIso_unopFunctor_map_iff
    ((rationalDual.mapHomologicalComplex (ComplexShape.down ℕ)).map f)).mpr h

theorem relativeCohomologyMap_isIso_of_rationalHomology {P Q : TopPair.{0}}
    (f : P ⟶ Q) (h : ∀ k : ℕ, IsIso (TopPair.singularHomologyMap f coeff k)) (k : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := coeff) (k := ℚ) (M := values) f k) := by
  let u := SSetPair.chainComplexMap (TopPair.toSSetPair.map f) coeff
  haveI : QuasiIso u := by
    constructor
    intro n
    first | exact ⟨⟨h n⟩⟩ | exact (quasiIsoAt_iff_isIso_homologyMap u n).mpr (h n)
  haveI : QuasiIso (SSetPair.cochainComplexMap
      (R := coeff) (k := ℚ) (M := values) (TopPair.toSSetPair.map f)) :=
    rational_linearYoneda_quasiIso u
  change IsIso (HomologicalComplex.homologyMap (SSetPair.cochainComplexMap
    (R := coeff) (k := ℚ) (M := values) (TopPair.toSSetPair.map f)) k)
  infer_instance

#print axioms rational_linearYoneda_quasiIso
#print axioms relativeCohomologyMap_isIso_of_rationalHomology
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
