import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09LocalHomology
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD07
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.Opposite
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09

/-- Every short exact sequence in the original rational coefficient category
splits.  No finite-dimensionality or topological premise is used. -/
theorem rational_shortExact_splits (S : ShortComplex (ModuleCat.{0} ℚ))
    (hS : S.ShortExact) : Nonempty S.Splitting := by
  have hi := (ModuleCat.mono_iff_injective S.f).mp hS.mono_f
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective S.f.hom
    (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨ShortComplex.Splitting.ofExactOfRetraction S hS.exact
    (ModuleCat.ofHom r) ?_ hS.epi_g⟩
  ext v
  exact DFunLike.congr_fun hr v

/-- The same algebraic dual functor that defines the original rational
singular cochain complex. -/
abbrev rationalDual :=
  ((linearYoneda ℚ (ModuleCat.{0} ℚ)).obj DG01.coeff).rightOp

theorem rationalDual_preservesHomology : rationalDual.PreservesHomology := by
  apply ((Functor.exact_tfae rationalDual).out 1 3).mp
  intro S hS
  obtain ⟨s⟩ := rational_shortExact_splits S hS
  exact (s.map rationalDual).shortExact

/-- Canonical universal-coefficient comparison for the actual linear-Yoneda
cochains of a rational chain complex. -/
def rationalUCTIso (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) (q : ℕ) :
    (K.linearYonedaObj ℚ DG01.coeff).homology q ≅
      ModuleCat.of ℚ (K.homology q ⟶ DG01.coeff) := by
  letI : rationalDual.PreservesHomology := rationalDual_preservesHomology
  let D := (rationalDual.mapHomologicalComplex (ComplexShape.down ℕ)).obj K
  exact D.homologyUnop q ≪≫ ((K.sc q).mapHomologyIso rationalDual).unop.symm

/-- Remove only the universe-lift in the original rational coefficient
object; its underlying scalar and its chosen unit are unchanged. -/
def rationalCoefficientEquiv : DG01.coeff ≃ₗ[ℚ] ℚ where
  toFun z := z.down
  invFun z := ULift.up z
  left_inv z := by cases z; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rationalUCT (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) (q : ℕ) :
    (K.linearYonedaObj ℚ DG01.coeff).homology q ≃ₗ[ℚ]
      (K.homology q →ₗ[ℚ] ℚ) :=
  ((rationalUCTIso K q).toLinearEquiv.trans
    (ModuleCat.homLinearEquiv (R := ℚ) (S := ℚ)
      (M := K.homology q) (N := DG01.coeff))).trans
    (LinearEquiv.congrRight rationalCoefficientEquiv)

/-- The domain is exactly `PD07Reentry1056.SupportStage`; the target uses
the original `qSubsetPair` relative homology, with no replacement carrier. -/
def actualSupportStageUCT (Y : TopCat.{0}) (q : ℕ)
    (K : PD07Reentry1056.CompactSupportIndex Y) :
    PD07Reentry1056.SupportStage Y DG01.coeff q K ≃ₗ[ℚ]
      (PD04.HQ q (K : Set Y) →ₗ[ℚ] ℚ) :=
  rationalUCT ((TopPair.ofSubset (K : Set Y)ᶜ).singularChainComplex DG01.coeff) q

theorem actualSupportStage_subsingleton (Y : TopCat.{0}) (q : ℕ)
    (K : PD07Reentry1056.CompactSupportIndex Y)
    [Subsingleton (PD04.HQ q (K : Set Y))] :
    Subsingleton (PD07Reentry1056.SupportStage Y DG01.coeff q K) :=
  (actualSupportStageUCT Y q K).injective.subsingleton

#print axioms rationalUCT
#print axioms actualSupportStageUCT
#print axioms actualSupportStage_subsingleton

end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
