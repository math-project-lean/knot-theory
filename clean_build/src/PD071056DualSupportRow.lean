import PD071056MVAPI
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.Opposite
import Mathlib.LinearAlgebra.Basis.VectorSpace
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

private theorem rational_shortExact_splits (S : ShortComplex (ModuleCat.{0} ℚ))
    (hS : S.ShortExact) : Nonempty S.Splitting := by
  have hi := (ModuleCat.mono_iff_injective S.f).mp hS.mono_f
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective S.f.hom
    (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨ShortComplex.Splitting.ofExactOfRetraction S hS.exact
    (ModuleCat.ofHom r) ?_ hS.epi_g⟩
  ext v
  exact DFunLike.congr_fun hr v

private abbrev rationalDual := ((linearYoneda ℚ (ModuleCat.{0} ℚ)).obj coeff).rightOp

/-- The literal original signed support chain row, dualized into the actual cochain complex. -/
def dualSupportRow {Y : Type} [TopologicalSpace Y] (K L : Set Y) :=
  (PD05.actualSmallSupportRow K L).op.map (TauCeti.ChainComplex.linearYonedaFunctor ℚ coeff)

theorem dualSupportRow_degree_shortExact {Y : Type} [TopologicalSpace Y]
    (K L : Set Y) (n : ℕ) :
    ((dualSupportRow K L).map (HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n)).ShortExact := by
  let S := (PD05.actualSmallSupportRow K L).map
    (HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n)
  have hS : S.ShortExact := (PD05.actualSmallSupportRow_shortExact K L).map_of_exact _
  obtain ⟨s⟩ := rational_shortExact_splits S hS
  have h := (s.map rationalDual).shortExact.unop
  exact h

theorem dualSupportRow_shortExact {Y : Type} [TopologicalSpace Y] (K L : Set Y) :
    (dualSupportRow K L).ShortExact where
  mono_f := HomologicalComplex.mono_of_mono_f _ fun n =>
    (dualSupportRow_degree_shortExact K L n).mono_f
  epi_g := HomologicalComplex.epi_of_epi_f _ fun n =>
    (dualSupportRow_degree_shortExact K L n).epi_g
  exact := HomologicalComplex.exact_of_degreewise_exact _ fun n =>
    (dualSupportRow_degree_shortExact K L n).exact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056.dualSupportRow_shortExact
