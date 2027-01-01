import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC20ScalarExtension
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC20AdmissibleCoefficientChains
import Mathlib.Analysis.CStarAlgebra.Classes
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory.Limits
open scoped Topology ContDiff
namespace Knot036.Pairing
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual
open DG01.RationalCap
local instance (X : SSet.{0}) (i : ℕ) : AddCommGroup (SC20Actual.Cochain X i) :=
  inferInstanceAs (AddCommGroup (((X.chainComplex rationalCoeff).X i) ⟶ complexCoeff))

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : Type} [AddCommGroup V] [Module ℚ V]

theorem dual_span (w : Module.Basis ι ℚ V) (u : ι → V) (l : ι → V →ₗ[ℚ] ℂ)
    (h : ∀ i j, l i (u j) = if i = j then (-1:ℂ) else 0) :
    ∃ b : Module.Basis ι ℚ V, ∀ i, b i = u i := by
  letI : Module.Finite ℚ V := Module.Finite.of_basis w
  have hi : LinearIndependent ℚ u := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have e := congrArg (l i) hc
    rw [map_sum,map_zero] at e
    simp only [map_smul,h,smul_ite,smul_zero,Finset.sum_ite_eq, Finset.mem_univ,if_true] at e
    simpa [Rat.smul_def] using e
  have hs := hi.span_eq_top_of_card_eq_finrank' (Module.finrank_eq_card_basis w).symm
  exact ⟨Module.Basis.mk hi hs.ge,fun i => Module.Basis.mk_apply _ _ i⟩

#print axioms dual_span
end Knot036.Pairing
end
