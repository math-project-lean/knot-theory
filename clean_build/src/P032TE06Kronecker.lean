import TE06OriginalAbsoluteDualCocycle
import TE06OriginalTwoSquareCycleEvaluation
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

private theorem originalNext (r : ℕ) : (ComplexShape.down ℕ).next r = r-1 := by
  cases r <;> simp

private theorem originalClosedKernel (X : TopCat.{0}) (r : ℕ)
    (z : (chainComplexQ X).X r)
    (hz : (chainComplexQ X).d r (r-1) z = 0) :
    z ∈ ((chainComplexQ X).sc r).g.hom.ker := by
  change (chainComplexQ X).d r ((ComplexShape.down ℕ).next r) z = 0
  rw [originalNext]
  exact hz

private theorem originalCocycleDifferential (X : TopCat.{0}) (r : ℕ)
    (a : RationalFunctional X r) (ha : OriginalRationalCocycle X r a)
    (j : ℕ) (z : (chainComplexQ X).X j) : a ((chainComplexQ X).d j r z) = 0 := by
  by_cases h : r+1=j
  · subst j
    exact ha z
  · have h' : ¬ (ComplexShape.down ℕ).Rel j r := h
    rw [(chainComplexQ X).shape j r h']
    exact a.map_zero

/-- The actual cycle object associated to a chain killed by its differential. -/
def originalCycleOfClosed (X : TopCat.{0}) (r : ℕ)
    (z : (chainComplexQ X).X r)
    (hz : (chainComplexQ X).d r (r-1) z = 0) :
    (chainComplexQ X).cycles r :=
  ((chainComplexQ X).sc r).moduleCatCyclesIso.inv ⟨z,originalClosedKernel X r z hz⟩

theorem originalCycleOfClosed_chain (X : TopCat.{0}) (r : ℕ)
    (z : (chainComplexQ X).X r)
    (hz : (chainComplexQ X).d r (r-1) z = 0) :
    (chainComplexQ X).iCycles r (originalCycleOfClosed X r z hz) = z :=
  ConcreteCategory.congr_hom
    (((chainComplexQ X).sc r).moduleCatCyclesIso_inv_iCycles)
    ⟨z,originalClosedKernel X r z hz⟩

/-- Kronecker evaluation is descended through the actual homology cokernel. -/
def originalKronecker (X : TopCat.{0}) (r : ℕ)
    (a : RationalFunctional X r) (ha : OriginalRationalCocycle X r a) :
    OriginalAbsoluteHomology X r →ₗ[ℚ] ℚ :=
  (((chainComplexQ X).sc r).descHomology
    (((chainComplexQ X).sc r).iCycles ≫ ModuleCat.ofHom a) (by
      rw [← Category.assoc, ShortComplex.toCycles_i]
      change (chainComplexQ X).d ((ComplexShape.down ℕ).prev r) r ≫ ModuleCat.ofHom a = 0
      ext z
      exact originalCocycleDifferential X r a ha _ z)).hom

theorem originalKronecker_homologyπ (X : TopCat.{0}) (r : ℕ)
    (a : RationalFunctional X r) (ha : OriginalRationalCocycle X r a)
    (z : (chainComplexQ X).cycles r) :
    originalKronecker X r a ha ((chainComplexQ X).homologyπ r z) =
      a ((chainComplexQ X).iCycles r z) := by
  exact ConcreteCategory.congr_hom
    (((chainComplexQ X).sc r).π_descHomology _ _) z

/-- The evaluation of a cocycle on a genuine cycle uses its unchanged chain. -/
theorem originalKronecker_cycle (X : TopCat.{0}) (r : ℕ)
    (a : RationalFunctional X r) (ha : OriginalRationalCocycle X r a)
    (z : (chainComplexQ X).X r)
    (hz : (chainComplexQ X).d r (r-1) z = 0) :
    originalKronecker X r a ha
      ((chainComplexQ X).homologyπ r (originalCycleOfClosed X r z hz)) = a z := by
  rw [originalKronecker_homologyπ, originalCycleOfClosed_chain]

theorem originalCycle_boundary_zero (X : TopCat.{0}) (r s : ℕ)
    (z : (chainComplexQ X).cycles r) :
    (chainComplexQ X).d r s ((chainComplexQ X).iCycles r z) = 0 :=
  ConcreteCategory.congr_hom ((chainComplexQ X).iCycles_d r s) z

#print axioms originalCycleOfClosed
#print axioms originalKronecker
#print axioms originalKronecker_cycle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
