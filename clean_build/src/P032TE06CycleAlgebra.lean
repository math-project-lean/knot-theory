import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory

namespace P032CycleAlgebra

variable (S : ShortComplex (ModuleCat.{0} ℚ))

/-- The class of an explicitly closed chain in the original homology object. -/
def closedClass (z : S.g.hom.ker) : S.homology :=
  S.homologyπ (S.moduleCatCyclesIso.inv z)

theorem closedClass_into_opcycles (z : S.g.hom.ker) :
    S.homologyι (closedClass S z) = S.pOpcycles z.val := by
  change (S.moduleCatCyclesIso.inv ≫ S.homologyπ ≫ S.homologyι) z = _
  rw [S.homology_π_ι, S.moduleCatCyclesIso_inv_iCycles_assoc]
  rfl

/-- Equality in homology is precisely equality up to an actual boundary. -/
theorem closedClass_eq_iff (a b : S.g.hom.ker) :
    closedClass S a = closedClass S b ↔
      ∃ u : S.X₁, S.f u = a.val-b.val := by
  constructor
  · intro h
    have e := congrArg S.homologyι h
    rw [closedClass_into_opcycles, closedClass_into_opcycles] at e
    exact (S.moduleCat_pOpcycles_eq_iff a.val b.val).mp e
  · intro h
    apply (ModuleCat.mono_iff_injective S.homologyι).mp inferInstance
    rw [closedClass_into_opcycles, closedClass_into_opcycles]
    exact (S.moduleCat_pOpcycles_eq_iff a.val b.val).mpr h

/-- This criterion retains the displayed chain map and its concrete cycle image. -/
theorem closedClass_map {T : ShortComplex (ModuleCat.{0} ℚ)} (f : S ⟶ T)
    (a : S.g.hom.ker) (b : T.g.hom.ker) (hb : b.val = f.τ₂ a.val) :
    closedClass T b = (ShortComplex.homologyMap f) (closedClass S a) := by
  apply (ModuleCat.mono_iff_injective T.homologyι).mp inferInstance
  rw [closedClass_into_opcycles]
  have h := (ConcreteCategory.congr_hom (ShortComplex.homologyι_naturality f)
    (closedClass S a)).symm
  change (ShortComplex.opcyclesMap f) (S.homologyι (closedClass S a)) =
    T.homologyι ((ShortComplex.homologyMap f) (closedClass S a)) at h
  rw [closedClass_into_opcycles] at h
  have k := ConcreteCategory.congr_hom (ShortComplex.p_opcyclesMap f) a.val
  exact (congrArg T.pOpcycles hb).trans (k.symm.trans h)

#print axioms closedClass_eq_iff
#print axioms closedClass_map
end P032CycleAlgebra
