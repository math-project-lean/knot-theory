import TE06OriginalExternalCocycle
import TE06ActualDiagonalTransport
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
open TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

abbrev OriginalAbsoluteHomology (X : TopCat.{0}) (r : ℕ) := (chainComplexQ X).homology r

theorem original_cocycle_from_absolute_dual (X : TopCat.{0}) (r : ℕ)
    (F : (OriginalAbsoluteHomology X r) →ₗ[ℚ] ℚ) :
    ∃ a : RationalFunctional X r, OriginalRationalCocycle X r a ∧
      ∀ z : (chainComplexQ X).cycles r,
        a ((chainComplexQ X).iCycles r z) = F ((chainComplexQ X).homologyπ r z) := by
  let C := chainComplexQ X
  have hi := (ModuleCat.mono_iff_injective (C.iCycles r)).mp inferInstance
  obtain ⟨P,hP⟩ := LinearMap.exists_leftInverse_of_injective (C.iCycles r).hom
    (LinearMap.ker_eq_bot.mpr hi)
  let L := F.comp (C.homologyπ r).hom
  let a : RationalFunctional X r := L.comp P
  have he (z : C.cycles r) : a (C.iCycles r z) = F (C.homologyπ r z) := by
    have h : P (C.iCycles r z) = z := DFunLike.congr_fun hP z
    change L (P (C.iCycles r z)) = L z
    exact congrArg L h
  refine ⟨a, ?_, he⟩
  intro z
  let v := (C.toCycles (r+1) r) z
  have hv : C.iCycles r v = C.d (r+1) r z :=
    ConcreteCategory.congr_hom (C.toCycles_i (r+1) r) z
  have hz : C.homologyπ r v = 0 :=
    ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ (r+1) r) z
  change a (C.d (r+1) r z) = 0
  calc
    _ = a (C.iCycles r v) := congrArg a hv.symm
    _ = F (C.homologyπ r v) := he v
    _ = 0 := (congrArg F hz).trans F.map_zero

theorem original_positive_class_evaluating_cocycle (X : TopCat.{0}) (r : ℕ)
    (w : OriginalAbsoluteHomology X r) (hw : w ≠ 0) :
    ∃ (z : (chainComplexQ X).cycles r) (a : RationalFunctional X r),
      (chainComplexQ X).homologyπ r z = w ∧
        OriginalRationalCocycle X r a ∧ a ((chainComplexQ X).iCycles r z) = 1 := by
  let C := chainComplexQ X
  let Line : ℚ →ₗ[ℚ] OriginalAbsoluteHomology X r := LinearMap.id.smulRight w
  have hLine : Function.Injective Line := by
    intro a b hab
    change a • w = b • w at hab
    have hzero : (a-b) • w = 0 := by rw [sub_smul,hab,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hw)
  have h : ∃ F : OriginalAbsoluteHomology X r →ₗ[ℚ] ℚ, F w = 1 := by
    obtain ⟨F,hF⟩ := LinearMap.exists_leftInverse_of_injective Line
      (LinearMap.ker_eq_bot.mpr hLine)
    have hf : F (Line 1) = 1 := DFunLike.congr_fun hF 1
    have hl : Line 1 = w := one_smul ℚ w
    exact ⟨F,(congrArg F hl.symm).trans hf⟩
  obtain ⟨F,hF⟩ := h
  obtain ⟨a,ha,hA⟩ := original_cocycle_from_absolute_dual X r F
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ r)).mp inferInstance w
  refine ⟨z,a,hz,ha,?_⟩
  exact (hA z).trans ((congrArg F hz).trans hF)

#print axioms original_cocycle_from_absolute_dual
#print axioms original_positive_class_evaluating_cocycle

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE06
