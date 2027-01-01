import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09RationalUCT
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08KroneckerChainEvaluation

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
open DG01 CurrentCoefficients

/-- A unit functional is constructed on the original rational homology
object from a specified nonzero original class. -/
theorem original_rational_unit_functional (M : ModuleCat.{0} ℚ) (v : M) (hv : v ≠ 0) :
    ∃ f : M ⟶ coeff, f.hom v = ⟨1⟩ := by
  let j : ℚ →ₗ[ℚ] M := LinearMap.toSpanSingleton ℚ M v
  have hj : Function.Injective j := by
    intro a b hab
    change a • v = b • v at hab
    have h : (a-b) • v = 0 := by rw [sub_smul, hab, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hv)
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective j (LinearMap.ker_eq_bot.mpr hj)
  have hrv : r v = 1 := by
    have h := DFunLike.congr_fun hr 1
    simpa only [j,LinearMap.comp_apply,LinearMap.id_apply,
      LinearMap.toSpanSingleton_apply,one_smul] using h
  refine ⟨ModuleCat.ofHom (rationalCoefficientEquiv.symm.toLinearMap.comp r), ?_⟩
  change ULift.up (r v) = ULift.up (1 : ℚ)
  exact congrArg ULift.up hrv

/-- Extend a functional on the actual homology quotient to a closed
cochain on the actual chain object, using only a rational linear
retraction of its cycle inclusion. -/
theorem original_cocycle_lifts_functional (S : ShortComplex (ModuleCat.{0} ℚ))
    (f : S.homology ⟶ coeff) :
    ∃ (a : S.X₂ ⟶ coeff) (ha : S.f ≫ a = 0), chainKronecker S a ha = f := by
  have hi := (ModuleCat.mono_iff_injective S.iCycles).mp inferInstance
  obtain ⟨rL,hr⟩ := LinearMap.exists_leftInverse_of_injective S.iCycles.hom
    (LinearMap.ker_eq_bot.mpr hi)
  let r : S.X₂ ⟶ S.cycles := ModuleCat.ofHom rL
  have ret : S.iCycles ≫ r = 𝟙 S.cycles := by
    ext x
    exact DFunLike.congr_fun hr x
  let a := r ≫ S.homologyπ ≫ f
  have ia : S.iCycles ≫ a = S.homologyπ ≫ f := by
    dsimp only [a]
    rw [← Category.assoc S.iCycles r, ret, Category.id_comp]
  have ha : S.f ≫ a = 0 := by
    rw [← S.toCycles_i, Category.assoc, ia, ← Category.assoc,
      S.toCycles_comp_homologyπ, zero_comp]
  refine ⟨a,ha,?_⟩
  apply (cancel_epi S.homologyπ).mp
  rw [chainKronecker_π]
  exact ia

/-- Every specified nonzero original homology class admits an actual
closed cochain whose literal Kronecker value on that class is +1. -/
theorem original_cocycle_detects_homology
    (C : ChainComplex (ModuleCat.{0} ℚ) ℕ) (q : ℕ)
    (v : C.homology q) (hv : v ≠ 0) :
    ∃ (a : C.X q ⟶ coeff) (ha : (C.sc q).f ≫ a = 0),
      (chainKronecker (C.sc q) a ha).hom v = ⟨1⟩ := by
  obtain ⟨f,hf⟩ := original_rational_unit_functional (C.homology q) v hv
  obtain ⟨a,ha,he⟩ := original_cocycle_lifts_functional (C.sc q) f
  exact ⟨a,ha,by rw [he]; exact hf⟩

#print axioms original_cocycle_lifts_functional
#print axioms original_cocycle_detects_homology
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
