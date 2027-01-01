import P032TE05SingularQuotient
import P032TE05CocycleReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09RationalUCTEvaluation

/-! The canonical ordinary/quotient identification carries each actual
singular cocycle to its literal cocycle class. This is evaluation on the
same categorical homology quotient, not a dimension-only identification. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
open QuotientDuality
open KnotHolonomy.Topology.SingularLoopClass
open KnotHolonomy.Geometry.SurfaceHomology

def chainCycleKernelEquiv (C : RationalChains) (q : ℕ) :
    C.cycles q ≃ₗ[ℚ] chainCycles C q :=
  ((C.cyclesIsoSc' (q+1) q (q-1) (ChainComplex.prev ℕ q) (chain_next q)) ≪≫
    (C.sc' (q+1) q (q-1)).moduleCatCyclesIso).toLinearEquiv

theorem chainCycleKernelEquiv_val (C : RationalChains) (q : ℕ) (z : C.cycles q) :
    (chainCycleKernelEquiv C q z).val = (C.iCycles q).hom z := by
  have h : (C.cyclesIsoSc' (q+1) q (q-1) (ChainComplex.prev ℕ q) (chain_next q)).hom ≫
      (C.sc' (q+1) q (q-1)).moduleCatCyclesIso.hom ≫
        (C.sc' (q+1) q (q-1)).moduleCatLeftHomologyData.i = C.iCycles q := by
    rw [ShortComplex.moduleCatCyclesIso_hom_i,HomologicalComplex.cyclesIsoSc'_hom_iCycles]
  exact ConcreteCategory.congr_hom h z

theorem chainHomologyQuotientEquiv_homologyπ (C : RationalChains) (q : ℕ)
    (z : C.cycles q) :
    chainHomologyQuotientEquiv C q ((C.homologyπ q).hom z) =
      Submodule.Quotient.mk (chainCycleKernelEquiv C q z) := by
  change ((C.homologyπ q ≫
    (C.homologyIsoSc' (q+1) q (q-1) (ChainComplex.prev ℕ q) (chain_next q)).hom ≫
    (C.sc' (q+1) q (q-1)).moduleCatHomologyIso.hom).hom z) = _
  rw [HomologicalComplex.π_homologyIsoSc'_hom_assoc,ShortComplex.π_moduleCatCyclesIso_hom]
  rfl

theorem chainActualUCT_homologyπ_mk (C : RationalChains) (q : ℕ)
    (E : Type) [AddCommGroup E] [Module ℚ E]
    (a : cocycles (E := E) (C.d (q+1) q).hom) (z : C.cycles q) :
    chainActualUCT C q E (Submodule.Quotient.mk a) ((C.homologyπ q).hom z) =
      a.val ((C.iCycles q).hom z) := by
  have h := chainActualUCT_mk C q E a (chainCycleKernelEquiv C q z)
  have hz : (chainHomologyQuotientEquiv C q).symm
      (Submodule.Quotient.mk (chainCycleKernelEquiv C q z)) = (C.homologyπ q).hom z := by
    rw [←chainHomologyQuotientEquiv_homologyπ]
    exact (chainHomologyQuotientEquiv C q).symm_apply_apply _
  change chainActualUCT C q E (Submodule.Quotient.mk a)
    ((chainHomologyQuotientEquiv C q).symm
      (Submodule.Quotient.mk (chainCycleKernelEquiv C q z))) = _ at h
  rw [hz,chainCycleKernelEquiv_val] at h
  exact h

def ordinaryCocycleFunctional (Y : TopCat.{0}) (q : ℕ)
    (a : ((chainComplexQ Y).linearYonedaObj ℚ DG01.coeff).cycles q) :
    TE06.RationalFunctional Y q :=
  originalCoefficientEquiv.toLinearMap.comp
    ((((chainComplexQ Y).linearYonedaObj ℚ DG01.coeff).iCycles q).hom a).hom

theorem ordinaryCocycleFunctional_closed (Y : TopCat.{0}) (q : ℕ)
    (a : ((chainComplexQ Y).linearYonedaObj ℚ DG01.coeff).cycles q) :
    TE06.OriginalRationalCocycle Y q (ordinaryCocycleFunctional Y q a) := by
  intro z
  have h := ConcreteCategory.congr_hom
    (((chainComplexQ Y).linearYonedaObj ℚ DG01.coeff).iCycles_d q (q+1)) a
  change (chainComplexQ Y).d (q+1) q ≫
    ((((chainComplexQ Y).linearYonedaObj ℚ DG01.coeff).iCycles q).hom a) = 0 at h
  exact congrArg ULift.down (ConcreteCategory.congr_hom h z)

theorem singularCohomologyQuotientEquiv_UCT (Y : TopCat.{0}) (q : ℕ)
    (a : TopCat.singularCohomology DG01.coeff ℚ DG01.coeff Y q) :
    ((originalUCT (chainComplexQ Y) q).trans
      (originalDualCoefficientEquiv ((chainComplexQ Y).homology q)))
      (singularCohomologyQuotientEquiv Y q a) = PD09.rationalUCT (chainComplexQ Y) q a :=
  ((originalUCT (chainComplexQ Y) q).trans
    (originalDualCoefficientEquiv ((chainComplexQ Y).homology q))).apply_symm_apply _

theorem singularCohomologyQuotientEquiv_on_representatives (Y : TopCat.{0}) (q : ℕ)
    (a : ((chainComplexQ Y).linearYonedaObj ℚ DG01.coeff).cycles q) :
    singularCohomologyQuotientEquiv Y q
      ((((chainComplexQ Y).linearYonedaObj ℚ DG01.coeff).homologyπ q).hom a) =
        rationalCohomologyClass (chainComplexQ Y) q (ordinaryCocycleFunctional Y q a)
          (ordinaryCocycleFunctional_closed Y q a) := by
  apply ((originalUCT (chainComplexQ Y) q).trans
    (originalDualCoefficientEquiv ((chainComplexQ Y).homology q))).injective
  rw [singularCohomologyQuotientEquiv_UCT]
  apply LinearMap.ext
  intro z
  obtain ⟨c,rfl⟩ := (ModuleCat.epi_iff_surjective ((chainComplexQ Y).homologyπ q)).mp inferInstance z
  rw [PD09.rationalUCT_evaluation]
  change _ = (chainActualUCT (chainComplexQ Y) q rationalCoefficient
    (Submodule.Quotient.mk (rationalCocycleLift (chainComplexQ Y) q
      (ordinaryCocycleFunctional Y q a) (ordinaryCocycleFunctional_closed Y q a)))
    (((chainComplexQ Y).homologyπ q).hom c)).down
  rw [chainActualUCT_homologyπ_mk]
  rfl

#print axioms chainActualUCT_homologyπ_mk
#print axioms singularCohomologyQuotientEquiv_on_representatives
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
