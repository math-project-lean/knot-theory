import P032TE05OrdinaryReadback

/-! Literal ordinary singular classes of the same rational cocycles.
Only the original coefficient ULift is inserted. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
open KnotHolonomy.Topology.SingularLoopClass
open TE04.CohomologyReceiver

def ordinaryRationalCocycleCycle (Y : TopCat.{0}) (q : ℕ)
    (a : TE06.RationalFunctional Y q) (ha : TE06.OriginalRationalCocycle Y q a) :
    ((chainComplexQ Y).linearYonedaObj ℚ DG01.coeff).cycles q :=
  ((chainComplexQ Y).linearYonedaObj ℚ DG01.coeff).moduleCatCyclesMk
    (ModuleCat.ofHom (originalCoefficientEquiv.symm.toLinearMap.comp a)) (q+1) (by simp) (by
      change (chainComplexQ Y).d (q+1) q ≫
        ModuleCat.ofHom (originalCoefficientEquiv.symm.toLinearMap.comp a) = 0
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      change originalCoefficientEquiv.symm (a ((chainComplexQ Y).d (q+1) q z)) = 0
      rw [ha,map_zero])

theorem ordinaryRationalCocycleCycle_functional (Y : TopCat.{0}) (q : ℕ)
    (a : TE06.RationalFunctional Y q) (ha : TE06.OriginalRationalCocycle Y q a) :
    ordinaryCocycleFunctional Y q (ordinaryRationalCocycleCycle Y q a ha) = a := by
  unfold ordinaryCocycleFunctional ordinaryRationalCocycleCycle
  rw [HomologicalComplex.iCycles_moduleCatCyclesMk]
  apply LinearMap.ext
  intro z
  exact (originalCoefficientEquiv.{0}).apply_symm_apply (a z)

def ordinaryClassOfRationalCocycle (Y : TopCat.{0}) (q : ℕ)
    (a : TE06.RationalFunctional Y q) (ha : TE06.OriginalRationalCocycle Y q a) :
    TopCat.singularCohomology DG01.coeff ℚ DG01.coeff Y q :=
  (((chainComplexQ Y).linearYonedaObj ℚ DG01.coeff).homologyπ q).hom
    (ordinaryRationalCocycleCycle Y q a ha)

theorem ordinaryClassOfRationalCocycle_readback (Y : TopCat.{0}) (q : ℕ)
    (a : TE06.RationalFunctional Y q) (ha : TE06.OriginalRationalCocycle Y q a) :
    singularCohomologyQuotientEquiv Y q (ordinaryClassOfRationalCocycle Y q a ha) =
      rationalCohomologyClass (chainComplexQ Y) q a ha := by
  have h := singularCohomologyQuotientEquiv_on_representatives Y q
    (ordinaryRationalCocycleCycle Y q a ha)
  simpa only [ordinaryClassOfRationalCocycle,ordinaryRationalCocycleCycle_functional] using h

theorem singularCohomologyTwoEquiv_rationalClass (Y : TopCat.{0})
    (a : TE06.RationalFunctional Y 2) (ha : TE06.OriginalRationalCocycle Y 2 a) :
    singularCohomologyTwoEquiv Y (ordinaryClassOfRationalCocycle Y 2 a ha) =
      (originalTwoQuotientEquiv (chainComplexQ Y)).symm
        (rationalCohomologyClass (chainComplexQ Y) 2 a ha) := by
  change (originalTwoQuotientEquiv (chainComplexQ Y)).symm
    (singularCohomologyQuotientEquiv Y 2 (ordinaryClassOfRationalCocycle Y 2 a ha)) = _
  rw [ordinaryClassOfRationalCocycle_readback]

#print axioms ordinaryClassOfRationalCocycle_readback
#print axioms singularCohomologyTwoEquiv_rationalClass
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE05
