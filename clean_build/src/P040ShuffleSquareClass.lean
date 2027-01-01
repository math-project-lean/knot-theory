import P040ProductSquareCoordinateEvaluation
import P040ProductSquareHomologyEvaluation

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option maxRecDepth 5000
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ProductSquare
open DG01 DG01.RationalCap PD04 P040DG03 P040DG05 P040SigmaModel P040DG11 PD03Reentry1024

theorem modelFullEvaluation_small_lift (z : modelSmallChain.cycles 4)
    (c : (awQChains (TopCat.of (V 4))).X 4)
    (lift : (modelSmallChain.iCycles 4).hom z = ((modelSmallPair.chainComplexπ coeff).f 4).hom c) :
    modelFullEvaluation ((HomologicalComplex.homologyMap modelComparisonChain 4).hom
      ((modelSmallChain.homologyπ 4).hom z)) = joinedCupScalar22 modelA modelA c := by
  rw [modelFullEvaluation_small_readback,lift]
  have h := ConcreteCategory.congr_hom
    (unionCap_readback (TopCat.of (V 4)) (offBlock false) (offBlock true)
      SC20.actual PD01Data.actual PD02Data.actual 2 2 normalModelCochain) c
  change (unionCap (TopCat.of (V 4)) (offBlock false) (offBlock true)
      SC20.actual PD01Data.actual PD02Data.actual 2 2 normalModelCochain).hom
      (((modelSmallPair.chainComplexπ coeff).f 4).hom c) =
    (outputCap (TopCat.of (V 4)) (offBlock false) (offBlock true)
      SC20.actual PD01Data.actual 2 2 normalModelCochain).hom c at h
  rw [h]
  unfold outputCap
  rw [PD01Data.actual.cap_eq]
  change (modelA.hom (((pairChainMap baseModelProjection).f 2).hom
    ((pairπ baseModelPair 2).hom
      ((rationalAWChains (TopCat.of (V 4)) 2 2
        (pairπ P040SigmaModel.normalFirstModelPair 2 ≫ normalModelCochain)).hom c)))).down = _
  rw [normalModelCochain_readback]
  have hn := ConcreteCategory.congr_hom (pairπ_natural_f baseModelProjection 2)
    ((rationalAWChains (TopCat.of (V 4)) 2 2 (normalCochain22 modelA)).hom c)
  change ((qSubsetπ ({(0:V 2)}ᶜ : Set (V 2))).f 2).hom
    (((qPush (TopCat.ofHom (blockProj true))).f 2).hom
      ((rationalAWChains (TopCat.of (V 4)) 2 2 (normalCochain22 modelA)).hom c)) =
    ((pairChainMap baseModelProjection).f 2).hom ((pairπ baseModelPair 2).hom
      ((rationalAWChains (TopCat.of (V 4)) 2 2 (normalCochain22 modelA)).hom c)) at hn
  rw [←hn]
  rfl

/-- Every genuine small-support cycle represented by the actual shuffle
of the two original mu4 chains is the fixed, positively calibrated mu8
in the original rational puncture group. -/
theorem joinedShuffleCube22_class_of_cycle (z : modelSmallChain.cycles 4)
    (literal : (modelSmallChain.iCycles 4).hom z =
      ((modelSmallPair.chainComplexπ coeff).f 4).hom joinedShuffleCube22) :
    (HomologicalComplex.homologyMap modelFullToPuncture4 4).hom
      ((HomologicalComplex.homologyMap modelComparisonChain 4).hom
        ((modelSmallChain.homologyπ 4).hom z)) = P040ProductCube.rationalLiteralFourClass := by
  apply rational_four_evaluation_unique rationalFourEvaluation rationalFourEvaluation_positive
  rw [rationalFourEvaluation_full,modelFullEvaluation_small_lift z joinedShuffleCube22 literal]
  exact joinedShuffleCube22_value

#print axioms joinedShuffleCube22_class_of_cycle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040ProductSquare
