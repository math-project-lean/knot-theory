import KnotHolonomy.ProofExecution20261020.Task0303ActualPairing
import KnotHolonomy.ProofExecution20261020.Task0303ScalarGauss
import KnotHolonomy.ProofExecution20261020.Task0303BasepointTransport
import KnotHolonomy.ProofExecution20261020.Task0303SquarePositiveWinding

/-! The original whole pairing contract, using the accepted Gauss map and transports. -/

noncomputable section
open CategoryTheory Set
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261020.Task0303FinalPairing
open KnotHolonomy.Handoff20261011
open IntegralSingularLoopClass IntegralTorusGaussCycle IntegralHurewiczSphereEquator
open IntegralHurewiczPhysicalBasis
open KnotHolonomy.ProofContracts20261013.Classical
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open TargetLinkingGaussMap
open Task0303ActualPairing Task0303ScalarGauss Task0303BasepointTransport
open Task0303WholeSurfaceGauss Task0303TorusFirstConcat Task0303SquarePositiveWinding

private theorem actualGaussCoordinate_eq (m : ℕ) (hm : 0 < m)
    {a b : PositiveCarrier m hm} (alpha : Path a a) (beta : Path b b)
    (eps : ℝ) (heps : eps ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) :
    gaussCoordinate (actualLoopGaussMap m hm alpha beta eps heps) =
      sphere2EquatorCoordinatesZ
        (((HnFunctorZ 2).map (TopCat.ofHom (wholeSurfaceGaussMap m hm eps heps))).hom
          (mappedTorus2ClassZ (loopPairMap alpha beta))) := by
  rw [actualLoopGaussMap_eq_wholeSurface_comp, gaussCoordinate,
    TopCat.ofHom_comp, (HnFunctorZ 2).map_comp, ModuleCat.hom_comp]
  change sphere2EquatorCoordinatesZ
    (((HnFunctorZ 2).map (TopCat.ofHom (wholeSurfaceGaussMap m hm eps heps))).hom
      (((HnFunctorZ 2).map (TopCat.ofHom (loopPairMap alpha beta))).hom torus2ClassZ)) = _
  rw [torus2ClassZ_naturality]

private theorem fixedBaseGaussForm_anyBase_loop (m : ℕ) (hm : 0 < m)
    (eps : ℝ) (heps : eps ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (a b x y : PositiveCarrier m hm) (alpha : Path x x) (beta : Path y y) :
    fixedBaseGaussForm m hm eps heps a b (loopClassZ alpha) (loopClassZ beta) =
      gaussCoordinate (actualLoopGaussMap m hm alpha beta eps heps) := by
  let _ : PathConnectedSpace (PositiveCarrier m hm) :=
    positiveCarrier_pathConnectedSpace m hm
  let p : Path a x := PathConnectedSpace.somePath a x
  let q : Path b y := PathConnectedSpace.somePath b y
  have h := fixedBaseGaussForm_loop m hm eps heps a b
    (p.trans (alpha.trans p.symm)) (q.trans (beta.trans q.symm))
  simp only [loopClassZ_conjugate] at h
  have hclass :=
    (torus2ClassZ_loopPair_first_conjugate p alpha (q.trans (beta.trans q.symm))).trans
      (torus2ClassZ_loopPair_second_conjugate q alpha beta)
  apply h.trans
  simpa only [actualGaussCoordinate_eq] using
    congrArg (fun z => sphere2EquatorCoordinatesZ
      (((HnFunctorZ 2).map (TopCat.ofHom (wholeSurfaceGaussMap m hm eps heps))).hom z))
      hclass

private theorem fixedBaseGaussForm_eq_gaussBilinearForm (m : ℕ) (hm : 0 < m)
    (eps : ℝ) (heps : eps ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (a b : PositiveCarrier m hm) :
    fixedBaseGaussForm m hm eps heps a b = gaussBilinearForm m hm := by
  apply (targetCarrierIntegralBasis m hm).ext
  intro i
  apply (targetCarrierIntegralBasis m hm).ext
  intro j
  simpa only [targetCarrierIntegralBasis_loopClass] using
    (fixedBaseGaussForm_anyBase_loop m hm eps heps a b _ _
      (TargetSeifertPairing.carrierLoop m hm i)
      (TargetSeifertPairing.carrierLoop m hm j)).trans
        (pairing_carrierLoop_realization m hm eps heps i j).symm

/-- The unchanged original contract for every allowed loop pair and offset. -/
theorem actualSeifertPairing :
    KnotHolonomy.ProofContracts20261013.Classical.ActualSeifertPairingGoal := by
  refine ⟨squareBoundaryPositiveWinding, ?_, pairingBasisValues⟩
  intro m hm _ a b alpha beta eps heps
  refine ⟨actualLoopGaussMap m hm alpha beta eps heps,
    actualLoopGaussMap_isActual m hm alpha beta eps heps, ?_⟩
  rw [← fixedBaseGaussForm_eq_gaussBilinearForm m hm eps heps a b]
  exact fixedBaseGaussForm_loop m hm eps heps a b alpha beta

end KnotHolonomy.ProofExecution20261020.Task0303FinalPairing
