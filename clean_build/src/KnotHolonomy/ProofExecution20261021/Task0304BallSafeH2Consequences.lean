import KnotHolonomy.ProofExecution20261021.Task0304ActualH2BoundaryFilling
import KnotHolonomy.ProofExecution20261021.Task0304BallSafeBoundaryHalfBound
import KnotHolonomy.ProofExecution20261021.Task0304BallSafeIntegralKernel
import Batteries.Tactic.OpenPrivate

/-! The actual zero H2 map fills each of two independently selected literal
cycles. The boundary half-bound and original integral-kernel consumers need
not choose the same model, retraction, map, homotopy or cycle. The public
witnesses below are exactly those selected by the integral-kernel consumer.
The half-bound is proved using its own closed cycle, separately filled by
the same actual zero H2 map. No existence or whole-boundary data for W,
proof of the zero H2-map premise, global normal field or fixed Gauss data
is provided by this conditional consumer. -/
noncomputable section
open CategoryTheory AlgebraicTopology Set Function
open scoped TensorProduct Simplicial Manifold ContDiff
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceHomology
open SurfaceGenusUniverse SurfaceClassificationHomology
open KnotHolonomy.Topology SingularLoopClass SingularLoopNaturality
open KnotHolonomy.Handoff20261011 IntegralSingularLoopClass IntegralHurewiczPhysicalBasis
open KnotHolonomy.ProofContracts20261013.Classical
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open LeanEval.Topology.ClassificationOfSurfaces
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeDependentPacket
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularCup11
open KnotHolonomy.ProofExecution20261021.Task0304ActualH2BoundaryFilling
open KnotHolonomy.ProofExecution20261021.Task0304RetainedIntegralH1
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeBoundaryHalfBound
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeIntegralKernel
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 4096
universe u

open private concatenation_unit_boundary prism_unit_boundary from
  KnotHolonomy.ProofExecution20261021.Task0304ActualCommutingLoopCycle

namespace KnotHolonomy.ProofExecution20261021.Task0304BallSafeH2Consequences

/-- A zero actual H2 map fills every supplied closed actual two-chain.
The cycle is passed unchanged to the canonical actual-H2 filling bridge. -/
private theorem actual_zero_h2_map_fills_cycle
    (Sigma W : Type u) [TopologicalSpace Sigma] [TopologicalSpace W]
    (b : C(Sigma,W)) (hH2 : actualH2Functor.map (TopCat.ofHom b) = 0)
    (c : (actualChains Sigma).X 2)
    (hc : ((actualChains Sigma).d 2 1).hom c = 0) :
    let F := ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}).map
      (TopCat.ofHom b)
    ∃ d : (actualChains W).X 3,
      (F.f 2).hom c = ((actualChains W).d 3 2).hom d := by
  apply actual_h2_kernel_same_cycle_filling Sigma W b c hc
  simpa using congrArg
    (fun f : actualH2Functor.obj (TopCat.of Sigma) ⟶ actualH2Functor.obj (TopCat.of W) =>
      f.hom (actualH2Class Sigma c hc)) hH2

/-- The SAME actual b satisfies the original strong half-bound and has a
nonzero kernel in the ORIGINAL physical integral H1, conditional on its
entire actual H2 map being zero. The output keeps the original e/r/f0/H/g,
pointwise formulas, literal cycle, literal filling, fixed phi definition,
and formula on every original based loop. No choice-identification between
the half-bound and integral-kernel consumers is assumed. -/
theorem ball_safe_strong_half_bound_and_original_integral_kernel_of_zero_h2_map :
    ∀ (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w)
    (gr0 : HasClassicalGenus w.surface.core 0)
    (W : Type u) [TopologicalSpace W] [PathConnectedSpace W] (b : C(P.Sigma,W)),
    actualH2Functor.map (TopCat.ofHom b) = 0 →
    letI : PathConnectedSpace P.SF.core.carrier :=
      (show PathConnectedSpace P.SF.core.carrier from actualCarrier_pathConnectedSpace m hm)
    ∃ e : P.SF.core.carrier ≃ₜ Quot (OrientableRel 1 1),
      (∀ x : P.SF.core.carrier,
        x ∈ boundaryModel.boundary P.SF.core.carrier ↔ e x ∈ orientableWrittenBoundary 1 1) ∧
      let iRet : C(↥P.RF,P.SF.core.carrier) := ⟨Subtype.val,continuous_subtype_val⟩
      ∃ r : C(P.SF.core.carrier,↥P.RF),
        r.comp iRet = ContinuousMap.id ↥P.RF ∧
        (iRet.comp r).Homotopic (ContinuousMap.id P.SF.core.carrier) ∧
        ∃ f0 : C(Quot (OrientableRel 1 1),P.Sigma),
          (∀ z, f0 z = P.jF (ULift.up (r (e.symm z)))) ∧
          let T := ULift.{u} (Quot (OrientableRel 1 1))
          let xM := actualModelVertex (OrientableRel 1 1)
            (4 * ((1 : ℕ) : ℝ) + 3 * ((1 : ℕ) : ℝ)) (4 * ((0 : Fin 1).val : ℝ))
          let fu : C(T,P.Sigma) := f0.comp ⟨ULift.down,continuous_uliftDown⟩
          let alphaT : Path (ULift.up xM : T) (ULift.up xM : T) :=
            (orientableHandleALoop 1 1 0).map continuous_uliftUp
          let betaT : Path (ULift.up xM : T) (ULift.up xM : T) :=
            (orientableHandleBLoop 1 1 0).map continuous_uliftUp
          ∃ H : Path.Homotopy
            ((alphaT.map fu.continuous).trans (betaT.map fu.continuous))
            ((betaT.map fu.continuous).trans (alphaT.map fu.continuous)),
            ∃ g : C(ULift.{u} P.SF.core.carrier,P.Sigma),
              (∀ p, g p = P.jF (ULift.up (r p.down))) ∧
              let xF := e.symm xM
              let EZF : H1Z (ULift.{u} P.SF.core.carrier) ≃ₗ[ℤ] TargetSurfaceH1Z m hm :=
                integralH1ULiftEquiv xF
              let phi : TargetSurfaceH1Z m hm →ₗ[ℤ] H1Z W :=
                (H1ZFunctor.map (TopCat.ofHom (b.comp g))).hom.comp EZF.symm.toLinearMap
              (∀ gamma : Path xF xF,
                phi (loopClassZ gamma) =
                  loopClassZ ((gamma.map continuous_uliftUp).map (b.comp g).continuous)) ∧
              let alphaS := alphaT.map fu.continuous
              let betaS := betaT.map fu.continuous
              let c := simplexChain P.Sigma (concatenationSimplex alphaS betaS) -
                simplexChain P.Sigma (concatenationSimplex betaS alphaS) -
                (show (actualChains P.Sigma).X 2 from
                  (homotopyPrism H).hom (ULift.up (1 : ℚ)))
              let F := ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}).map
                (TopCat.ofHom b)
              ((actualChains P.Sigma).d 2 1).hom c = 0 ∧
              (∃ d : (actualChains W).X 3,
                (F.f 2).hom c = ((actualChains W).d 3 2).hom d) ∧
              (2 * Module.finrank ℚ (LinearMap.range
                (H1Functor.map (TopCat.ofHom b)).hom) ≤
                  Module.finrank ℚ (H1Q P.Sigma)) ∧
              ∃ z : TargetSurfaceH1Z m hm, z ≠ 0 ∧ phi z = 0 := by
  intro m hm h2 w P gr0 W _ _ b hH2
  letI : PathConnectedSpace P.SF.core.carrier :=
    (show PathConnectedSpace P.SF.core.carrier from actualCarrier_pathConnectedSpace m hm)
  have hHalf : 2 * Module.finrank ℚ (LinearMap.range
      (H1Functor.map (TopCat.ofHom b)).hom) ≤ Module.finrank ℚ (H1Q P.Sigma) := by
    obtain ⟨eHB,hBoundaryHB,rHB,hrHB,hRetHB,f0HB,hf0HB,hSurjHB,HHB,hClosedHB,hConsumeHB⟩ :=
      ball_safe_boundary_h1_strong_half_bound_of_same_filling m hm h2 w P gr0
    obtain ⟨dHB,hdHB⟩ := actual_zero_h2_map_fills_cycle P.Sigma W b hH2 _ hClosedHB
    exact hConsumeHB W b dHB hdHB
  obtain ⟨e,hBoundary,r,hr,hRet,f0,hf0,H,g,hg,hLoops,hKernel⟩ :=
    ball_safe_original_integral_kernel_of_same_filling m hm h2 w P gr0 W b
  refine ⟨e,hBoundary,?_⟩
  intro iRet
  refine ⟨r,hr,hRet,f0,hf0,?_⟩
  intro T xM fu alphaT betaT
  refine ⟨H,g,hg,?_⟩
  intro xF EZF phi
  refine ⟨hLoops,?_⟩
  intro alphaS betaS c F
  have hPrism := prism_unit_boundary P.Sigma (fu (ULift.up xM)) alphaS betaS H
  have hClosed : ((actualChains P.Sigma).d 2 1).hom c = 0 := by
    simp only [c,map_sub,concatenation_unit_boundary,hPrism]
    abel
  obtain ⟨d,hd⟩ := actual_zero_h2_map_fills_cycle P.Sigma W b hH2 c hClosed
  exact ⟨hClosed,⟨d,hd⟩,hHalf,hKernel d hd⟩

end KnotHolonomy.ProofExecution20261021.Task0304BallSafeH2Consequences
