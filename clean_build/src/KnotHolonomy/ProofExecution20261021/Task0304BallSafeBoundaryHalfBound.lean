import KnotHolonomy.ProofExecution20261021.Task0304BallSafeH1Dimension
import KnotHolonomy.ProofExecution20261021.Task0304BallSafeIntegralKernel
import Batteries.Tactic.OpenPrivate

/-! The original strong boundary half-bound on ONE actual supplied Sigma.
The original model/retraction/map and actual commuting homotopy fix ONE
literal cycle before W and b are quantified. Actual H1(fu) surjectivity
comes from the literal lifted split retraction and the same-P cap inclusion.
Only a SAME-W literal three-chain filling is conditional. -/
noncomputable section
open CategoryTheory AlgebraicTopology Set Function
open scoped Simplicial Manifold ContDiff
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceHomology
open SurfaceGenusUniverse SurfaceClassificationHomology
open KnotHolonomy.Topology SingularLoopClass SingularLoopNaturality
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open LeanEval.Topology.ClassificationOfSurfaces
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeDependentPacket
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeModelBoundaryMap
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeH1Dimension
open KnotHolonomy.ProofExecution20261021.Task0304ActualCompositeCupRankBound
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularCup11
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 4096
universe u

open private lifted_model_coordinates from
  KnotHolonomy.ProofExecution20261021.Task0304BallSafeIntegralKernel
open private h1_comp from
  KnotHolonomy.ProofExecution20261021.Task0304BallSafeH1Dimension
open private h1_right_homotopy_apply from
  KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceActualSigmaH1CapSurjection
open private concatenation_unit_boundary prism_unit_boundary from
  KnotHolonomy.ProofExecution20261021.Task0304ActualCommutingLoopCycle

namespace KnotHolonomy.ProofExecution20261021.Task0304BallSafeBoundaryHalfBound

/-- Fix the original geometric model, actual map, actual commuting homotopy
and literal closed cycle. Every actual b with a literal filling of that SAME
cycle satisfies twice the image dimension at most the SAME Sigma dimension. -/
theorem ball_safe_boundary_h1_strong_half_bound_of_same_filling :
    ∀ (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w)
    (gr0 : HasClassicalGenus w.surface.core 0),
    ∃ e : P.SF.core.carrier ≃ₜ Quot (OrientableRel 1 1),
      (∀ x : P.SF.core.carrier,
        x ∈ boundaryModel.boundary P.SF.core.carrier ↔
          e x ∈ orientableWrittenBoundary 1 1) ∧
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
          Function.Surjective (H1Functor.map (TopCat.ofHom fu)).hom ∧
          ∃ H : Path.Homotopy
            ((alphaT.map fu.continuous).trans (betaT.map fu.continuous))
            ((betaT.map fu.continuous).trans (alphaT.map fu.continuous)),
            let alphaS := alphaT.map fu.continuous
            let betaS := betaT.map fu.continuous
            let c := simplexChain P.Sigma (concatenationSimplex alphaS betaS) -
              simplexChain P.Sigma (concatenationSimplex betaS alphaS) -
              (show (actualChains P.Sigma).X 2 from
                (homotopyPrism H).hom (ULift.up (1 : ℚ)))
            ((actualChains P.Sigma).d 2 1).hom c = 0 ∧
            ∀ (W : Type u) [TopologicalSpace W] (b : C(P.Sigma,W)),
              let F := ((singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj rationalCoefficient.{u}).map
                (TopCat.ofHom b)
              ∀ d : (actualChains W).X 3,
                (F.f 2).hom c = ((actualChains W).d 3 2).hom d →
                2 * Module.finrank ℚ (LinearMap.range
                  (H1Functor.map (TopCat.ofHom b)).hom) ≤
                    Module.finrank ℚ (H1Q P.Sigma) := by
  intro m hm h2 w P gr0
  classical
  obtain ⟨e,hBoundary,r,hr,hRet,f0,hf0,k,hk,hNull,hWritten,hComm⟩ :=
    ball_safe_original_model_boundary_map m hm h2 w P gr0
  obtain ⟨hSigmaConnected,jFcont,hjF,hJbij,hSigmaFinite,hSigmaDim⟩ :=
    ball_safe_packet_h1_dimension_two m hm h2 w P gr0
  letI : FiniteDimensional ℚ (H1Q P.Sigma) := hSigmaFinite
  refine ⟨e,hBoundary,?_⟩
  intro iRet
  refine ⟨r,hr,hRet,f0,hf0,?_⟩
  intro T xM fu alphaT betaT
  let RU := ULift.{u} ↥P.RF
  let pre : C(T,RU) :=
    ⟨(fun p => ULift.up (r (e.symm p.down))),
      continuous_uliftUp.comp
        (r.continuous.comp (e.symm.continuous.comp continuous_uliftDown))⟩
  let sec : C(RU,T) :=
    ⟨(fun p => ULift.up (e (iRet p.down))),
      continuous_uliftUp.comp
        (e.continuous.comp (iRet.continuous.comp continuous_uliftDown))⟩
  have hPreSec : pre.comp sec = ContinuousMap.id RU := by
    apply ContinuousMap.ext
    intro p
    apply ULift.down_injective
    change r (e.symm (e (iRet p.down))) = p.down
    rw [e.symm_apply_apply]
    exact congrArg (fun f : C(↥P.RF,↥P.RF) => f p.down) hr
  have hPreHom : (pre.comp sec).Homotopic (ContinuousMap.id RU) := by
    rw [hPreSec]
  have hPreSurj : Surjective (H1Functor.map (TopCat.ofHom pre)).hom := by
    intro y
    refine ⟨(H1Functor.map (TopCat.ofHom sec)).hom y,?_⟩
    exact h1_right_homotopy_apply pre sec hPreHom y
  have hFu : fu = jFcont.comp pre := by
    apply ContinuousMap.ext
    intro p
    change f0 p.down = jFcont (ULift.up (r (e.symm p.down)))
    exact (hf0 p.down).trans (hjF (ULift.up (r (e.symm p.down)))).symm
  have hISurj : Surjective (H1Functor.map (TopCat.ofHom fu)).hom := by
    rw [hFu,h1_comp]
    exact hJbij.2.comp hPreSurj
  have hApath : alphaT.map fu.continuous =
      (orientableHandleALoop 1 1 0).map f0.continuous := by
    apply Path.ext
    funext t
    rfl
  have hBpath : betaT.map fu.continuous =
      (orientableHandleBLoop 1 1 0).map f0.continuous := by
    apply Path.ext
    funext t
    rfl
  let H : Path.Homotopy
      ((alphaT.map fu.continuous).trans (betaT.map fu.continuous))
      ((betaT.map fu.continuous).trans (alphaT.map fu.continuous)) :=
    hComm.some.cast (by rw [hApath,hBpath]) (by rw [hApath,hBpath])
  obtain ⟨E,hEA,hEB⟩ := lifted_model_coordinates.{u}
  letI : FiniteDimensional ℚ (H1Q T) := E.symm.finiteDimensional
  have hdimT : Module.finrank ℚ (H1Q T) ≤ 2 := by
    have hdim : Module.finrank ℚ (H1Q T) = 2 := by
      simpa only [Module.finrank_fin_fun] using E.finrank_eq
    exact hdim.le
  let ellA : H1Q T →ₗ[ℚ] ℚ := (LinearMap.proj (0 : Fin 2)).comp E.toLinearMap
  let ellB : H1Q T →ₗ[ℚ] ℚ := (LinearMap.proj (1 : Fin 2)).comp E.toLinearMap
  have hA : ellA (loopClass alphaT) = 1 := by
    change E (loopClass alphaT) 0 = 1
    rw [hEA]
    norm_num
  have hB : ellB (loopClass betaT) = 1 := by
    change E (loopClass betaT) 1 = 1
    rw [hEB]
    norm_num
  have hZ : ellA (loopClass betaT) = 0 := by
    change E (loopClass betaT) 0 = 0
    rw [hEB]
    norm_num
  refine ⟨hISurj,H,?_⟩
  intro alphaS betaS c
  have hPrism := prism_unit_boundary P.Sigma (fu (ULift.up xM)) alphaS betaS H
  have hClosed : ((actualChains P.Sigma).d 2 1).hom c = 0 := by
    simp only [c,map_sub,concatenation_unit_boundary,hPrism]
    abel
  refine ⟨hClosed,?_⟩
  intro W _ b F d hfill
  let I := (H1Functor.map (TopCat.ofHom fu)).hom
  let J := (H1Functor.map (TopCat.ofHom b)).hom
  have hRank : Module.finrank ℚ (LinearMap.range (J.comp I)) ≤ 1 :=
    actual_composite_cup_filling_h1_image_finrank_le_one T P.Sigma W fu b hdimT
      (ULift.up xM) alphaT betaT ellA ellB hA hB hZ H d hfill
  have hRange : LinearMap.range (J.comp I) = LinearMap.range J :=
    LinearMap.range_comp_of_range_eq_top J (LinearMap.range_eq_top.mpr hISurj)
  rw [hRange] at hRank
  change 2 * Module.finrank ℚ (LinearMap.range J) ≤ Module.finrank ℚ (H1Q P.Sigma)
  omega

end KnotHolonomy.ProofExecution20261021.Task0304BallSafeBoundaryHalfBound
