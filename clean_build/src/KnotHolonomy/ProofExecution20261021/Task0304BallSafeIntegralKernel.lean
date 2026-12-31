import KnotHolonomy.ProofExecution20261021.Task0304BallSafeModelBoundaryMap
import KnotHolonomy.ProofExecution20261021.Task0304ActualCompositeCupRankBound
import KnotHolonomy.ProofExecution20261021.Task0304RetainedIntegralH1
import KnotHolonomy.ProofExecution20261021.Task0304ActualIntegralKernelTransfer
import Batteries.Tactic.OpenPrivate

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
open KnotHolonomy.ProofExecution20261021.Task0304BallSafeModelBoundaryMap
open KnotHolonomy.ProofExecution20261021.Task0304ActualCompositeCupRankBound
open KnotHolonomy.ProofExecution20261021.Task0304ActualSingularCup11
open KnotHolonomy.ProofExecution20261021.Task0304RetainedIntegralH1
open KnotHolonomy.ProofExecution20261021.Task0304IntegralRationalH1Comparison
open KnotHolonomy.ProofExecution20261021.Task0304ActualIntegralKernelTransfer
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u

open private rationalULift_loop integralH1ULiftEquiv_loop pathConnectedULift from
  KnotHolonomy.ProofExecution20261021.Task0304RetainedIntegralH1

namespace KnotHolonomy.ProofExecution20261021.Task0304BallSafeIntegralKernel

private abbrev Model := Quot (OrientableRel 1 1)
private abbrev modelBase := actualModelVertex (OrientableRel 1 1)
  (4 * ((1 : ℕ) : ℝ) + 3 * ((1 : ℕ) : ℝ)) (4 * ((0 : Fin 1).val : ℝ))

/-- Existing actual chain comparison and actual model handle coordinates
normalize the source, without an independent basis or dimension premise. -/
private theorem lifted_model_coordinates :
    let T := ULift.{u} Model
    let alphaT : Path (ULift.up modelBase : T) (ULift.up modelBase : T) :=
      (orientableHandleALoop 1 1 0).map continuous_uliftUp
    let betaT : Path (ULift.up modelBase : T) (ULift.up modelBase : T) :=
      (orientableHandleBLoop 1 1 0).map continuous_uliftUp
    ∃ E : H1Q T ≃ₗ[ℚ] (Fin 2 → ℚ),
      E (loopClass alphaT) = Pi.single 0 1 ∧ E (loopClass betaT) = Pi.single 1 1 := by
  intro T alphaT betaT
  let E : H1Q T ≃ₗ[ℚ] (Fin 2 → ℚ) :=
    (h1ULiftLinearEquiv Model).trans (orientableActualSingleBoundaryPhysicalH1Coordinates 1)
  have ha := rationalULift_loop Model modelBase alphaT
  have hb := rationalULift_loop Model modelBase betaT
  have hdownA : alphaT.map continuous_uliftDown = orientableHandleALoop 1 1 0 := by
    apply Path.ext
    funext t
    rfl
  have hdownB : betaT.map continuous_uliftDown = orientableHandleBLoop 1 1 0 := by
    apply Path.ext
    funext t
    rfl
  rw [hdownA] at ha
  rw [hdownB] at hb
  refine ⟨E, ?_, ?_⟩
  · change orientableActualSingleBoundaryPhysicalH1Coordinates 1
      (h1ULiftLinearEquiv Model (loopClass alphaT)) = Pi.single 0 1
    rw [ha, orientableActualSingleBoundaryPhysicalH1Coordinates_aLoop]
    norm_num
  · change orientableActualSingleBoundaryPhysicalH1Coordinates 1
      (h1ULiftLinearEquiv Model (loopClass betaT)) = Pi.single 1 1
    rw [hb, orientableActualSingleBoundaryPhysicalH1Coordinates_bLoop]
    norm_num

/-- The original integral map is fixed on every loop at a generating
basepoint by its literal up-lift and actual continuous map, not by a new basis. -/
private theorem original_integral_loop_map (X : Type) [TopologicalSpace X]
    [PathConnectedSpace X] (x : X) (W : Type u) [TopologicalSpace W]
    (g : C(ULift.{u} X,W)) :
    let E : H1Z (ULift.{u} X) ≃ₗ[ℤ] H1Z X := integralH1ULiftEquiv x
    let phi := (H1ZFunctor.map (TopCat.ofHom g)).hom.comp E.symm.toLinearMap
    ∀ gamma : Path x x,
      phi (loopClassZ gamma) = loopClassZ ((gamma.map continuous_uliftUp).map g.continuous) := by
  intro E phi gamma
  let gammaU : Path (ULift.up x : ULift.{u} X) (ULift.up x) := gamma.map continuous_uliftUp
  have hd : gammaU.map continuous_uliftDown = gamma := by
    apply Path.ext
    funext t
    rfl
  have he : E (loopClassZ gammaU) = loopClassZ gamma := by
    simpa only [hd] using integralH1ULiftEquiv_loop x gammaU
  have hi : E.symm (loopClassZ gamma) = loopClassZ gammaU := by
    apply E.injective
    rw [LinearEquiv.apply_symm_apply]
    exact he.symm
  change (H1ZFunctor.map (TopCat.ofHom g)).hom (E.symm (loopClassZ gamma)) =
    loopClassZ (gammaU.map g.continuous)
  rw [hi]
  exact loopClassZ_map g gammaU

/-- An actual SAMEP map and an exact SAME-W filling produce a nonzero
kernel in the ORIGINAL physical integral H1. W connectivity is an explicit
conditional input; construction of W, its whole boundary and strong boundary
half-bound are not supplied by this consumer. -/
theorem ball_safe_original_integral_kernel_of_same_filling :
    ∀ (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w)
    (gr0 : HasClassicalGenus w.surface.core 0)
    (W : Type u) [TopologicalSpace W] [PathConnectedSpace W] (b : C(P.Sigma,W)),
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
              ∀ d : (actualChains W).X 3,
                (F.f 2).hom c = ((actualChains W).d 3 2).hom d →
                ∃ z : TargetSurfaceH1Z m hm, z ≠ 0 ∧ phi z = 0 := by
  intro m hm h2 w P gr0 W _ _ b
  letI : PathConnectedSpace P.SF.core.carrier :=
    (show PathConnectedSpace P.SF.core.carrier from actualCarrier_pathConnectedSpace m hm)
  obtain ⟨e,hBoundary,r,hr,hRet,f0,hf0,k,hk,hNull,hWritten,hComm⟩ :=
    ball_safe_original_model_boundary_map m hm h2 w P gr0
  refine ⟨e,hBoundary,?_⟩
  intro iRet
  refine ⟨r,hr,hRet,f0,hf0,?_⟩
  intro T xM fu alphaT betaT
  have hApath : alphaT.map fu.continuous = (orientableHandleALoop 1 1 0).map f0.continuous := by
    apply Path.ext
    funext t
    rfl
  have hBpath : betaT.map fu.continuous = (orientableHandleBLoop 1 1 0).map f0.continuous := by
    apply Path.ext
    funext t
    rfl
  let H : Path.Homotopy
      ((alphaT.map fu.continuous).trans (betaT.map fu.continuous))
      ((betaT.map fu.continuous).trans (alphaT.map fu.continuous)) :=
    hComm.some.cast (by rw [hApath,hBpath]) (by rw [hApath,hBpath])
  let g : C(ULift.{u} P.SF.core.carrier,P.Sigma) :=
    (f0.comp ⟨e,e.continuous⟩).comp ⟨ULift.down,continuous_uliftDown⟩
  have hg (p : ULift.{u} P.SF.core.carrier) : g p = P.jF (ULift.up (r p.down)) := by
    change f0 (e p.down) = P.jF (ULift.up (r p.down))
    rw [hf0,e.symm_apply_apply]
  refine ⟨H,g,hg,?_⟩
  intro xF EZF phi
  refine ⟨original_integral_loop_map P.SF.core.carrier xF W (b.comp g),?_⟩
  intro alphaS betaS c F d hfill
  obtain ⟨E,hEA,hEB⟩ := lifted_model_coordinates.{u}
  letI : FiniteDimensional ℚ (H1Q T) := E.symm.finiteDimensional
  have hdimT : Module.finrank ℚ (H1Q T) ≤ 2 := by
    have heq : Module.finrank ℚ (H1Q T) = 2 := by
      simpa only [Module.finrank_fin_fun] using E.finrank_eq
    exact heq.le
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
  let I := (H1Functor.map (TopCat.ofHom fu)).hom
  let J := (H1Functor.map (TopCat.ofHom b)).hom
  let L := J.comp I
  have hL : Module.finrank ℚ (LinearMap.range L) ≤ 1 :=
    actual_composite_cup_filling_h1_image_finrank_le_one T P.Sigma W fu b hdimT
      (ULift.up xM) alphaT betaT ellA ellB hA hB hZ H d hfill
  let FU := ULift.{u} P.SF.core.carrier
  let eu : T ≃ₜ FU := (Homeomorph.ulift : T ≃ₜ Model).trans
    (e.symm.trans (Homeomorph.ulift : FU ≃ₜ P.SF.core.carrier).symm)
  let EUQ : H1Q T ≃ₗ[ℚ] H1Q FU := homotopyEquivH1LinearEquiv eu.toHomotopyEquiv
  let psi : C(FU,W) := b.comp g
  let GQ := (H1Functor.map (TopCat.ofHom psi)).hom
  have hpsi : psi.comp (⟨eu,eu.continuous⟩ : C(T,FU)) = b.comp fu := by
    apply ContinuousMap.ext
    intro p
    change b (f0 (e (e.symm p.down))) = b (f0 p.down)
    rw [e.apply_symm_apply]
  have hGI : GQ.comp EUQ.toLinearMap = L := by
    change (H1Functor.map (TopCat.ofHom psi)).hom.comp
      (H1Functor.map (TopCat.ofHom (⟨eu,eu.continuous⟩ : C(T,FU)))).hom = L
    rw [← actualH1Map_comp,hpsi,actualH1Map_comp]
  have hG : Module.finrank ℚ (LinearMap.range GQ) ≤ 1 := by
    have heq : LinearMap.range L = LinearMap.range GQ := by
      rw [← hGI,LinearMap.range_comp_of_range_eq_top GQ EUQ.range]
    calc
      Module.finrank ℚ (LinearMap.range GQ) = Module.finrank ℚ (LinearMap.range L) :=
        congrArg (fun S : Submodule ℚ (H1Q W) => Module.finrank ℚ S) heq.symm
      _ ≤ 1 := hL
  letI : PathConnectedSpace FU := pathConnectedULift P.SF.core.carrier
  let CFU : (ℚ ⊗[ℤ] H1Z FU) ≃ₗ[ℚ] H1Q FU :=
    integralRationalH1Equiv (ULift.up xF : FU)
  let EW : (ℚ ⊗[ℤ] H1Z W) ≃ₗ[ℚ] H1Q W :=
    integralRationalH1Equiv (psi (ULift.up xF : FU))
  let ED : (ℚ ⊗[ℤ] TargetSurfaceH1Z m hm) ≃ₗ[ℚ] H1Q FU :=
    (EZF.symm.baseChange ℤ ℚ _ _).trans CFU
  have hSquare : EW.toLinearMap.comp (phi.baseChange ℚ) = GQ.comp ED.toLinearMap := by
    apply LinearMap.ext
    intro z
    have hn := (actual_integral_rational_h1_comparison_bundle.{u}).2.1
      FU W psi (ULift.up xF : FU) ((EZF.symm.toLinearMap.baseChange ℚ) z)
    change EW ((phi.baseChange ℚ) z) = GQ (ED z)
    dsimp only [phi]
    rw [LinearMap.baseChange_comp]
    change EW (((H1ZFunctor.map (TopCat.ofHom psi)).hom.baseChange ℚ)
      ((EZF.symm.toLinearMap.baseChange ℚ) z)) =
      GQ (CFU ((EZF.symm.toLinearMap.baseChange ℚ) z))
    exact hn
  have hphi : Module.finrank ℚ (LinearMap.range (phi.baseChange ℚ)) ≤ 1 := by
    calc
      Module.finrank ℚ (LinearMap.range (phi.baseChange ℚ)) =
          Module.finrank ℚ ((LinearMap.range (phi.baseChange ℚ)).map EW.toLinearMap) :=
        (EW.finrank_map_eq (LinearMap.range (phi.baseChange ℚ))).symm
      _ = Module.finrank ℚ (LinearMap.range (EW.toLinearMap.comp (phi.baseChange ℚ))) := by
        rw [LinearMap.range_comp]
      _ = Module.finrank ℚ (LinearMap.range (GQ.comp ED.toLinearMap)) := by rw [hSquare]
      _ = Module.finrank ℚ (LinearMap.range GQ) := by
        rw [LinearMap.range_comp_of_range_eq_top GQ ED.range]
      _ ≤ 1 := hG
  exact actual_target_surface_integral_kernel_from_rational_range m hm phi hphi

end KnotHolonomy.ProofExecution20261021.Task0304BallSafeIntegralKernel
