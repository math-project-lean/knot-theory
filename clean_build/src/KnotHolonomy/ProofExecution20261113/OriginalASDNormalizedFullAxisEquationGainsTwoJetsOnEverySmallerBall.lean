import KnotHolonomy.ProofExecution20261113.OriginalASDInhomogeneousFullAxisEquationHasItsSameNormalizedHigherJets
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredCoverCokernelHasItsPhysicalSmoothLocalLift
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarPhysicalChartNormalizesItsActualGramAndDeck
import KnotHolonomy.ProofExecution20261113.OriginalASDAffineNormalizationTransportsItsActualPhysicalWeakTests
import KnotHolonomy.ProofExecution20261113.OriginalASDLocalInhomogeneousEquationReturnsTheSameUnweightedScalarJet

noncomputable section
open Filter Set Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.ProofContracts20261013.ModuliFourGeometry Bundle KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm MeasureTheory Function KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff Manifold _root_.Topology BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 480000
set_option maxHeartbeats 26000000
open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedFullAxisEquationGainsTwoJetsOnEverySmallerBall

open scoped ENNReal
open InnerProductSpace
open KnotHolonomy.ProofExecution20261113

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1444:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let path ← IO.getEnv "B1423_AUTHOR_BOUNDARIES"
  let cwd ← IO.Process.getCurrentDir
  let path := path.orElse fun _ =>
    if cwd.fileName == some "s" then some ".lake/build/log_b45a618abea4_B1423_BOUNDARIES.log" else none
  if let some path := path then
    IO.FS.withFile path .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private abbrev X := EuclideanSpace ℝ (Fin 4)
private abbrev Matrix4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev axis (i : Fin 4) : X := EuclideanSpace.single i 1

private def affineHomeomorph (x₀ : X) (L : X ≃L[ℝ] X) : X ≃ₜ X where
  toFun := fun x => x₀ + L x
  invFun := fun y => L.symm (y - x₀)
  left_inv := fun x => by simp
  right_inv := fun y => by simp only [ContinuousLinearEquiv.apply_symm_apply]; abel
  continuous_toFun := continuous_const.add L.continuous
  continuous_invFun := L.symm.continuous.comp (continuous_id.sub continuous_const)

private abbrev diffAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : X → F) (i : Fin 4) (x : X) : F := fderiv ℝ f x (axis i)

private abbrev scalarOp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : X → Matrix4) (b : Fin 4 → X → F →L[ℝ] F) (c : X → F →L[ℝ] F)
    (f : X → F) (x : X) : F :=
  -(∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv Matrix4 Matrix.inv (g x)) i j) •
    diffAt (diffAt f j) i x) + (∑ i : Fin 4, b i x (diffAt f i x)) + c x (f x)

private abbrev LocalTest {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set X) (v : X → F) : Prop := ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U

private theorem operator_zero_off_test {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : X → Matrix4} {b : Fin 4 → X → F →L[ℝ] F} {c : X → F →L[ℝ] F}
    {U : Set X} {f : X → F} (hf : LocalTest U f) {x : X} (hx : x ∉ U) :
    scalarOp g b c f x = 0 := by
  have hG : f =ᶠ[𝓝 x] (fun _ => 0) := by
    have hClosed : IsClosed (tsupport f) := isClosed_closure
    have hOut : x ∈ (tsupport f)ᶜ := fun h => hx (hf.2.2 h)
    filter_upwards [hClosed.isOpen_compl.mem_nhds hOut] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hD (i : Fin 4) : diffAt f i =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hG.fderiv (𝕜 := ℝ)] with y hy
    change fderiv ℝ f y (axis i) = 0
    rw [hy]
    exact congrArg (fun D : X →L[ℝ] F => D (axis i))
      (fderiv_const_apply (𝕜 := ℝ) (x := y) (0 : F))
  have hDD (i j : Fin 4) : diffAt (diffAt f j) i x = 0 := by
    change fderiv ℝ (diffAt f j) x (axis i) = 0
    rw [(hD j).fderiv_eq]
    exact congrArg (fun D : X →L[ℝ] F => D (axis i))
      (fderiv_const_apply (𝕜 := ℝ) (x := x) (0 : F))
  change -(∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv Matrix4 Matrix.inv (g x)) i j) •
    diffAt (diffAt f j) i x) + (∑ i : Fin 4, b i x (diffAt f i x)) + c x (f x) = 0
  simp only [hDD, fun i => (hD i).eq_of_nhds, hG.eq_of_nhds,
    smul_zero, map_zero, Finset.sum_const_zero, neg_zero, add_zero]

private theorem derivative_post {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (R : F →L[ℝ] G) {f : X → F}
    (hf : Differentiable ℝ f) (i : Fin 4) (x : X) :
    diffAt (R ∘ f) i x = R (diffAt f i x) := by
  exact congrArg (fun D : X →L[ℝ] G => D (axis i))
    (R.hasFDerivAt.comp x (hf x).hasFDerivAt).fderiv

private theorem operator_conjugation {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (R : F ≃ₗᵢ[ℝ] G)
    (g : X → Matrix4) (b : Fin 4 → X → G →L[ℝ] G) (c : X → G →L[ℝ] G)
    {f : X → F} (hf : ContDiff ℝ ∞ f) (x : X) :
    let inMap := R.toContinuousLinearEquiv.toContinuousLinearMap
    let outMap := R.symm.toContinuousLinearEquiv.toContinuousLinearMap
    let b' := fun i x => outMap.comp ((b i x).comp inMap)
    let c' := fun x => outMap.comp ((c x).comp inMap)
    scalarOp g b c (R ∘ f) x = R (scalarOp g b' c' f x) := by
  intro inMap outMap b' c'
  have hd (i : Fin 4) (y : X) : diffAt (R ∘ f) i y = R (diffAt f i y) :=
    derivative_post inMap (hf.differentiable (by simp)) i y
  have hdd (i j : Fin 4) : diffAt (diffAt (R ∘ f) j) i x = R (diffAt (diffAt f j) i x) := by
    have hfun : diffAt (R ∘ f) j = inMap ∘ diffAt f j := funext (hd j)
    rw [hfun]
    exact derivative_post inMap
      (((hf.fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiff_const : ContDiff ℝ ∞ (fun _ : X => axis j))).differentiable (by simp)) i x
  have hb (i : Fin 4) : R (b' i x (diffAt f i x)) = b i x (R (diffAt f i x)) :=
    R.apply_symm_apply _
  have hc : R (c' x (f x)) = c x (R (f x)) := R.apply_symm_apply _
  change -(∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv Matrix4 Matrix.inv (g x)) i j) •
      diffAt (diffAt (R ∘ f) j) i x) + (∑ i : Fin 4, b i x (diffAt (R ∘ f) i x)) + c x (R (f x)) =
    R (-(∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv Matrix4 Matrix.inv (g x)) i j) •
      diffAt (diffAt f j) i x) + (∑ i : Fin 4, b' i x (diffAt f i x)) + c' x (f x))
  simp only [hd,hdd,map_add,map_neg,map_sum,map_smul,hb,hc]

private theorem restrict_integral_of_zero_off {μ : Measure X} {U : Set X}
    (hU : MeasurableSet U) (f : X → ℝ) (hf : ∀ x ∉ U, f x = 0) :
    (∫ x, f x ∂μ.restrict U) = ∫ x, f x ∂μ := by
  rw [← integral_indicator hU]
  congr 1
  funext x
  by_cases h : x ∈ U
  · exact indicator_of_mem h _
  · rw [indicator_of_notMem h,hf x h]

run_cmd recordBoundary "SHARED_AFFINE_TEST_HELPERS_READY"

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_normalized_full_axis_weak_pair_gains_two_jet_orders_at_every_smaller_radius :
let E := Model 4;
  let A := ASDAdjoint.AdjointModel;
  let EndA := A →L[ℝ] A;
  let Mat := Matrix (Fin 4) (Fin 4) ℝ;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let vol := (volume : Measure E);
  ∀ (U : Set E) (x₀ : E), IsOpen U → x₀ ∈ U →
    ∀ (gram : E → Mat) (lower : Fin 4 → E → EndA) (zero : E → EndA)
      (ρ : E → ℝ),
      ContDiffOn ℝ ∞ gram U → (∀ x ∈ U, (gram x).PosDef) →
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) → ContDiffOn ℝ ∞ zero U →
      ContDiffOn ℝ ∞ ρ U → (∀ x ∈ U, 0 < ρ x) →
      let phys := (vol.restrict U).withDensity (fun x => ENNReal.ofReal (ρ x));
      let P := fun (f : E → A) (x : E) =>
        -(∑ i : Fin 4, ∑ j : Fin 4,
          ((@Inv.inv Mat Matrix.inv (gram x)) i j) •
            fderiv ℝ (fun y => fderiv ℝ f y (d j)) x (d i)) +
        (∑ i : Fin 4, lower i x (fderiv ℝ f x (d i))) + zero x (f x);
      let r := Module.finrank ℝ A;
      let F := EuclideanSpace ℝ (Fin r);
      let lith := (stdOrthonormalBasis ℝ A).repr;
      let read := lith.toContinuousLinearEquiv.toContinuousLinearMap;
      let put := lith.symm.toContinuousLinearEquiv.toContinuousLinearMap;
      let openBox : Set E := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
      let Test := fun (O : Set E) (v : E → F) =>
        ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
      let δ := fun (v : E → F) (i : Fin 4) (x : E) => fderiv ℝ v x (d i);
      ∃ L : E ≃L[ℝ] E,
        let coord := fun x : E => x₀ + L x;
        let Uhat := coord ⁻¹' U;
        let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
        let gHat : E → Mat := fun x i j =>
          ∑ k : Fin 4, ∑ l : Fin 4, (L (d i)).ofLp k * gram (coord x) k l * (L (d j)).ofLp l;
        let lowerHat : Fin 4 → E → F →L[ℝ] F := fun i x =>
          read.comp ((∑ j : Fin 4, (L.symm (d j)).ofLp i • lower j (coord x)).comp put);
        let zeroHat := fun x => read.comp ((zero (coord x)).comp put);
        let rhoHat := ρ ∘ coord;
        let Pnorm := fun (f : E → F) (x : E) =>
          -(∑ i : Fin 4, ∑ j : Fin 4,
            ((@Inv.inv Mat Matrix.inv (gHat x)) i j) • δ (fun y => δ f j y) i x) +
            (∑ i : Fin 4, lowerHat i x (δ f i x)) + zeroHat x (f x);
        IsOpen Uhat ∧ 0 ∈ Uhat ∧ gHat 0 = 1 ∧
        ContDiffOn ℝ ∞ gHat Uhat ∧ (∀ x ∈ Uhat, Matrix.PosDef (gHat x)) ∧
        (∀ i, ContDiffOn ℝ ∞ (lowerHat i) Uhat) ∧ ContDiffOn ℝ ∞ zeroHat Uhat ∧
        ContDiffOn ℝ ∞ rhoHat Uhat ∧ (∀ x ∈ Uhat, 0 < rhoHat x) ∧
        0 < jac ∧ Measure.map coord (volume : Measure E) = ENNReal.ofReal (jac⁻¹) • volume ∧
        (∀ (f : E → A), ContDiff ℝ ∞ f → ∀ x ∈ Uhat,
          Pnorm (fun y => lith (f (coord y))) x = lith (P f (coord x))) ∧
        ∃ R > (0 : ℝ), Metric.closedBall (0 : E) R ⊆ Uhat ∩ openBox ∧
          ∀ (r : ℝ), 0 < r → r ≤ R →
          let outer := Metric.ball (0 : E) r;
          let innerBall := Metric.ball (0 : E) (r/2);
          let outerFlat := vol.restrict outer;
          let innerFlat := vol.restrict innerBall;
          let outerPhys := outerFlat.withDensity (fun x => ENNReal.ofReal (rhoHat x));
          ∃ D > (0 : ℝ),
          ∀ k : ℕ, ∃ Creg > (0 : ℝ),
            ∀ (u f : Lp A 2 phys),
              (∀ v : E → A, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ U →
                (∫ x : E, inner ℝ (u x) (P v x) ∂phys) = ∫ x : E, inner ℝ (f x) (v x) ∂phys) →
              ∃ uB fB : Lp F 2 outerPhys,
                (fun x : E => uB x) =ᵐ[outerPhys] (fun x => lith (u (coord x))) ∧
                (fun x : E => fB x) =ᵐ[outerPhys] (fun x => lith (f (coord x))) ∧
                ‖uB‖ ≤ D * ‖u‖ ∧ ‖fB‖ ≤ D * ‖f‖ ∧
                (∀ v, Test outer v →
                  (∫ x : E, inner ℝ (uB x) (Pnorm v x) ∂outerPhys) =
                    ∫ x : E, inner ℝ (fB x) (v x) ∂outerPhys) ∧
                ∀ source : List (Fin 4) → Lp F 2 outerFlat,
                  (fun x : E => source [] x) =ᵐ[outerFlat] (fun x => fB x) →
                  (∀ (word : List (Fin 4)) (i : Fin 4), word.length < k → ∀ v, Test outer v →
                    (∫ x : E, inner ℝ (source (i :: word) x) (v x) ∂outerFlat) =
                      -(∫ x : E, inner ℝ (source word x) (δ v i x) ∂outerFlat)) →
                  ∃ jets : List (Fin 4) → Lp F 2 innerFlat,
                    (fun x : E => jets [] x) =ᵐ[innerFlat] (fun x => uB x) ∧
                    (∀ (word : List (Fin 4)) (i : Fin 4), word.length < k + 2 → ∀ v, Test innerBall v →
                      (∫ x : E, inner ℝ (jets (i :: word) x) (v x) ∂innerFlat) =
                        -(∫ x : E, inner ℝ (jets word x) (δ v i x) ∂innerFlat)) ∧
                    ∀ (m : ℕ) (i : Fin m → Fin 4), m ≤ k + 2 →
                      ‖jets (List.ofFn i)‖ ≤ Creg *
                        (‖u‖ + ‖f‖ + ∑ j : Fin (k + 1), ∑ a : Fin j.val → Fin 4, ‖source (List.ofFn a)‖) := by
  classical
  intro E A EndA Mat d vol U x₀ hU hx₀ gram lower zero ρ hg hgpos hb hc hρ hρpos phys P
    r F lith read put openBox Test δ
  obtain ⟨L,hUhat,hOrigin,hGzero,hGram,hGramPos,hLow,hZer,hJac,hVol,hOp,_⟩ :=
    OriginalASDScalarPhysicalChartNormalizesItsActualGramAndDeck.the_same_physical_scalar_operator_normalizes_its_actual_gram_and_deck
      A U x₀ hU hx₀ gram lower zero hg hgpos hb hc
  let e := affineHomeomorph x₀ L
  let Uhat := e ⁻¹' U
  let gramHat : E → Mat := fun x i j =>
    ∑ k : Fin 4, ∑ l : Fin 4, (L (d i)).ofLp k * gram (e x) k l * (L (d j)).ofLp l
  let lowerHat : Fin 4 → E → EndA := fun i x => ∑ j : Fin 4, (L.symm (d j)).ofLp i • lower j (e x)
  let zeroHat := zero ∘ e
  let ρhat := ρ ∘ e
  let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|
  let physHat := (vol.restrict Uhat).withDensity (fun x => ENNReal.ofReal (ρhat x))
  let PHat := scalarOp gramHat lowerHat zeroHat
  have hJacNe : ENNReal.ofReal jac⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hJac)).ne'
  have hESmooth : ContDiff ℝ ∞ (e : E → E) := contDiff_const.add L.contDiff
  have hBackSmooth : ContDiff ℝ ∞ (e.symm : E → E) :=
    L.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  let I : F ≃ₗᵢ[ℝ] A := lith.symm
  let bC : Fin 4 → E → F →L[ℝ] F := fun i x => read.comp ((lowerHat i x).comp put)
  let cC : E → F →L[ℝ] F := fun x => read.comp ((zeroHat x).comp put)
  let PC := scalarOp gramHat bC cC
  obtain ⟨_,hρHat,hρPosHat,_,hPhysMap,_,_,_,_,hMemPhys,_,_,hWeakEq,_⟩ :=
    OriginalASDAffineNormalizationTransportsItsActualPhysicalWeakTests.same_affine_normalization_preserves_the_actual_Green_and_first_weak_jet
      A x₀ L hJac hVol U hU ρ hρ hρpos
  have hBox : IsOpen openBox := by
    have he : openBox = ⋂ i : Fin 4, (EuclideanSpace.proj i : E → ℝ) ⁻¹' Ioo (-Real.pi) Real.pi := by
      ext x
      simp only [openBox, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
      all_goals rfl
    rw [he]
    exact isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous)
  let O := Uhat ∩ openBox
  have hO : IsOpen O := hUhat.inter hBox
  have hOzero : (0 : E) ∈ O := ⟨hOrigin,fun i => ⟨by
    change -Real.pi < 0
    linarith [Real.pi_pos], by
    change (0 : ℝ) < Real.pi
    exact Real.pi_pos⟩⟩
  have hGramOne : gramHat 0 = (1 : Mat) := by
    refine hGzero.trans ?_
    ext i j
    exact (Matrix.one_apply (i := i) (j := j)).symm
  have hbC (i : Fin 4) : ContDiffOn ℝ ∞ (bC i) Uhat :=
    contDiffOn_const.clm_comp ((hLow i).clm_comp contDiffOn_const)
  have hcC : ContDiffOn ℝ ∞ cC Uhat :=
    contDiffOn_const.clm_comp (hZer.clm_comp contDiffOn_const)
  have hPoint (f : E → A) (hf : ContDiff ℝ ∞ f) (x : E) (hx : x ∈ Uhat) :
      PC (fun y => lith (f (e y))) x = lith (P f (e x)) := by
    have hr : ContDiff ℝ ∞ (fun y => lith (f (e y))) :=
      read.contDiff.comp (hf.comp hESmooth)
    have hC := operator_conjugation I gramHat lowerHat zeroHat hr x
    change PHat (I ∘ fun y => lith (f (e y))) x = I (PC (fun y => lith (f (e y))) x) at hC
    have he : (I ∘ fun y => lith (f (e y))) = fun y => f (e y) := by
      funext y
      exact lith.symm_apply_apply _
    rw [he] at hC
    have hAffine : PHat (fun y => f (e y)) x = P f (e x) := hOp f hf x hx
    apply I.injective
    exact (hC.symm.trans hAffine).trans (lith.symm_apply_apply _).symm
  obtain ⟨R₀,hR₀,hR₀O,hHigher⟩ :=
    OriginalASDLocalInhomogeneousEquationReturnsTheSameUnweightedScalarJet.the_same_actual_local_scalar_solution_has_its_unweighted_ordered_jets
      r O 0 hO hOzero inter_subset_right gramHat bC cC ρhat
      (hGram.mono inter_subset_left) (fun x hx => hGramPos x hx.1) hGramOne
      (fun i => (hbC i).mono inter_subset_left) (hcC.mono inter_subset_left)
      (hρHat.mono inter_subset_left) (fun x hx => hρPosHat x hx.1)
  let R := R₀/2
  have hR : 0 < R := half_pos hR₀
  have hRR₀ : R < R₀ := half_lt_self hR₀
  have hRO : Metric.closedBall (0 : E) R ⊆ O :=
    (Metric.closedBall_subset_closedBall hRR₀.le).trans hR₀O
  run_tac liftM (recordBoundary "SAME_NORMALIZED_GRAM_COLOR_OPERATOR_AND_FIXED_OUTER_RADIUS")
  refine ⟨L,hUhat,hOrigin,hGramOne,hGram,hGramPos,hbC,hcC,hρHat,hρPosHat,hJac,hVol,hPoint,
    R,hR,hRO,?_⟩
  intro rad hRad hRadLe outer innerBall outerFlat innerFlat outerPhys
  have hRadO : Metric.closedBall (0 : E) rad ⊆ O :=
    (Metric.closedBall_subset_closedBall hRadLe).trans hRO
  have hOuter : outer ⊆ Uhat := (Metric.ball_subset_closedBall.trans hRadO).trans inter_subset_left
  have hRestr : outerPhys = physHat.restrict outer := by
    change (vol.restrict outer).withDensity _ = ((vol.restrict Uhat).withDensity _).restrict outer
    rw [restrict_withDensity Metric.isOpen_ball.measurableSet,
      Measure.restrict_restrict_of_subset hOuter]
    rfl
  have hLe : outerPhys ≤ physHat := hRestr ▸ Measure.restrict_le_self
  let mass : ℝ≥0∞ := ENNReal.ofReal jac⁻¹
  let factor : ℝ≥0∞ := mass ^ ((1 / (2 : ℝ≥0∞)).toReal)
  let D : ℝ := 1 + factor.toReal
  have hOneD : 1 ≤ D := by
    dsimp only [D]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hD : 0 < D := zero_lt_one.trans_le hOneD
  have hPull (v : Lp A 2 phys) : MemLp (fun x => v (e x)) 2 physHat :=
    (hMemPhys (fun x => v x)).mp (Lp.memLp v)
  let pulled (v : Lp A 2 phys) : E → F := fun x => lith (v (e x))
  have hFullMem (v : Lp A 2 phys) : MemLp (pulled v) 2 physHat :=
    read.comp_memLp' (hPull v)
  have hLocalMem (v : Lp A 2 phys) : MemLp (pulled v) 2 outerPhys := (hFullMem v).mono_measure hLe
  let restrictRead (v : Lp A 2 phys) : Lp F 2 outerPhys := (hLocalMem v).toLp (pulled v)
  have hScaleNorm (v : Lp A 2 phys) :
      eLpNorm (v ∘ e) 2 physHat = factor * eLpNorm v 2 phys := by
    have hMeasure : Measure.map e physHat = mass • phys := hPhysMap
    have hMeas : AEStronglyMeasurable (fun x => v x) (Measure.map e physHat) := by
      rw [hMeasure]
      exact (Lp.aestronglyMeasurable v).smul_measure mass
    calc
      _ = eLpNorm v 2 (Measure.map e physHat) :=
        (eLpNorm_map_measure hMeas e.toMeasurableEquiv.measurable.aemeasurable).symm
      _ = _ := by
        rw [hMeasure, eLpNorm_smul_measure_of_ne_top (by norm_num) _ mass (Lp.aestronglyMeasurable v)]
        rfl
  have hNorm (v : Lp A 2 phys) : ‖restrictRead v‖ ≤ D * ‖v‖ := by
    have hIso : eLpNorm (pulled v) 2 physHat = eLpNorm (v ∘ e) 2 physHat :=
      eLpNorm_congr_norm_ae (hFullMem v).aestronglyMeasurable (hPull v).aestronglyMeasurable
        (Eventually.of_forall fun x => lith.norm_map _)
    change ‖(hLocalMem v).toLp (pulled v)‖ ≤ _
    rw [Lp.norm_toLp]
    calc
      _ ≤ (eLpNorm (pulled v) 2 physHat).toReal :=
        ENNReal.toReal_mono (hFullMem v).eLpNorm_ne_top (eLpNorm_mono_measure (pulled v) hLe)
      _ = factor.toReal * ‖v‖ := by rw [hIso,hScaleNorm,ENNReal.toReal_mul,Lp.norm_def]
      _ ≤ D * ‖v‖ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) (norm_nonneg v)
  run_tac liftM (recordBoundary "SAME_MEASURE_SCALING_BOUNDS_BOTH_PHYSICAL_VALUES")
  refine ⟨D,hD,?_⟩
  intro k
  obtain ⟨C,hC,hSolve⟩ := hHigher rad hRad (hRadLe.trans_lt hRR₀) k
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro u f hWeak
  let uB := restrictRead u
  let fB := restrictRead f
  have hURead : (fun x : E => uB x) =ᵐ[outerPhys] pulled u := (hLocalMem u).coeFn_toLp
  have hFRead : (fun x : E => fB x) =ᵐ[outerPhys] pulled f := (hLocalMem f).coeFn_toLp
  have hConverted (v : Lp A 2 phys) :
      (fun x : E => I (restrictRead v x)) =ᵐ[outerPhys] fun x => v (e x) := by
    filter_upwards [(hLocalMem v).coeFn_toLp] with x hx
    exact (congrArg I hx).trans (lith.symm_apply_apply _)
  have hWeakConj := (hWeakEq P (fun x => u x) (fun x => f x)).mp
    (fun v hv => hWeak v hv.1 hv.2.1 hv.2.2)
  have hWeakHat (v : E → A) (hv : LocalTest Uhat v) :
      (∫ x, inner ℝ (u (e x)) (PHat v x) ∂physHat) =
        ∫ x, inner ℝ (f (e x)) (v x) ∂physHat := by
    let vback := v ∘ e.symm
    have hV : vback ∘ e = v := funext fun y => congrArg v (e.symm_apply_apply y)
    have hC : ContDiff ℝ ∞ vback := hv.1.comp hBackSmooth
    have hOpHat (x : E) (hx : x ∈ Uhat) : PHat v x = P vback (e x) :=
      (congrArg (fun w => PHat w x) hV.symm).trans (hOp vback hC x hx)
    calc
      _ = ∫ x, inner ℝ (u (e x)) (P vback (e x)) ∂physHat := by
        apply integral_congr_ae
        filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le
          (ae_restrict_mem (μ := vol) hUhat.measurableSet)] with x hx
        exact congrArg (inner ℝ (u (e x))) (hOpHat x hx)
      _ = _ := hWeakConj v hv
  have hWeakB (v : E → F) (hv : Test outer v) :
      (∫ x, inner ℝ (uB x) (PC v x) ∂outerPhys) =
        ∫ x, inner ℝ (fB x) (v x) ∂outerPhys := by
    let vA := I ∘ v
    have hvA : LocalTest outer vA := ⟨put.contDiff.comp hv.1,
      hv.2.1.comp_left I.map_zero,(tsupport_comp_subset I.map_zero v).trans hv.2.2⟩
    have hLeft :
        (∫ x, inner ℝ (uB x) (PC v x) ∂outerPhys) =
          ∫ x, inner ℝ (u (e x)) (PHat vA x) ∂physHat := by
      calc
        _ = ∫ x, inner ℝ (u (e x)) (PHat vA x) ∂outerPhys := by
          apply integral_congr_ae
          filter_upwards [hConverted u] with x hu
          have hc' := operator_conjugation I gramHat lowerHat zeroHat hv.1 x
          change PHat vA x = I (PC v x) at hc'
          exact ((I.inner_map_map (uB x) (PC v x)).symm.trans
            (congrArg₂ (inner ℝ) hu hc'.symm))
        _ = _ := by
          rw [hRestr]
          apply restrict_integral_of_zero_off Metric.isOpen_ball.measurableSet
          intro x hx
          rw [show PHat vA x = 0 from operator_zero_off_test hvA hx,inner_zero_right]
    have hRight :
        (∫ x, inner ℝ (fB x) (v x) ∂outerPhys) =
          ∫ x, inner ℝ (f (e x)) (vA x) ∂physHat := by
      calc
        _ = ∫ x, inner ℝ (f (e x)) (vA x) ∂outerPhys := by
          apply integral_congr_ae
          filter_upwards [hConverted f] with x hf
          exact ((I.inner_map_map (fB x) (v x)).symm.trans
            (congrArg (fun a => inner ℝ a (vA x)) hf))
        _ = _ := by
          rw [hRestr]
          apply restrict_integral_of_zero_off Metric.isOpen_ball.measurableSet
          intro x hx
          rw [show vA x = 0 from image_eq_zero_of_notMem_tsupport (fun h => hx (hvA.2.2 h)),
            inner_zero_right]
    exact hLeft.trans ((hWeakHat vA ⟨hvA.1,hvA.2.1,hvA.2.2.trans hOuter⟩).trans hRight.symm)
  run_tac liftM (recordBoundary "BOTH_AFFINE_WEAK_PAIRINGS_AND_BOTH_RESTRICTED_REPRESENTATIVES")
  refine ⟨uB,fB,hURead,hFRead,hNorm u,hNorm f,hWeakB,?_⟩
  intro source hSource0 hSourceD
  obtain ⟨jets,hRead0,hJetD,hJetBound⟩ := hSolve uB fB hWeakB source hSource0 hSourceD
  refine ⟨jets,hRead0,hJetD,?_⟩
  intro m i hm
  let S : ℝ := ∑ j : Fin (k + 1), ∑ a : Fin j.val → Fin 4, ‖source (List.ofFn a)‖
  have hS : 0 ≤ S :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hSourceScale : S ≤ D * S := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hOneD hS
  have hData : ‖uB‖ + ‖fB‖ + S ≤ D * (‖u‖ + ‖f‖ + S) := by
    rw [mul_add,mul_add]
    exact add_le_add (add_le_add (hNorm u) (hNorm f)) hSourceScale
  calc
    _ ≤ C * (‖uB‖ + ‖fB‖ + S) := hJetBound m i hm
    _ ≤ C * (D * (‖u‖ + ‖f‖ + S)) := mul_le_mul_of_nonneg_left hData hC.le
    _ = (C * D) * (‖u‖ + ‖f‖ + S) := (mul_assoc _ _ _).symm

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_normalized_full_axis_weak_pair_gains_two_jet_orders_at_every_smaller_radius

end KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedFullAxisEquationGainsTwoJetsOnEverySmallerBall
