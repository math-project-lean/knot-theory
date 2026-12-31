import KnotHolonomy.ProofExecution20261113.OriginalASDScalarPhysicalChartNormalizesItsActualGramAndDeck
import KnotHolonomy.ProofExecution20261113.OriginalASDAffineNormalizationTransportsItsActualPhysicalWeakTests
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredReciprocalLocalEquationHasEveryOrderedWeakJet
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakDensityHasItsUniqueSmoothPhysicalLocalRepresentative
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceCokernelHasItsActualFullAxisDistribution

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredCoverCokernelHasItsPhysicalSmoothLocalLift

open scoped ENNReal
open InnerProductSpace
open KnotHolonomy.ProofExecution20261113

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1398:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let path ← IO.getEnv "B1398_AUTHOR_BOUNDARIES"
  let cwd ← IO.Process.getCurrentDir
  let path := path.orElse fun _ =>
    if cwd.fileName == some "s" then some ".lake/build/log_7e57c6792b74_B1398_BOUNDARIES.log" else none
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

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 28000000 in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_same_measured_elliptic_cover_value_has_its_native_smooth_reciprocal_local_representative :
let E := Model 4;
  let A := ASDAdjoint.AdjointModel;
  let EndA := A →L[ℝ] A;
  let Mat := Matrix (Fin 4) (Fin 4) ℝ;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let vol := (volume : Measure E);
  ∀ (U : Set E) (x₀ : E), IsOpen U → x₀ ∈ U →
    ∀ (gram : E → Mat) (lower : Fin 4 → E → EndA) (zero : E → EndA)
      (ρ φ : E → ℝ),
      ContDiffOn ℝ ∞ gram U → (∀ x ∈ U, (gram x).PosDef) →
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) → ContDiffOn ℝ ∞ zero U →
      ContDiffOn ℝ ∞ ρ U → (∀ x ∈ U, 0 < ρ x) →
      ContDiffOn ℝ ∞ φ U → (∀ x ∈ U, 0 < φ x) →
      let phys := (vol.restrict U).withDensity (fun x => ENNReal.ofReal (ρ x));
      let P := fun (f : E → A) (x : E) =>
        -(∑ i : Fin 4, ∑ j : Fin 4,
          ((@Inv.inv Mat Matrix.inv (gram x)) i j) •
            fderiv ℝ (fun y => fderiv ℝ f y (d j)) x (d i)) +
        (∑ i : Fin 4, lower i x (fderiv ℝ f x (d i))) + zero x (f x);
      ∀ (uG : Lp A 2 phys),
        (∀ f : E → A, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
          (∫ x : E, inner ℝ (uG x) (P f x) ∂phys) = 0) →
      ∀ raw : E → A,
        raw =ᵐ[phys] (fun x : E => (φ x)⁻¹ • uG x) →
        ∃ (W : Set E) (s : E → A),
          IsOpen W ∧ x₀ ∈ W ∧ IsCompact (closure W) ∧ closure W ⊆ U ∧
          ContDiffOn ℝ ∞ s W ∧ s =ᵐ[vol.restrict W] raw ∧
          ∀ s' : E → A, ContinuousOn s' W → s' =ᵐ[vol.restrict W] raw →
            EqOn s' s W := by
  classical
  intro E A EndA Mat d vol U x₀ hU hx₀ gram lower zero ρ φ
    hg hgpos hb hc hρ hρpos hφ hφpos phys P uG hWeak raw hRaw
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
  let φhat := φ ∘ e
  let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|
  let physHat := (vol.restrict Uhat).withDensity (fun x => ENNReal.ofReal (ρhat x))
  let PHat := scalarOp gramHat lowerHat zeroHat
  have hJacNe : ENNReal.ofReal jac⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hJac)).ne'
  have hESmooth : ContDiff ℝ ∞ (e : E → E) := contDiff_const.add L.contDiff
  have hBackSmooth : ContDiff ℝ ∞ (e.symm : E → E) :=
    L.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have hφHat : ContDiffOn ℝ ∞ φhat Uhat :=
    hφ.comp hESmooth.contDiffOn (fun _ hx => hx)
  obtain ⟨_,hρHat,hρPosHat,_,hPhysMap,_,_,_,hTestBack,hMemPhys,_,_,hWeakEq,_⟩ :=
    OriginalASDAffineNormalizationTransportsItsActualPhysicalWeakTests.same_affine_normalization_preserves_the_actual_Green_and_first_weak_jet
      A x₀ L hJac hVol U hU ρ hρ hρpos
  have hMemHat : MemLp (fun x => uG (e x)) 2 physHat :=
    (hMemPhys (fun x => uG x)).mp (Lp.memLp uG)
  have hWeakGiven (f : E → A) (hf : LocalTest U f) :
      (∫ x, inner ℝ (uG x) (P f x) ∂phys) = ∫ x, inner ℝ (0 : A) (f x) ∂phys := by
    simpa only [inner_zero_left,integral_zero] using hWeak f hf.1 hf.2.1 hf.2.2
  have hWeakConj := (hWeakEq P (fun x => uG x) (fun _ => (0 : A))).mp hWeakGiven
  have hOpHat (v : E → A) (hv : LocalTest Uhat v) (x : E) (hx : x ∈ Uhat) :
      PHat v x = P (v ∘ e.symm) (e x) := by
    let vback := v ∘ e.symm
    have hV : vback ∘ e = v := funext fun y => congrArg v (e.symm_apply_apply y)
    have hC : ContDiff ℝ ∞ vback := hv.1.comp hBackSmooth
    exact (congrArg (fun w => PHat w x) hV.symm).trans (hOp vback hC x hx)
  have hWeakHat (f : E → A) (hf : LocalTest Uhat f) :
      (∫ x, inner ℝ (uG (e x)) (PHat f x) ∂physHat) = 0 := by
    have hEq : ∫ x, inner ℝ (uG (e x)) (PHat f x) ∂physHat =
        ∫ x, inner ℝ (uG (e x)) (P (f ∘ e.symm) (e x)) ∂physHat := by
      apply integral_congr_ae
      filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le
        (ae_restrict_mem (μ := vol) hUhat.measurableSet)] with x hx
      exact congrArg (inner ℝ (uG (e x))) (hOpHat f hf x hx)
    rw [hEq]
    have hConjEq :
        (∫ x, inner ℝ (uG (e x)) (P (f ∘ e.symm) (e x)) ∂physHat) =
          ∫ x, inner ℝ (0 : A) (f x) ∂physHat := hWeakConj f hf
    exact hConjEq.trans (by simp only [inner_zero_left,integral_zero])
  run_tac liftM (recordBoundary "AFFINE_WEAK_MEASURED_VALUE")

  let r := Module.finrank ℝ A
  let C := EuclideanSpace ℝ (Fin r)
  let I : C ≃ₗᵢ[ℝ] A := (stdOrthonormalBasis ℝ A).repr.symm
  let put := I.toContinuousLinearEquiv.toContinuousLinearMap
  let read := I.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let bC : Fin 4 → E → C →L[ℝ] C := fun i x => read.comp ((lowerHat i x).comp put)
  let cC : E → C →L[ℝ] C := fun x => read.comp ((zeroHat x).comp put)
  let PC := scalarOp gramHat bC cC
  let openBox : Set E := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi}
  have hBox : IsOpen openBox := by
    have he : openBox = ⋂ i : Fin 4, (EuclideanSpace.proj i : E → ℝ) ⁻¹' Ioo (-Real.pi) Real.pi := by
      ext x
      simp only [openBox, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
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
  have hbC (i : Fin 4) : ContDiffOn ℝ ∞ (bC i) O :=
    contDiffOn_const.clm_comp (((hLow i).mono inter_subset_left).clm_comp contDiffOn_const)
  have hcC : ContDiffOn ℝ ∞ cC O :=
    contDiffOn_const.clm_comp ((hZer.mono inter_subset_left).clm_comp contDiffOn_const)
  obtain ⟨R,hR,hRO,hJets⟩ :=
    OriginalASDMeasuredReciprocalLocalEquationHasEveryOrderedWeakJet.the_same_measured_reciprocal_equation_supplies_all_weak_orders_on_one_physical_ball
      r O 0 hO hOzero inter_subset_right gramHat bC cC ρhat
      (hGram.mono inter_subset_left) (fun x hx => hGramPos x hx.1) hGramOne hbC hcC
      (hρHat.mono inter_subset_left) (fun x hx => hρPosHat x hx.1)
  let Rout := R/2
  let T := Metric.ball (0 : E) Rout
  let B := Metric.ball (0 : E) (Rout/2)
  let mB := vol.restrict B
  let physT := (vol.restrict T).withDensity (fun x => ENNReal.ofReal (ρhat x))
  have hRt : 0 < Rout := half_pos hR
  have hRtR : Rout < R := half_lt_self hR
  have hT : T ⊆ Uhat :=
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hRtR.le)).trans
      (hRO.trans inter_subset_left)
  have hBcl : Metric.closedBall (0 : E) (Rout/2) ⊆ Uhat :=
    (Metric.closedBall_subset_closedBall ((half_lt_self hRt).le.trans hRtR.le)).trans
      (hRO.trans inter_subset_left)
  have hB : B ⊆ Uhat := Metric.ball_subset_closedBall.trans hBcl
  have hBT : B ⊆ T := Metric.ball_subset_ball (half_lt_self hRt).le
  have hRestr : physT = physHat.restrict T := by
    change (vol.restrict T).withDensity _ = ((vol.restrict Uhat).withDensity _).restrict T
    rw [restrict_withDensity Metric.isOpen_ball.measurableSet,
      Measure.restrict_restrict_of_subset hT]
  have hLeT : physT ≤ physHat := hRestr ▸ Measure.restrict_le_self
  have hMemT : MemLp (fun x => read (uG (e x))) 2 physT :=
    read.comp_memLp' (hMemHat.mono_measure hLeT)
  let uh := hMemT.toLp (fun x => read (uG (e x)))
  have hUh : (fun x => I (uh x)) =ᵐ[physT] fun x => uG (e x) := by
    filter_upwards [hMemT.coeFn_toLp] with x hx
    exact (congrArg I hx).trans (I.apply_symm_apply _)
  have hWeakT (f : E → C) (hf : LocalTest T f) :
      (∫ x, inner ℝ (uh x) (PC f x) ∂physT) = 0 := by
    let v := I ∘ f
    have hv : LocalTest T v := ⟨put.contDiff.comp hf.1,
      hf.2.1.comp_left I.map_zero,(tsupport_comp_subset I.map_zero f).trans hf.2.2⟩
    have hEqual :
        (∫ x, inner ℝ (uh x) (PC f x) ∂physT) =
          ∫ x, inner ℝ (uG (e x)) (PHat v x) ∂physT := by
      apply integral_congr_ae
      filter_upwards [hUh] with x hu
      have hg' := operator_conjugation I gramHat lowerHat zeroHat hf.1 x
      change PHat v x = I (PC f x) at hg'
      exact ((I.inner_map_map (uh x) (PC f x)).symm.trans
        (congrArg₂ (inner ℝ) hu hg'.symm))
    rw [hEqual,hRestr,restrict_integral_of_zero_off Metric.isOpen_ball.measurableSet]
    · exact hWeakHat v ⟨hv.1,hv.2.1,hv.2.2.trans hT⟩
    · intro x hx
      rw [show PHat v x = 0 from operator_zero_off_test hv hx,inner_zero_right]
  obtain ⟨Wc,hWc,_,hAll⟩ := hJets Rout hRt hRtR uh hWeakT
  obtain ⟨σ,hσ,hσRead,hσUnique,_⟩ :=
    OriginalASDWeakDensityHasItsUniqueSmoothPhysicalLocalRepresentative.the_actual_weak_density_and_native_weight_recover_the_unique_smooth_physical_local_value
      r I B Metric.isOpen_ball Wc hAll ρhat φhat
      (hρHat.mono hB) (fun x hx => hρPosHat x (hB hx))
      (hφHat.mono hB) (fun x hx => hφpos (e x) (hB hx))
  run_tac liftM (recordBoundary "SAME_ALL_ORDER_JETS_AND_WEIGHTED_REPRESENTATIVE")

  let W := e '' B
  let s := σ ∘ e.symm
  have hW : IsOpen W := e.isOpenMap _ Metric.isOpen_ball
  have hCenter : x₀ ∈ W := ⟨0,Metric.mem_ball_self (half_pos hRt),by simp [e,affineHomeomorph]⟩
  have hClosure : closure W ⊆ U := by
    change closure (e '' B) ⊆ U
    rw [← e.image_closure]
    exact image_subset_iff.mpr ((closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans hBcl)
  have hK : IsCompact (closure W) := by
    change IsCompact (closure (e '' B))
    rw [← e.image_closure]
    exact (isCompact_closedBall (0 : E) (Rout/2)).of_isClosed_subset isClosed_closure
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall) |>.image e.continuous
  have hMe : MapsTo e.symm W B := by
    rintro _ ⟨y,hy,rfl⟩
    simpa only [e.symm_apply_apply] using hy
  let eMeas : MeasurableEmbedding (e : E → E) := e.toMeasurableEquiv.measurableEmbedding
  have hRawHatM : (fun x => raw (e x)) =ᵐ[physHat] fun x => (φhat x)⁻¹ • uG (e x) := by
    apply (eMeas.ae_map_iff (μ := physHat) (p := fun x => raw x = (φ x)⁻¹ • uG x)).mp
    rw [show Measure.map e physHat = ENNReal.ofReal jac⁻¹ • phys from hPhysMap]
    exact (Measure.ae_ennreal_smul_measure_iff hJacNe).mpr hRaw
  have hRawT : (fun x => raw (e x)) =ᵐ[physT] fun x => (φhat x)⁻¹ • uG (e x) :=
    ae_mono hLeT hRawHatM
  have hRhoT : AEMeasurable (fun x => ENNReal.ofReal (ρhat x)) (vol.restrict T) :=
    ((hρHat.continuousOn.mono hT).aemeasurable Metric.isOpen_ball.measurableSet).ennreal_ofReal
  have hPhysRead :
      (fun x => ((ρhat x * φhat x)⁻¹) • I (Wc x)) =ᵐ[mB] fun x => raw (e x) := by
    have hUρ : ∀ᵐ x ∂vol.restrict T, I (uh x) = uG (e x) := by
      filter_upwards [(ae_withDensity_iff' hRhoT).mp hUh,
        ae_restrict_mem (μ := vol) (show MeasurableSet T from Metric.isOpen_ball.measurableSet)] with x hx hxT
      exact hx ((ENNReal.ofReal_pos.mpr (hρPosHat x (hT hxT))).ne')
    have hRawρ : ∀ᵐ x ∂vol.restrict T, raw (e x) = (φhat x)⁻¹ • uG (e x) := by
      filter_upwards [(ae_withDensity_iff' hRhoT).mp hRawT,
        ae_restrict_mem (μ := vol) (show MeasurableSet T from Metric.isOpen_ball.measurableSet)] with x hx hxT
      exact hx ((ENNReal.ofReal_pos.mpr (hρPosHat x (hT hxT))).ne')
    have hLeB : mB ≤ vol.restrict T := Measure.restrict_mono_set vol hBT
    filter_upwards [hWc,ae_mono hLeB hUρ,ae_mono hLeB hRawρ,
      ae_restrict_mem (μ := vol) (show MeasurableSet B from Metric.isOpen_ball.measurableSet)] with x hw hu hr hx
    change ((ρhat x * φhat x)⁻¹) • I (Wc x) = raw (e x)
    have hFactor : (ρhat x * φhat x)⁻¹ * ρhat x = (φhat x)⁻¹ := by
      have hρx : ρhat x ≠ 0 := (hρPosHat x (hB hx)).ne'
      rw [mul_inv_rev,mul_assoc,inv_mul_cancel₀ hρx,mul_one]
    rw [hw,map_smul,smul_smul,hFactor,hu,hr]
  have hPre : e ⁻¹' W = B := by
    exact e.injective.preimage_image B
  have hFlatMap : Measure.map e mB = ENNReal.ofReal jac⁻¹ • vol.restrict W := by
    calc
      _ = (Measure.map e vol).restrict W :=
        (congrArg (fun S => Measure.map e (vol.restrict S)) hPre.symm).trans
          (eMeas.restrict_map vol W).symm
      _ = _ := by rw [show Measure.map e vol = ENNReal.ofReal jac⁻¹ • vol from hVol,Measure.restrict_smul]
  have aeBack {f g : E → A} :
      (fun x => f (e x)) =ᵐ[mB] (fun x => g (e x)) ↔ f =ᵐ[vol.restrict W] g := by
    refine (eMeas.ae_map_iff (μ := mB) (p := fun x => f x = g x)).symm.trans ?_
    rw [hFlatMap]
    exact Measure.ae_ennreal_smul_measure_iff hJacNe
  have hRead : s =ᵐ[vol.restrict W] raw := aeBack.mp (by
    simpa only [s,Function.comp_apply,e.symm_apply_apply] using hσRead.trans hPhysRead)
  refine ⟨W,s,hW,hCenter,hK,hClosure,hσ.comp hBackSmooth.contDiffOn hMe,hRead,?_⟩
  intro s' hs' hsRead
  have hsC : ContinuousOn (s' ∘ e) B :=
    hs'.comp e.continuous.continuousOn (fun x hx => ⟨x,hx,rfl⟩)
  have hS' : (s' ∘ e) =ᵐ[mB] fun x => ((ρhat x * φhat x)⁻¹) • I (Wc x) :=
    (aeBack.mpr hsRead).trans hPhysRead.symm
  have hu := hσUnique (s' ∘ e) hsC hS'
  rintro _ ⟨x,hx,rfl⟩
  simpa only [s,Function.comp_apply,e.symm_apply_apply] using hu hx

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredCoverCokernelHasItsPhysicalSmoothLocalLift
