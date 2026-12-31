import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedInverseSuppliesItsFullAxisReferencePair
import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisReciprocalEquationUsesItsSamePrimalTestWithTheShiftedDensity
import KnotHolonomy.ProofExecution20261113.OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDExistingFullAxisPairHasItsSameShiftedPrimalEquation

universe u

open KnotHolonomy.ProofExecution20261113
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1463:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8379a5e8a93b_B1463_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev X4 := Model 4
private abbrev Ad := ASDAdjoint.AdjointModel
private abbrev EndAd := Ad →L[ℝ] Ad
private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev axis (i : Fin 4) : X4 := EuclideanSpace.single i 1

private theorem shifted_measure (U W : Set X4) (hW : IsOpen W)
    (hC : IsCompact (closure W)) (hWU : closure W ⊆ U) {rho w : X4 → ℝ}
    (hr : ContDiff ℝ ∞ rho) (hrPos : ∀ x, 0 < rho x)
    (hw : ContDiffOn ℝ ∞ w U) (hwPos : ∀ x ∈ U, 0 < w x) :
    let flat := (volume : Measure X4).restrict W
    let phys := flat.withDensity (fun x => ENNReal.ofReal (rho x))
    let rhoShift := fun x => rho x * (w x)^2
    let physShift := flat.withDensity (fun x => ENNReal.ofReal (rhoShift x))
    ContDiffOn ℝ ∞ rhoShift U ∧ (∀ x ∈ U, 0 < rhoShift x) ∧
    physShift = phys.withDensity (fun x => ENNReal.ofReal ((w x)^2)) ∧
    physShift ≪ phys ∧ phys ≪ physShift ∧ physShift ≪ flat ∧ flat ≪ physShift ∧
    AEMeasurable (fun x => ENNReal.ofReal ((w x)^2)) phys ∧
    ∃ M : ENNReal, M ≠ ⊤ ∧ physShift ≤ M • phys := by
  intro flat phys rhoShift physShift
  let r := fun x : X4 => ENNReal.ofReal (rho x)
  let q := fun x : X4 => ENNReal.ofReal ((w x)^2)
  have hWS : W ⊆ U := subset_closure.trans hWU
  have hSquare : ContDiffOn ℝ ∞ (fun x => (w x)^2) U := hw.pow 2
  have hrM : AEMeasurable r flat := hr.continuous.measurable.ennreal_ofReal.aemeasurable
  have hqM : AEMeasurable q flat :=
    ((hSquare.continuousOn.mono hWS).aemeasurable hW.measurableSet).ennreal_ofReal
  have hPF : phys ≪ flat := withDensity_absolutelyContinuous flat r
  have hFP : flat ≪ phys := by
    apply withDensity_absolutelyContinuous' hrM
    exact Eventually.of_forall (fun x => (ENNReal.ofReal_pos.mpr (hrPos x)).ne')
  have hqM' : AEMeasurable q phys := hqM.mono_ac hPF
  have hWP : ∀ᵐ x ∂phys, x ∈ W :=
    hPF.ae_le (ae_restrict_mem hW.measurableSet)
  have hEq : physShift = phys.withDensity q := by
    change flat.withDensity (fun x => ENNReal.ofReal (rho x * (w x)^2)) = _
    have hfun : (fun x => ENNReal.ofReal (rho x * (w x)^2)) = r * q :=
      funext fun x => ENNReal.ofReal_mul (hrPos x).le
    rw [hfun]
    exact withDensity_mul₀ hrM hqM
  have hSP : physShift ≪ phys := hEq ▸ withDensity_absolutelyContinuous phys q
  have hPS : phys ≪ physShift := by
    rw [hEq]
    apply withDensity_absolutelyContinuous' hqM'
    filter_upwards [hWP] with x hx
    exact (ENNReal.ofReal_pos.mpr (pow_pos (hwPos x (hWS hx)) _)).ne'
  obtain ⟨B,hB⟩ := hC.exists_bound_of_continuousOn (hSquare.continuousOn.mono hWU)
  let M := ENNReal.ofReal B
  have hBound : q ≤ᵐ[phys] (fun _ => M) := by
    filter_upwards [hWP] with x hx
    apply ENNReal.ofReal_le_ofReal
    exact (le_abs_self ((w x)^2)).trans (hB x (subset_closure hx))
  have hUpper : physShift ≤ M • phys := by
    rw [hEq]
    exact (withDensity_mono hBound).trans (withDensity_const M).le
  exact ⟨hr.contDiffOn.mul hSquare, fun x hx => mul_pos (hrPos x) (pow_pos (hwPos x hx) _),
    hEq,hSP,hPS,hSP.trans hPF,hFP.trans hPS,hqM',M,ENNReal.ofReal_ne_top,hUpper⟩

run_cmd recordBoundary "SAME_SHIFTED_DENSITY_AND_NULL_CLASSES"

private theorem support_weight_subset (a : X4 → ℝ) (f : X4 → Ad) :
    Function.support (fun x => a x • f x) ⊆ Function.support f := by
  intro x hx hZero
  exact hx (smul_eq_zero_of_right _ hZero)

private theorem supported_smooth_weight {U : Set X4} (hU : IsOpen U) {a : X4 → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) {f : X4 → Ad} (hf : ContDiff ℝ ∞ f)
    (hSupp : tsupport f ⊆ U) : ContDiff ℝ ∞ fun x => a x • f x := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact ((ha.smul hf.contDiffOn) x hx).contDiffAt (hU.mem_nhds hx)
  · apply (contDiffAt_const (c := (0 : Ad))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds (fun hxF => hx (hSupp hxF))] with y hy
    exact smul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hy)

private abbrev localOperator (gram : X4 → Mat4) (lower : Fin 4 → X4 → EndAd)
    (zero : X4 → EndAd) (f : X4 → Ad) (x : X4) : Ad :=
  -(∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv Mat4 Matrix.inv (gram x)) i j) •
      fderiv ℝ (fun y => fderiv ℝ f y (axis j)) x (axis i)) +
    (∑ i : Fin 4, lower i x (fderiv ℝ f x (axis i))) + zero x (f x)

private theorem local_operator_germ (gram : X4 → Mat4) (lower : Fin 4 → X4 → EndAd)
    (zero : X4 → EndAd) {f g : X4 → Ad} {x : X4} (hfg : f =ᶠ[𝓝 x] g) :
    localOperator gram lower zero f x = localOperator gram lower zero g x := by
  have h₂ (j : Fin 4) : (fun y => fderiv ℝ f y (axis j)) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ g y (axis j)) := hfg.fderiv.fun_comp (fun L => L (axis j))
  have hPrincipal :
      (∑ i : Fin 4, ∑ j : Fin 4, (@Inv.inv Mat4 Matrix.inv (gram x) i j) •
        fderiv ℝ (fun y => fderiv ℝ f y (axis j)) x (axis i)) =
      (∑ i : Fin 4, ∑ j : Fin 4, (@Inv.inv Mat4 Matrix.inv (gram x) i j) •
        fderiv ℝ (fun y => fderiv ℝ g y (axis j)) x (axis i)) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun D : X4 →L[ℝ] Ad => (@Inv.inv Mat4 Matrix.inv (gram x) i j) • D (axis i))
      (h₂ j).fderiv_eq
  unfold localOperator
  rw [hPrincipal, hfg.fderiv_eq, hfg.eq_of_nhds]

private theorem weighted_pairing (μ : Measure X4) (a : X4 → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hm : AEMeasurable (fun x => ENNReal.ofReal (a x)) μ)
    (v g h : X4 → Ad) (hLocal : h =ᵐ[μ] fun x => a x • g x)
    (hInt : Integrable (fun x => inner ℝ (v x) (h x)) μ) :
    let m := μ.withDensity (fun x => ENNReal.ofReal (a x))
    Integrable (fun x => inner ℝ (v x) (g x)) m ∧
    (∫ x, inner ℝ (v x) (g x) ∂m) = ∫ x, inner ℝ (v x) (h x) ∂μ := by
  intro m
  have hfinite : ∀ᵐ x ∂μ, ENNReal.ofReal (a x) < ⊤ :=
    Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hPair : (fun x => (ENNReal.ofReal (a x)).toReal • inner ℝ (v x) (g x)) =ᵐ[μ]
      (fun x => inner ℝ (v x) (h x)) := by
    filter_upwards [hLocal] with x hx
    rw [hx, ENNReal.toReal_ofReal (ha x), real_inner_smul_right]
    rfl
  exact ⟨(integrable_withDensity_iff_integrable_smul₀' hm hfinite).2 (hInt.congr hPair.symm),
    (integral_withDensity_eq_integral_toReal_smul₀ hm hfinite _).trans (integral_congr_ae hPair)⟩

run_cmd recordBoundary "COMPACT_TEST_GERM_AND_EXACT_DENSITY_PAIRING"
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_same_actual_full_axis_pair_changes_to_the_weight_squared_density :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (s : Completion.Surface disk),
  0 < ν →
  let G := S.completion;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let C := S.atlas.charts s;
  let U := ASDGeometry.uniformizingSource G ν C.chart;
  let V := Model 4;
  let ad := ASDAdjoint.AdjointModel;
  let Mat := Matrix (Fin 4) (Fin 4) ℝ;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
  let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
  let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
  ∀ (W : Set V), IsOpen W → IsCompact (closure W) → closure W ⊆ U →
    ∀ (w : V → ℝ), ContDiffOn ℝ ∞ w U → (∀ x ∈ U, 0 < w x) →
      (∀ z : Off, w z.val = S.weight (pc z)) →
    ∀ (gram : V → Mat) (lower : Fin 4 → V → ad →L[ℝ] ad) (zero : V → ad →L[ℝ] ad),
      let P := fun (f : V → ad) (x : V) =>
        -(∑ i : Fin 4, ∑ j : Fin 4,
          ((@Inv.inv Mat Matrix.inv (gram x)) i j) •
            fderiv ℝ (fun y => fderiv ℝ f y (d j)) x (d i)) +
        (∑ i : Fin 4, lower i x (fderiv ℝ f x (d i))) + zero x (f x);
      let Qstar := fun (f : V → ad) (x : V) =>
        (w x)^2 • P (fun y => ((w y)⁻¹)^2 • f y) x;
      let Test := fun v : V → ad => ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ W;
      let flat := (volume : Measure V).restrict W;
      let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x));
      let τ := fun x => ρ x * (w x)^2;
      let physShift := flat.withDensity (fun x => ENNReal.ofReal (τ x));
      ContDiffOn ℝ ∞ τ U ∧ (∀ x ∈ U, 0 < τ x) ∧
      physShift = phys.withDensity (fun x => ENNReal.ofReal ((w x)^2)) ∧
      physShift ≪ phys ∧ phys ≪ physShift ∧ physShift ≪ flat ∧ flat ≪ physShift ∧
      ∃ D > (0 : ℝ),
        ∀ (u f : Lp ad 2 phys),
          (∀ v : V → ad, Test v →
            Integrable (fun x : V => inner ℝ (u x) (Qstar v x)) phys ∧
            Integrable (fun x : V => inner ℝ (f x) (v x)) phys ∧
            (∫ x : V, inner ℝ (u x) (Qstar v x) ∂phys) =
              ∫ x : V, inner ℝ (f x) (v x) ∂phys) →
          ∃ uShift fShift : Lp ad 2 physShift,
            (fun x : V => uShift x) =ᵐ[physShift] (fun x => u x) ∧
            (fun x : V => fShift x) =ᵐ[physShift] (fun x => f x) ∧
            (fun x : V => uShift x) =ᵐ[flat] (fun x => u x) ∧
            (fun x : V => fShift x) =ᵐ[flat] (fun x => f x) ∧
            ‖uShift‖ ≤ D * ‖u‖ ∧ ‖fShift‖ ≤ D * ‖f‖ ∧
            ∀ v : V → ad, Test v →
              Integrable (fun x : V => inner ℝ (uShift x) (P v x)) physShift ∧
              Integrable (fun x : V => inner ℝ (fShift x) (v x)) physShift ∧
              (∫ x : V, inner ℝ (uShift x) (P v x) ∂physShift) =
                ∫ x : V, inner ℝ (fShift x) (v x) ∂physShift
:= by
  classical
  intro K disk ν omega S s hν G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro C U V ad Mat d Off pc rho W hW hCompact hWU w hw hwPos _hwRead
    gram lower zero P Qstar Test flat phys τ physShift
  have hU : IsOpen U := C.uniformizing_open
  have hWsub : W ⊆ U := subset_closure.trans hWU
  obtain ⟨hr,hrPos,_,_⟩ :=
    OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
      ν hν (S.metricData.surfaceMetrics s)
  obtain ⟨hSmooth,hPos,hShift,hSP,hPS,hSF,hFS,hq,M,hM,hUpper⟩ :=
    shifted_measure U W hW hCompact hWU hr hrPos hw hwPos
  let changeDensity : Lp ad 2 phys →L[ℝ] Lp ad 2 physShift :=
    Lp.LpToLpOfMeasureLeSMul hM hUpper
  let D : ℝ := M.toReal ^ (1 / (2 : ENNReal)).toReal + 1
  have hD : 0 < D :=
    add_pos_of_nonneg_of_pos (Real.rpow_nonneg ENNReal.toReal_nonneg _) zero_lt_one
  have hOp : ‖changeDensity‖ ≤ M.toReal ^ (1 / (2 : ENNReal)).toReal :=
    Lp.norm_LpToLpOfMeasureLeSMul_le (E := ad) (p := 2) hM hUpper
  have hBound (a : Lp ad 2 phys) : ‖changeDensity a‖ ≤ D * ‖a‖ :=
    (changeDensity.le_opNorm a).trans
      (mul_le_mul_of_nonneg_right (hOp.trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg a))
  refine ⟨hSmooth,hPos,hShift,hSP,hPS,hSF,hFS,D,hD,?_⟩
  run_tac liftM (recordBoundary "EXACT_WEIGHT_SQUARED_DENSITY_AND_ONE_UNIFORM_L2_BOUND")
  intro u f hOld
  let uShift := changeDensity u
  let fShift := changeDensity f
  have huRead : (fun x : V => uShift x) =ᵐ[physShift] (fun x => u x) :=
    Lp.coeFn_LpToLpOfMeasureLeSMul hM hUpper u
  have hfRead : (fun x : V => fShift x) =ᵐ[physShift] (fun x => f x) :=
    Lp.coeFn_LpToLpOfMeasureLeSMul hM hUpper f
  refine ⟨uShift,fShift,huRead,hfRead,hFS.ae_eq huRead,hFS.ae_eq hfRead,hBound u,hBound f,?_⟩
  intro ξ hξ
  let ξw : V → ad := fun x => (w x)^2 • ξ x
  have hSupp : Function.support ξw ⊆ Function.support ξ := support_weight_subset _ _
  have hTSupp : tsupport ξw ⊆ tsupport ξ := closure_mono hSupp
  have hTest : Test ξw :=
    ⟨supported_smooth_weight hU (hw.pow 2) hξ.1 (hξ.2.2.trans hWsub),
      hξ.2.1.mono hSupp, hTSupp.trans hξ.2.2⟩
  obtain ⟨hIu,hIf,hEq⟩ := hOld ξw hTest
  have hWP : ∀ᵐ x ∂phys, x ∈ W :=
    (withDensity_absolutelyContinuous flat (fun x => ENNReal.ofReal (rho x))).ae_le
      (ae_restrict_mem hW.measurableSet)
  have hMove : Qstar ξw =ᵐ[phys] (fun x => (w x)^2 • P ξ x) := by
    filter_upwards [hWP] with x hx
    have hCancel : (fun y => ((w y)⁻¹)^2 • ξw y) =ᶠ[𝓝 x] ξ := by
      filter_upwards [hU.mem_nhds (hWsub hx)] with y hy
      change ((w y)⁻¹)^2 • ((w y)^2 • ξ y) = ξ y
      rw [smul_smul, ← mul_pow, inv_mul_cancel₀ (hwPos y hy).ne', one_pow, one_smul]
    exact congrArg (fun q : ad => (w x)^2 • q) (local_operator_germ gram lower zero hCancel)
  run_tac liftM (recordBoundary "EXACT_RECIPROCAL_CANCELLATION_OF_THE_SAME_COMPACT_TEST")
  obtain ⟨huInt,huI⟩ := weighted_pairing phys (fun x => (w x)^2) (fun x => sq_nonneg (w x))
    hq (fun x => u x) (P ξ) (Qstar ξw) hMove hIu
  obtain ⟨hfInt,hfI⟩ := weighted_pairing phys (fun x => (w x)^2) (fun x => sq_nonneg (w x))
    hq (fun x => f x) ξ ξw (EventuallyEq.rfl) hIf
  rw [← hShift] at huInt huI hfInt hfI
  have huPair : (fun x => inner ℝ (uShift x) (P ξ x)) =ᵐ[physShift]
      (fun x => inner ℝ (u x) (P ξ x)) :=
    huRead.mono fun x hx => congrArg (fun q : ad => inner ℝ q (P ξ x)) hx
  have hfPair : (fun x => inner ℝ (fShift x) (ξ x)) =ᵐ[physShift]
      (fun x => inner ℝ (f x) (ξ x)) :=
    hfRead.mono fun x hx => congrArg (fun q : ad => inner ℝ q (ξ x)) hx
  refine ⟨huInt.congr huPair.symm,hfInt.congr hfPair.symm,?_⟩
  exact (integral_congr_ae huPair).trans (huI.trans
    (hEq.trans (hfI.symm.trans (integral_congr_ae hfPair.symm))))

run_cmd recordBoundary "THE_SAME_FULL_AXIS_VALUES_SATISFY_THE_SHIFTED_PRIMAL_WEAK_EQUATION"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDExistingFullAxisPairHasItsSameShiftedPrimalEquation
