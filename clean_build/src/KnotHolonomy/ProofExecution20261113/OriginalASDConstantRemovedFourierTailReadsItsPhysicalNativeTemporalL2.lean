import KnotHolonomy.ProofExecution20261113.OriginalASDReciprocalIncomingCartanSlopeIsItsActualColorFlux
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarColorTimeDerivativesAreStrongInActualBoundaryL2
import KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryColorL2HasItsActualTimeSlices
import KnotHolonomy.ProofExecution20261113.OriginalASDReciprocalEndModesReconstructTheirPhysicalDecayingTail

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone Topology KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.ProofExecution20261021 KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDConstantRemovedFourierTailReadsItsPhysicalNativeTemporalL2

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1383:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_0f1c1fcc013c_B1383_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem dominated_strong_lp_derivative_ae
    {α C : Type*} [MeasurableSpace α] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {μ : Measure α} {I : Set ℝ} (hOpen : IsOpen I) (hConvex : Convex ℝ I)
    {m : α → ℝ} (hm : MemLp m 2 μ)
    (f g : ℝ → α → C) (X Y : ℝ → Lp C 2 μ)
    (hX : ∀ t ∈ I, (fun y => X t y) =ᵐ[μ] f t)
    (hY : ∀ t ∈ I, (fun y => Y t y) =ᵐ[μ] g t)
    (hDerivative : ∀ᵐ y ∂μ, ∀ t ∈ I, HasDerivAt (fun s => f s y) (g t y) t)
    (hBound : ∀ᵐ y ∂μ, ∀ t ∈ I, ‖g t y‖ ≤ m y)
    (t : ℝ) (ht : t ∈ I) :
    HasDerivAt X (Y t) t := by
  let l := 𝓝[≠] t
  let err := fun (s : ℝ) (y : α) => slope (fun r => f r y) t s - g t y
  let bound := fun y : α => ‖((2 : ℝ) • m) y‖ₑ ^ (2 : ℝ)
  have hNear : ∀ᶠ s in l, s ∈ I ∧ s ≠ t := by
    have hI : ∀ᶠ s in l, s ∈ I := nhdsWithin_le_nhds (hOpen.mem_nhds ht)
    have hNe : ∀ᶠ s in l, s ≠ t := by
      change {s : ℝ | s ≠ t} ∈ 𝓝[≠] t
      exact self_mem_nhdsWithin
    exact hI.and hNe
  have hErr (s : ℝ) (hs : s ∈ I) : (fun y => (slope X t s - Y t) y) =ᵐ[μ] err s := by
    rw [slope_def_module]
    let r : ℝ := (s - t)⁻¹
    filter_upwards [Lp.coeFn_sub (r • (X s - X t)) (Y t), Lp.coeFn_smul r (X s - X t),
        Lp.coeFn_sub (X s) (X t), hX s hs, hX t ht, hY t ht]
      with y hSub hSmul hDiff hXs hXt hYt
    simp only [Pi.sub_apply, Pi.smul_apply] at hSub hSmul hDiff
    change (r • (X s - X t) - Y t) y = r • (f s y - f t y) - g t y
    rw [hSub, hSmul, hDiff, hXs, hXt, hYt]
  have hMeas (s : ℝ) (hs : s ∈ I) : AEStronglyMeasurable (err s) μ :=
    (Lp.aestronglyMeasurable (slope X t s - Y t)).congr (hErr s hs)
  have hDom : ∀ᶠ s in l, ∀ᵐ y ∂μ, ‖err s y‖ₑ ^ (2 : ℝ) ≤ bound y := by
    filter_upwards [hNear] with s hs
    filter_upwards [hBound,hDerivative] with y hy hD
    have hDist : ‖f s y - f t y‖ ≤ m y * ‖s - t‖ :=
      hConvex.norm_image_sub_le_of_norm_deriv_le
        (fun r hr => (hD r hr).differentiableAt)
        (by
          intro r hr
          rw [(hD r hr).deriv]
          exact hy r hr)
        ht hs.1
    have hSlope : ‖slope (fun r => f r y) t s‖ ≤ m y := by
      rw [slope_def_module, norm_smul, norm_inv, ← div_eq_inv_mul]
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs.2))).mpr hDist
    refine ENNReal.rpow_le_rpow (enorm_le_iff_norm_le.mpr ?_) (by norm_num)
    change ‖slope (fun r => f r y) t s - g t y‖ ≤ ‖((2 : ℝ) • m) y‖
    calc
      _ ≤ ‖slope (fun r => f r y) t s‖ + ‖g t y‖ := norm_sub_le _ _
      _ ≤ m y + m y := add_le_add hSlope (hy t ht)
      _ ≤ _ := by
        rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          ← two_mul]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
  have hFin : (∫⁻ y, bound y ∂μ) ≠ (∞ : ℝ≥0∞) := by
    have hTwo : MemLp ((2 : ℝ) • m) 2 μ := hm.const_smul (2 : ℝ)
    simpa only [bound, ENNReal.toReal_ofNat] using (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hTwo.eLpNorm_lt_top).ne
  have hIntegrals : Tendsto (fun s => ∫⁻ y, ‖err s y‖ₑ ^ (2 : ℝ) ∂μ) l (𝓝 0) := by
    have hLimit : ∀ᵐ y ∂μ, Tendsto (fun s => ‖err s y‖ₑ ^ (2 : ℝ)) l (𝓝 (0 : ℝ≥0∞)) :=
      hDerivative.mono fun y hD => by
        have hδ : Tendsto (fun s => err s y) l (𝓝 (0 : C)) := by
          simpa only [err, sub_self] using (hD t ht).tendsto_slope.sub_const (g t y)
        simpa only [Function.comp_def, enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using
          ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto ‖(0 : C)‖ₑ).comp
            ((continuous_enorm.tendsto (0 : C)).comp hδ)
    have hM : ∀ᶠ s in l, AEMeasurable (fun y => ‖err s y‖ₑ ^ (2 : ℝ)) μ := by
      filter_upwards [hNear] with s hs
      let : MeasurableSpace C := borel C
      let : BorelSpace C := ⟨rfl⟩
      exact ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).measurable.comp
        continuous_enorm.measurable).comp_aemeasurable (hMeas s hs.1).aemeasurable
    simpa only [lintegral_zero] using
      tendsto_lintegral_filter_of_dominated_convergence' bound hM hDom hFin hLimit
  have hNorm : Tendsto (fun s => eLpNorm (err s) 2 μ) l (𝓝 0) := by
    have hRoot : Tendsto (fun s => (∫⁻ y, ‖err s y‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) l (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
        ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hIntegrals
    refine hRoot.congr' ?_
    filter_upwards [hNear] with s hs
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) (hMeas s hs.1), ENNReal.toReal_ofNat]
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (slope X t) (Y t)).mpr
  refine hNorm.congr' ?_
  filter_upwards [hNear] with s hs
  exact eLpNorm_congr_ae ((Lp.coeFn_sub (slope X t s) (Y t)).symm.trans (hErr s hs.1)).symm

private theorem product_memLp_of_actual_l2_sections
    {B C : Type*} [MeasurableSpace B] [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    (μ : Measure B) [SFinite μ] (τ : Measure ℝ) [SFinite τ]
    (f : B × ℝ → C) (X : ℝ → Lp C 2 μ) (hf : AEStronglyMeasurable f (μ.prod τ))
    (hX : MemLp X 2 τ) (hSection : ∀ᵐ t ∂τ, (fun y => X t y) =ᵐ[μ] fun y => f (y,t)) :
    MemLp f 2 (μ.prod τ) := by
  apply (memLp_two_iff_integrable_sq_norm hf).mpr
  apply (integrable_prod_iff' (hf.norm.pow 2)).mpr
  have hInner (v : Lp C 2 μ) : (∫ y, ‖v y‖ ^ 2 ∂μ) = ‖v‖ ^ 2 := by
    calc
      _ = ∫ y, inner ℝ (v y) (v y) ∂μ := by simp only [real_inner_self_eq_norm_sq]
      _ = inner ℝ v v := (L2.inner_def v v).symm
      _ = _ := real_inner_self_eq_norm_sq v
  refine ⟨?_,?_⟩
  · filter_upwards [hSection] with t ht
    have hSq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (X t))).mp (Lp.memLp (X t))
    exact hSq.congr (ht.mono fun y hy => by
      change X t y = f (y,t) at hy
      change ‖X t y‖ ^ 2 = ‖f (y,t)‖ ^ 2
      rw [hy])
  · have hNorm : (fun t : ℝ => ∫ y, ‖‖f (y,t)‖ ^ 2‖ ∂μ) =ᵐ[τ] fun t => ‖X t‖ ^ 2 := by
      filter_upwards [hSection] with t ht
      rw [← hInner]
      apply integral_congr_ae
      filter_upwards [ht] with y hy
      change ‖‖f (y,t)‖ ^ 2‖ = ‖X t y‖ ^ 2
      rw [Real.norm_of_nonneg (sq_nonneg _),hy]
    exact ((memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mp hX).congr hNorm.symm

run_cmd recordBoundary "COMMON_NULL_SET_STRONG_L2_DERIVATIVE_AND_PRODUCT_L2"

set_option linter.style.haveILetI false in
theorem the_same_constant_removed_tail_gives_its_actual_first_color_and_native_time_l2 :
∀ (K : Representative) (ν : ℝ), 0 < ν →
  let B := KnotHolonomy.Family.KnotComplement.Complement K;
  let μ := KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure K ν;
  let C := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2;
  let EndR := Lp C 2 μ;
  let V := lp (fun _ : ℕ => ℂ) 2;
  letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal;
  let I := Set.Ioi (3 : ℝ);
  let mt := (volume : Measure ℝ).restrict I;
  let mprod := μ.prod mt;
  ∀ (readScalar : V ≃ₗᵢ[ℝ] WithLp 2 (EndR × EndR))
    (a₀ : V) (tail dTail : ℝ → V),
    (∀ t ∈ I, HasDerivAt tail (dTail t) t) →
    MemLp tail 2 mt → MemLp dTail 2 mt →
  ∀ (F dF : B × ℝ → C),
    (∀ᵐ t ∂mt,
      let xy := WithLp.ofLp (readScalar (a₀ + tail t));
      ((fun y : B => xy.1 y) =ᵐ[μ] fun y => F (y,t)) ∧ xy.2 = 0) →
    AEStronglyMeasurable F mprod → AEStronglyMeasurable dF mprod →
    (∀ t ∈ I, AEStronglyMeasurable (fun y : B => F (y,t)) μ ∧
      AEStronglyMeasurable (fun y : B => dF (y,t)) μ) →
    (∀ t₀ ∈ I, ∃ lo hi : ℝ, 3 ≤ lo ∧ lo < t₀ ∧ t₀ < hi ∧
      ∃ M : B → ℝ, MemLp M 2 μ ∧
        ∀ᵐ y ∂μ, ∀ t ∈ Set.Ioo lo hi,
          HasDerivAt (fun s : ℝ => F (y,s)) (dF (y,t)) t ∧
          ‖F (y,t)‖ ≤ M y ∧ ‖dF (y,t)‖ ≤ M y) →
    let a := (WithLp.ofLp (readScalar a₀)).1;
    let f := fun z : B × ℝ => F z - a z.1;
    (∀ t ∈ I,
      let xy := WithLp.ofLp (readScalar (tail t));
      let dx := WithLp.ofLp (readScalar (dTail t));
      ((fun y : B => xy.1 y) =ᵐ[μ] fun y => f (y,t)) ∧
      ((fun y : B => dx.1 y) =ᵐ[μ] fun y => dF (y,t)) ∧ dx.2 = 0) ∧
    MemLp f 2 mprod ∧ MemLp dF 2 mprod := by
  classical
  intro K ν hν B μ C EndR V
  letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
  intro I mt mprod readScalar a₀ tail dTail hTailDeriv hTail hDTail F dF hRead hFprod hDFprod hMeas hLocal a f
  have hI : IsOpen I := isOpen_Ioi
  letI : IsFiniteMeasure μ := patchedConeMeasure_isFinite K hν
  have hTimeMem (t : ℝ) (ht : t ∈ I) : MemLp (fun y : B => F (y,t)) 2 μ ∧
      MemLp (fun y : B => dF (y,t)) 2 μ := by
    obtain ⟨lo,hi,hlo,hlt,hth,M,hM,hW⟩ := hLocal t ht
    exact ⟨hM.of_le (hMeas t ht).1 (hW.mono fun y hy =>
      (hy t ⟨hlt,hth⟩).2.1.trans (le_abs_self (M y))),
      hM.of_le (hMeas t ht).2 (hW.mono fun y hy =>
      (hy t ⟨hlt,hth⟩).2.2.trans (le_abs_self (M y)))⟩
  let X (t : ℝ) : EndR := if ht : t ∈ I then (hTimeMem t ht).1.toLp (fun y : B => F (y,t)) else 0
  let Y (t : ℝ) : EndR := if ht : t ∈ I then (hTimeMem t ht).2.toLp (fun y : B => dF (y,t)) else 0
  have hX (t : ℝ) (ht : t ∈ I) : (fun y : B => X t y) =ᵐ[μ] fun y => F (y,t) := by
    unfold X
    rw [dite_eq_left ht]
    exact (hTimeMem t ht).1.coeFn_toLp
  have hY (t : ℝ) (ht : t ∈ I) : (fun y : B => Y t y) =ᵐ[μ] fun y => dF (y,t) := by
    unfold Y
    rw [dite_eq_left ht]
    exact (hTimeMem t ht).2.coeFn_toLp
  have hStrong (t : ℝ) (ht : t ∈ I) : HasDerivAt X (Y t) t := by
    obtain ⟨lo,hi,hlo,hlt,hth,M,hM,hW⟩ := hLocal t ht
    have hSub : Ioo lo hi ⊆ I := fun s hs => hlo.trans_lt hs.1
    exact dominated_strong_lp_derivative_ae isOpen_Ioo (convex_Ioo lo hi) hM
      (fun s y => F (y,s)) (fun s y => dF (y,s)) X Y
      (fun s hs => hX s (hSub hs)) (fun s hs => hY s (hSub hs))
      (hW.mono fun y hy s hs => (hy s hs).1)
      (hW.mono fun y hy s hs => (hy s hs).2.2) t ⟨hlt,hth⟩
  run_tac liftM (recordBoundary "EXACT_PHYSICAL_FIRST_COLOR_HAS_ITS_NATIVE_TIME_DERIVATIVE")
  let L₁ : V →L[ℝ] EndR := (WithLp.fstL 2 ℝ EndR EndR).comp readScalar.toContinuousLinearEquiv.toContinuousLinearMap
  let L₂ : V →L[ℝ] EndR := (WithLp.sndL 2 ℝ EndR EndR).comp readScalar.toContinuousLinearEquiv.toContinuousLinearMap
  have hXcont : ContinuousOn X I := fun t ht => (hStrong t ht).continuousAt.continuousWithinAt
  have hTailCont : ContinuousOn (fun t => a₀ + tail t) I :=
    continuousOn_const.add (fun t ht => (hTailDeriv t ht).continuousAt.continuousWithinAt)
  have hPairAE : ∀ᵐ t ∂mt, X t = L₁ (a₀ + tail t) ∧ L₂ (a₀ + tail t) = 0 := by
    filter_upwards [hRead,ae_restrict_mem (μ := (volume : Measure ℝ)) (s := I) hI.measurableSet]
      with t hr ht
    exact ⟨Lp.ext ((hX t ht).trans hr.1.symm),hr.2⟩
  have hXeq : EqOn X (fun t => L₁ (a₀ + tail t)) I :=
    Measure.eqOn_open_of_ae_eq (hPairAE.mono fun _ ht => ht.1)
      hI hXcont (L₁.continuous.comp_continuousOn hTailCont)
  have h₂eq : EqOn (fun t => L₂ (a₀ + tail t)) (0 : ℝ → EndR) I :=
    Measure.eqOn_open_of_ae_eq (hPairAE.mono fun _ ht => ht.2)
      hI (L₂.continuous.comp_continuousOn hTailCont) continuousOn_const
  have hDerivs (t : ℝ) (ht : t ∈ I) : L₁ (dTail t) = Y t ∧ L₂ (dTail t) = 0 := by
    have hMem : ∀ᶠ s in 𝓝 t, s ∈ I := hI.mem_nhds ht
    have hAdd : HasDerivAt (fun s => a₀ + tail s) (dTail t) t := (hTailDeriv t ht).const_add a₀
    have hFirst := L₁.hasFDerivAt.comp_hasDerivAt t hAdd
    have hSecond := L₂.hasFDerivAt.comp_hasDerivAt t hAdd
    have hFirstGerm : X =ᶠ[𝓝 t] (L₁ ∘ (fun s => a₀ + tail s)) :=
      hMem.mono fun _ hs => hXeq hs
    have hSecondGerm : (0 : ℝ → EndR) =ᶠ[𝓝 t] (L₂ ∘ (fun s => a₀ + tail s)) :=
      hMem.mono fun _ hs => (h₂eq hs).symm
    exact ⟨(hFirst.congr_of_eventuallyEq hFirstGerm).unique (hStrong t ht),
      (hSecond.congr_of_eventuallyEq hSecondGerm).unique (hasDerivAt_const t 0)⟩
  have hTailFirst (t : ℝ) (ht : t ∈ I) : L₁ (tail t) = X t - a := by
    have hAdd := hXeq ht
    change X t = L₁ (a₀ + tail t) at hAdd
    rw [map_add] at hAdd
    rw [hAdd,show a = L₁ a₀ from rfl]
    abel
  have hTailRead (t : ℝ) (ht : t ∈ I) : (fun y : B => L₁ (tail t) y) =ᵐ[μ] fun y => f (y,t) := by
    rw [hTailFirst t ht]
    filter_upwards [Lp.coeFn_sub (X t) a,hX t ht] with y hSub hx
    change (X t - a) y = X t y - a y at hSub
    change (X t - a) y = F (y,t) - a y
    rw [hSub,hx]
  have hDTailRead (t : ℝ) (ht : t ∈ I) : (fun y : B => L₁ (dTail t) y) =ᵐ[μ] fun y => dF (y,t) :=
    (hDerivs t ht).1.symm ▸ hY t ht
  refine ⟨fun t ht => ⟨hTailRead t ht,hDTailRead t ht,(hDerivs t ht).2⟩,?_⟩
  run_tac liftM (recordBoundary "ACTUAL_AE_VALUE_UPGRADED_AND_BOTH_DERIVATIVE_COLORS_IDENTIFIED")
  have hAmeas : AEStronglyMeasurable (fun p : B × ℝ => a p.1) mprod :=
    (Lp.stronglyMeasurable a).comp_measurable measurable_fst |>.aestronglyMeasurable
  have hfprod : AEStronglyMeasurable f mprod := hFprod.sub hAmeas
  have hSupport : ∀ᵐ t ∂mt, t ∈ I := ae_restrict_mem hI.measurableSet
  exact ⟨product_memLp_of_actual_l2_sections μ mt f (fun t => L₁ (tail t)) hfprod
      (L₁.comp_memLp' hTail) (hSupport.mono hTailRead),
    product_memLp_of_actual_l2_sections μ mt dF (fun t => L₁ (dTail t)) hDFprod
      (L₁.comp_memLp' hDTail) (hSupport.mono hDTailRead)⟩

run_cmd recordBoundary "SAME_CONSTANT_REMOVED_VALUE_AND_TIME_DERIVATIVE_IN_PRODUCT_L2"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDConstantRemovedFourierTailReadsItsPhysicalNativeTemporalL2
