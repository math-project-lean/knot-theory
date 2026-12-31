import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedIncomingCartanUsesEverySamePhysicalNormalJet
import KnotHolonomy.ProofExecution20261113.OriginalASDReciprocalEndModesReconstructTheirPhysicalDecayingTail
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceGreenFluxIsItsPhysicalIncomingCartanTimeAverage
import KnotHolonomy.ProofExecution20261113.OriginalASDMovingCutoffHasItsExactIncomingCartanSlope
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarColorTimeDerivativesAreStrongInActualBoundaryL2

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone Topology KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.ProofExecution20261021 KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDReciprocalIncomingCartanSlopeIsItsActualColorFlux

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1375:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_57e4f219d802_B1375_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private theorem physical_cartan_mode_in_the_real_color
    {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal;
    ∀ (b : HilbertBasis ℕ ℂ V) (R : V ≃ₗᵢ[ℝ] WithLp 2 (E × E))
      (hRotate : ∀ x : V, let xy := WithLp.ofLp (R x);
        R ((Complex.I : ℂ) • x) = WithLp.toLp 2 (-xy.2,xy.1))
      (f : E) (hf : ‖f‖ ≠ 0)
      (hb : R (b 0) = WithLp.toLp 2 (‖f‖⁻¹ • f,0)) (x : V)
      (hx : (WithLp.ofLp (R x)).2 = 0),
      inner ℝ (WithLp.ofLp (R x)).1 f = ‖f‖ * (b.repr x 0).re ∧ (b.repr x 0).im = 0 := by
  let : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
  intro b R hRotate f hf hb x hx
  let xy := WithLp.ofLp (R x)
  have hRe : (b.repr x 0).re = ‖f‖⁻¹ * inner ℝ xy.1 f := by
    rw [b.repr_apply_apply]
    change inner ℝ (b 0) x = _
    rw [← R.inner_map_map,hb,WithLp.prod_inner_apply]
    change inner ℝ (‖f‖⁻¹ • f) xy.1 + inner ℝ 0 xy.2 = _
    rw [inner_zero_left,add_zero,real_inner_smul_left,real_inner_comm xy.1 f]
  refine ⟨?_,?_⟩
  · change inner ℝ xy.1 f = _
    rw [hRe,← mul_assoc,mul_inv_cancel₀ hf,one_mul]
  · have hRotated : R ((Complex.I : ℂ) • b 0) = WithLp.toLp 2 (0,‖f‖⁻¹ • f) := by
      rw [hRotate,hb]
      simp only [neg_zero]
    calc
      (b.repr x 0).im = (inner ℂ ((Complex.I : ℂ) • b 0) x).re := by
        rw [b.repr_apply_apply,inner_smul_left]
        simp [Complex.mul_re]
      _ = inner ℝ ((Complex.I : ℂ) • b 0) x := rfl
      _ = 0 := by
        rw [← R.inner_map_map,hRotated,WithLp.prod_inner_apply]
        change inner ℝ 0 xy.1 + inner ℝ (‖f‖⁻¹ • f) xy.2 = 0
        change xy.2 = 0 at hx
        rw [hx,inner_zero_left,inner_zero_right,zero_add]

private theorem actual_color_moment_has_time_derivative
    {B C : Type*} [MeasurableSpace B] [NormedAddCommGroup C] [InnerProductSpace ℝ C]
    (μ : Measure B) [IsFiniteMeasure μ] (color : C) (F dF : B × ℝ → C)
    {lo hi t : ℝ} (ht : t ∈ Ioo lo hi) (M : B → ℝ) (hM : MemLp M 2 μ)
    (hMeas : ∀ s ∈ Ioo lo hi, AEStronglyMeasurable (fun y : B => F (y,s)) μ ∧
      AEStronglyMeasurable (fun y : B => dF (y,s)) μ)
    (hLocal : ∀ᵐ y ∂μ, ∀ s ∈ Ioo lo hi,
      HasDerivAt (fun z : ℝ => F (y,z)) (dF (y,s)) s ∧ ‖F (y,s)‖ ≤ M y ∧ ‖dF (y,s)‖ ≤ M y) :
    Integrable (fun y => inner ℝ (F (y,t)) color) μ ∧
    Integrable (fun y => inner ℝ (dF (y,t)) color) μ ∧
    HasDerivAt (fun s : ℝ => ∫ y : B, inner ℝ (F (y,s)) color ∂μ)
      (∫ y : B, inner ℝ (dF (y,t)) color ∂μ) t := by
  let g (s : ℝ) (y : B) := inner ℝ (F (y,s)) color
  let dg (s : ℝ) (y : B) := inner ℝ (dF (y,s)) color
  let Mcolor (y : B) := M y * ‖color‖
  have hMcolor : Integrable Mcolor μ := (hM.integrable (by norm_num)).mul_const _
  have hColor : Continuous (fun x : C => inner ℝ x color) := continuous_id.inner continuous_const
  have hg (s : ℝ) (hs : s ∈ Ioo lo hi) : AEStronglyMeasurable (g s) μ :=
    hColor.comp_aestronglyMeasurable (hMeas s hs).1
  have hdg (s : ℝ) (hs : s ∈ Ioo lo hi) : AEStronglyMeasurable (dg s) μ :=
    hColor.comp_aestronglyMeasurable (hMeas s hs).2
  have hBounds : ∀ᵐ y ∂μ, ∀ s ∈ Ioo lo hi, ‖g s y‖ ≤ Mcolor y ∧ ‖dg s y‖ ≤ Mcolor y := by
    filter_upwards [hLocal] with y hy
    intro s hs
    exact ⟨(norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hy s hs).2.1 (norm_nonneg _)),
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hy s hs).2.2 (norm_nonneg _))⟩
  have hDerivs : ∀ᵐ y ∂μ, ∀ s ∈ Ioo lo hi, HasDerivAt (fun z => g z y) (dg s y) s := by
    filter_upwards [hLocal] with y hy
    intro s hs
    have h := (hy s hs).1.inner ℝ (hasDerivAt_const s color)
    simpa only [g,dg,inner_zero_right,zero_add] using h
  have hInt (s : ℝ) (hs : s ∈ Ioo lo hi) : Integrable (g s) μ :=
    hMcolor.mono' (hg s hs) (hBounds.mono fun y hy => (hy s hs).1)
  have hIntD : Integrable (dg t) μ :=
    hMcolor.mono' (hdg t ht) (hBounds.mono fun y hy => (hy t ht).2)
  refine ⟨hInt t ht,hIntD,hasDerivAt_iff_tendsto_slope.mpr ?_⟩
  let l := 𝓝[≠] t
  have hMem : ∀ᶠ s in l, s ∈ Ioo lo hi := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht)
  have hNe : ∀ᶠ s in l, s ≠ t := self_mem_nhdsWithin
  have hNear : ∀ᶠ s in l, s ∈ Ioo lo hi ∧ s ≠ t := hMem.and hNe
  let G (s : ℝ) (y : B) := slope (fun r => g r y) t s
  have hGMeas : ∀ᶠ s in l, AEStronglyMeasurable (G s) μ := by
    filter_upwards [hNear] with s hs
    have hG : G s = (s-t)⁻¹ • (g s - g t) := by
      funext y
      change slope (fun r => g r y) t s = _
      rw [slope_def_module,Pi.smul_apply,Pi.sub_apply]
    rw [hG]
    exact ((hg s hs.1).sub (hg t ht)).const_smul (s-t)⁻¹
  have hGDominates : ∀ᶠ s in l, ∀ᵐ y ∂μ, ‖G s y‖ ≤ Mcolor y := by
    filter_upwards [hNear] with s hs
    filter_upwards [hBounds,hDerivs] with y hb hd
    have hDist : ‖g s y - g t y‖ ≤ Mcolor y * ‖s-t‖ :=
      (convex_Ioo lo hi).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => (hd z hz).differentiableAt)
        (fun z hz => ((hd z hz).deriv.symm ▸ (hb z hz).2)) ht hs.1
    change ‖slope (fun r => g r y) t s‖ ≤ Mcolor y
    rw [slope_def_module,norm_smul,norm_inv,← div_eq_inv_mul]
    exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs.2))).mpr hDist
  have hGConverges : ∀ᵐ y ∂μ, Tendsto (fun s => G s y) l (𝓝 (dg t y)) :=
    hDerivs.mono fun y hy => (hy t ht).tendsto_slope
  have hL := tendsto_integral_filter_of_dominated_convergence Mcolor hGMeas hGDominates hMcolor hGConverges
  refine hL.congr' ?_
  filter_upwards [hNear] with s hs
  simp only [G,slope_def_module]
  rw [integral_smul,integral_sub (hInt s hs.1) (hInt t ht)]

run_cmd recordBoundary "BOTH_PHYSICAL_COLOR_COMPONENTS_AND_DOMINATED_MOMENT_DERIVATIVE"

set_option linter.style.haveILetI false in
theorem the_same_affine_incoming_cartan_slope_is_the_exact_physical_color_flux :
∀ (K : Representative) (ν : ℝ), 0 < ν →
  let B := KnotHolonomy.Family.KnotComplement.Complement K;
  let μ := KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure K ν;
  let C := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2;
  let EndR := Lp C 2 μ;
  let V := lp (fun _ : ℕ => ℂ) 2;
  letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal;
  let I := Set.Ioi (1 : ℝ);
  let dt := (volume : Measure ℝ);
  let mt := dt.restrict I;
  let color := FixedCone.referenceColor;
  ∀ (b : HilbertBasis ℕ ℂ V) (readScalar : V ≃ₗᵢ[ℝ] WithLp 2 (EndR × EndR)),
    (∀ x : V, let xy := WithLp.ofLp (readScalar x);
      readScalar ((Complex.I : ℂ) • x) = WithLp.toLp 2 (-xy.2,xy.1)) →
    ∀ (hc : MemLp (fun _ : B => color) 2 μ),
      let f := hc.toLp (fun _ : B => color);
      0 < ‖f‖⁻¹ →
      readScalar (b 0) = WithLp.toLp 2 (‖f‖⁻¹ • f, 0) →
    ∀ (κ : ℝ) (u : Lp V 2 mt) (a k : ℂ),
      let phys := fun t : ℝ => (Real.exp (κ * t) : ℂ) • u t;
      (∀ᵐ t ∂mt, b.repr (phys t) 0 = a + k * ((t - 1 : ℝ) : ℂ)) →
    ∀ (F dF : B × ℝ → C),
      (∀ᵐ t ∂mt, let xy := WithLp.ofLp (readScalar (phys t));
        ((fun y : B => xy.1 y) =ᵐ[μ] fun y => F (y,t)) ∧ xy.2 = 0) →
      (∀ t ∈ I, AEStronglyMeasurable (fun y : B => F (y,t)) μ ∧
        AEStronglyMeasurable (fun y : B => dF (y,t)) μ) →
      (∀ t₀ ∈ I, ∃ lo hi : ℝ, 1 ≤ lo ∧ lo < t₀ ∧ t₀ < hi ∧
        ∃ M : B → ℝ, MemLp M 2 μ ∧
          ∀ᵐ y ∂μ, ∀ t ∈ Set.Ioo lo hi,
            HasDerivAt (fun s : ℝ => F (y,s)) (dF (y,t)) t ∧
            ‖F (y,t)‖ ≤ M y ∧ ‖dF (y,t)‖ ≤ M y) →
      let m := fun t : ℝ => ∫ y : B, inner ℝ (F (y,t)) color ∂μ;
      let dm := fun t : ℝ => ∫ y : B, inner ℝ (dF (y,t)) color ∂μ;
      let ρ := fun (n : ℕ) (t : ℝ) =>
        2 * (1 - Real.smoothTransition (t - (3 + (n : ℝ)))) *
          deriv Real.smoothTransition (t - (3 + (n : ℝ)));
      (∀ t ∈ I,
        Integrable (fun y : B => inner ℝ (F (y,t)) color) μ ∧
        Integrable (fun y : B => inner ℝ (dF (y,t)) color) μ ∧
        HasDerivAt m (dm t) t ∧ m t = ‖f‖ * (a.re + k.re * (t - 1)) ∧
        dm t = ‖f‖ * k.re) ∧
      a.im = 0 ∧ k.im = 0 ∧
      (∀ n, Integrable (fun t : ℝ => ρ n t * dm t) dt ∧
        (∫ t : ℝ, ρ n t * dm t ∂dt) = ‖f‖ * k.re) ∧
      ((∃ n, (∫ t : ℝ, ρ n t * dm t ∂dt) = 0) → k = 0) := by
  classical
  intro K ν hν B μ C EndR V
  letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
  intro I dt mt color b readScalar hRotate hc f hfInv hb κ u a k phys hAff F dF hRead hMeas hLocal m dm ρ
  letI : IsFiniteMeasure μ := patchedConeMeasure_isFinite K hν
  have hf : ‖f‖ ≠ 0 := (inv_pos.mp hfInv).ne'
  have hD (t : ℝ) (ht : t ∈ I) :
      Integrable (fun y : B => inner ℝ (F (y,t)) color) μ ∧
      Integrable (fun y : B => inner ℝ (dF (y,t)) color) μ ∧ HasDerivAt m (dm t) t := by
    obtain ⟨lo,hi,hlo,hlt,hth,M,hM,hTest⟩ := hLocal t ht
    apply actual_color_moment_has_time_derivative μ color F dF ⟨hlt,hth⟩ M hM
    · intro s hs
      exact hMeas s (hlo.trans_lt hs.1)
    · exact hTest
  have hReadAffine : ∀ᵐ t ∂mt, m t = ‖f‖ * (a.re + k.re * (t - 1)) ∧
      a.im + k.im * (t - 1) = 0 := by
    filter_upwards [hAff,hRead] with t hAt hRt
    let xy := WithLp.ofLp (readScalar (phys t))
    obtain ⟨hReal,hImag⟩ := physical_cartan_mode_in_the_real_color b readScalar hRotate f hf hb
      (phys t) hRt.2
    have hL2 : m t = inner ℝ xy.1 f := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hRt.1,hc.coeFn_toLp] with y hy hfy
      change xy.1 y = F (y,t) at hy
      change f y = color at hfy
      change inner ℝ (F (y,t)) color = inner ℝ (xy.1 y) (f y)
      rw [hy,hfy]
    change inner ℝ xy.1 f = _ at hReal
    have hA : b.repr (phys t) 0 = a + k * ((t - 1 : ℝ) : ℂ) := hAt
    rw [hA] at hReal hImag
    refine ⟨hL2.trans ?_,?_⟩
    · simpa [Complex.mul_re] using hReal
    · simpa [Complex.mul_im] using hImag
  have hmCont : ContinuousOn m I := fun t ht => (hD t ht).2.2.continuousAt.continuousWithinAt
  have hRealCont : Continuous (fun t : ℝ => ‖f‖ * (a.re + k.re * (t-1))) := by fun_prop
  have hImagCont : Continuous (fun t : ℝ => a.im + k.im * (t-1)) := by fun_prop
  have hRealAE : m =ᵐ[dt.restrict I] fun t => ‖f‖ * (a.re + k.re * (t - 1)) :=
    hReadAffine.mono fun t ht => ht.1
  have hImagAE : (fun t : ℝ => a.im + k.im * (t - 1)) =ᵐ[dt.restrict I] (0 : ℝ → ℝ) :=
    hReadAffine.mono fun t ht => ht.2
  have hmEq : EqOn m (fun t : ℝ => ‖f‖ * (a.re + k.re * (t-1))) I :=
    Measure.eqOn_open_of_ae_eq hRealAE isOpen_Ioi hmCont hRealCont.continuousOn
  have hiEq : EqOn (fun t : ℝ => a.im + k.im * (t-1)) (0 : ℝ → ℝ) I :=
    Measure.eqOn_open_of_ae_eq hImagAE isOpen_Ioi hImagCont.continuousOn continuousOn_const
  have hLower : a.im + k.im * ((2 : ℝ)-1) = 0 := hiEq (x := 2) (by norm_num : (1 : ℝ) < 2)
  have hUpper : a.im + k.im * ((3 : ℝ)-1) = 0 := hiEq (x := 3) (by norm_num : (1 : ℝ) < 3)
  have haImag : a.im = 0 := by linarith
  have hkImag : k.im = 0 := by linarith
  have hdmEq (t : ℝ) (ht : t ∈ I) : dm t = ‖f‖ * k.re := by
    have hMem : ∀ᶠ s in 𝓝 t, s ∈ I := isOpen_Ioi.mem_nhds ht
    have hGerm : m =ᶠ[𝓝 t] (fun s : ℝ => ‖f‖ * (a.re + k.re*(s-1))) :=
      hMem.mono fun s hs => hmEq hs
    have hDeriv : HasDerivAt (fun s : ℝ => ‖f‖ * (a.re + k.re*(s-1))) (‖f‖ * k.re) t := by
      simpa only [Pi.add_apply,id_eq,mul_one,zero_add] using HasDerivAt.const_mul (‖f‖)
        ((hasDerivAt_const t a.re).add (HasDerivAt.const_mul k.re ((hasDerivAt_id t).sub_const 1)))
    exact ((hD t ht).2.2.congr_of_eventuallyEq hGerm.symm).unique hDeriv
  refine ⟨?_,haImag,hkImag,?_⟩
  · intro t ht
    exact ⟨(hD t ht).1,(hD t ht).2.1,(hD t ht).2.2,hmEq ht,hdmEq t ht⟩
  run_tac liftM (recordBoundary "ACTUAL_AFFINE_VALUE_AND_SAME_IMAGINARY_PART_ZERO")
  obtain ⟨_hρDerivative,hρFacts,_hTheorem⟩ :=
    OriginalASDMovingCutoffHasItsExactIncomingCartanSlope.the_original_moving_cutoff_flux_has_total_mass_one_and_recovers_the_cartan_slope
  have hFlux (n : ℕ) : Integrable (fun t : ℝ => ρ n t * dm t) dt ∧
      (∫ t : ℝ, ρ n t * dm t ∂dt) = ‖f‖ * k.re := by
    let s : ℝ := 3 + (n : ℝ)
    obtain ⟨_hc,_hn,hSupp,hInt,hMass,_hShellMass⟩ := hρFacts s
    have hFun : (fun t => ρ n t * dm t) = (fun t => ρ n t * (‖f‖ * k.re)) := by
      funext t
      by_cases ht : t ∈ I
      · rw [hdmEq t ht]
      · have hρ0 : ρ n t = 0 := image_eq_zero_of_notMem_tsupport (fun h => ht (by
          have hLo : s ≤ t := (hSupp h).1
          change 1 < t
          dsimp [s] at hLo
          linarith [Nat.cast_nonneg (α := ℝ) n]))
        rw [hρ0,zero_mul,zero_mul]
    rw [hFun]
    refine ⟨hInt.mul_const _,?_⟩
    rw [integral_mul_const,show (∫ t : ℝ, ρ n t ∂dt) = 1 from hMass,one_mul]
  refine ⟨hFlux,?_⟩
  rintro ⟨n,hZero⟩
  have hkReal : k.re = 0 := (mul_eq_zero.mp ((hFlux n).2.symm.trans hZero)).resolve_left hf
  exact Complex.ext hkReal hkImag

run_cmd recordBoundary "SAME_UNIT_MASS_PHYSICAL_FLUX_KILLS_THE_COMPLEX_SLOPE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDReciprocalIncomingCartanSlopeIsItsActualColorFlux
