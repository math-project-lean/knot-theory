import KnotHolonomy.ProofExecution20261113.OriginalASDReciprocalIncomingCartanSlopeIsItsActualColorFlux
import KnotHolonomy.ProofExecution20261113.OriginalASDConstantRemovedFourierTailReadsItsPhysicalNativeTemporalL2
import KnotHolonomy.ProofExecution20261113.OriginalASDSameReferenceCokernelHasBothActualPhysicalFourierTails
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndDataSuppliesTheSameNormalizedCartanSliceInputs

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone Topology KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.ProofExecution20261021 KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDIncomingFluxZeroGivesActualCartanCorrectedTemporalDecay

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1388:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_64498abe416b_B1388_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.style.haveILetI false in
theorem the_same_incoming_zero_flux_kills_the_affine_mode_and_leaves_actual_cartan_corrected_temporal_decay :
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
  let Time := ↥I;
  let mtSub := dt.comap (Subtype.val : Time → ℝ);
  let color := FixedCone.referenceColor;
  ∀ (b : HilbertBasis ℕ ℂ V) (readScalar : V ≃ₗᵢ[ℝ] WithLp 2 (EndR × EndR)),
    (∀ x : V, let xy := WithLp.ofLp (readScalar x);
      readScalar ((Complex.I : ℂ) • x) = WithLp.toLp 2 (-xy.2,xy.1)) →
    ∀ (hc : MemLp (fun _ : B => color) 2 μ),
      let f := hc.toLp (fun _ : B => color);
      0 < ‖f‖⁻¹ →
      readScalar (b 0) = WithLp.toLp 2 (‖f‖⁻¹ • f, 0) →
    ∀ (κ : ℝ) (u : Lp V 2 mt) (a k : ℂ) (t₀ : ℝ) (tail dTail : ℝ → V),
      let phys := fun t : ℝ => (Real.exp (κ * t) : ℂ) • u t;
      (∀ᵐ t ∂mt, b.repr (phys t) 0 = a + k * ((t - 1 : ℝ) : ℂ)) →
      1 < t₀ → t₀ < 2 →
      (∀ᵐ t ∂(dt.restrict (Set.Ioi t₀)),
        phys t = (a + k * ((t - 1 : ℝ) : ℂ)) • b 0 + tail t) →
      (∀ t > t₀ + 1, HasDerivAt tail (dTail t) t) →
      MemLp tail 2 (dt.restrict (Set.Ioi (3 : ℝ))) →
      MemLp dTail 2 (dt.restrict (Set.Ioi (3 : ℝ))) →
    ∀ (F dF : B × ℝ → C),
      (∀ᵐ t : Time ∂mtSub, ∀ᵐ y : B ∂μ,
        let xy := WithLp.ofLp (readScalar (phys t.val));
        xy.1 y = F (y,t.val) ∧ xy.2 y = 0) →
      StronglyMeasurable F → StronglyMeasurable dF →
      (∀ t ∈ I, AEStronglyMeasurable (fun y : B => F (y,t)) μ ∧
        AEStronglyMeasurable (fun y : B => dF (y,t)) μ) →
      (∀ t₀ ∈ I, ∃ lo hi : ℝ, 1 ≤ lo ∧ lo < t₀ ∧ t₀ < hi ∧
        ∃ M : B → ℝ, MemLp M 2 μ ∧
          ∀ᵐ y ∂μ, ∀ t ∈ Set.Ioo lo hi,
            HasDerivAt (fun s : ℝ => F (y,s)) (dF (y,t)) t ∧
            ‖F (y,t)‖ ≤ M y ∧ ‖dF (y,t)‖ ≤ M y) →
      let ρ := fun (n : ℕ) (t : ℝ) =>
        2 * (1 - Real.smoothTransition (t - (3 + (n : ℝ)))) *
          deriv Real.smoothTransition (t - (3 + (n : ℝ)));
      ∀ slope : ℝ → ℝ,
      (∀ t ∈ I, slope t = ∫ y : B, inner ℝ (dF (y,t)) color ∂μ) →
      (∃ n : ℕ, (∫ t : ℝ, ρ n t * slope t ∂dt) = 0) →
      let c := a.re / ‖f‖;
      let m3 := μ.prod (dt.restrict (Set.Ioi (3 : ℝ)));
      a.im = 0 ∧ k = 0 ∧
      readScalar (a • b 0) = WithLp.toLp 2 (c • f,0) ∧
      (∀ t > (3 : ℝ),
        let xy := WithLp.ofLp (readScalar (tail t));
        let dx := WithLp.ofLp (readScalar (dTail t));
        ((fun y : B => xy.1 y) =ᵐ[μ] (fun y => F (y,t) - c • color)) ∧
        ((fun y : B => dx.1 y) =ᵐ[μ] (fun y => dF (y,t))) ∧ dx.2 = 0) ∧
      MemLp (fun z : B × ℝ => F z - c • color) 2 m3 ∧ MemLp dF 2 m3 := by
  classical
  intro K ν hν B μ C EndR V
  letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
  intro I dt mt Time mtSub color b readScalar hRotate hc f hfInv hb κ u a k t₀ tail dTail phys
    hAff ht₀ hSmall hTailIdentity hTailDeriv hTail hDTail F dF hSubRead hF hDF hMeas hLocal
    ρ slope hSlope hFluxZero c m3
  let sub : Time → ℝ := Subtype.val
  have he : MeasurableEmbedding sub := MeasurableEmbedding.subtype_coe measurableSet_Ioi
  have hMap : Measure.map sub mtSub = mt := map_comap_subtype_coe measurableSet_Ioi dt
  have hRead : ∀ᵐ t ∂mt,
      let xy := WithLp.ofLp (readScalar (phys t));
      ((fun y : B => xy.1 y) =ᵐ[μ] fun y => F (y,t)) ∧ xy.2 = 0 := by
    rw [← hMap,he.ae_map_iff]
    filter_upwards [hSubRead] with t ht
    let xy := WithLp.ofLp (readScalar (phys t.val))
    have hFirst : (fun y : B => xy.1 y) =ᵐ[μ] fun y => F (y,t.val) := ht.mono fun _ hy => hy.1
    have hSecond : xy.2 = (0 : EndR) := by
      apply Lp.ext
      filter_upwards [ht,Lp.coeFn_zero (E := C) (p := 2) (μ := μ)] with y hy h0
      change xy.2 y = (0 : EndR) y
      exact hy.2.trans h0.symm
    exact ⟨hFirst,hSecond⟩
  run_tac liftM (recordBoundary "ACTUAL_SUBTYPE_TIME_COLOR_PAIR_READ_IN_RESTRICTED_VOLUME")
  obtain ⟨_hMoments,haIm,_hkIm,_hFlux,hKill⟩ :=
    OriginalASDReciprocalIncomingCartanSlopeIsItsActualColorFlux.the_same_affine_incoming_cartan_slope_is_the_exact_physical_color_flux
      K ν hν b readScalar hRotate hc hfInv hb κ u a k hAff F dF hRead hMeas hLocal
  obtain ⟨_hρDeriv,hρFacts,_hρLimit⟩ :=
    OriginalASDMovingCutoffHasItsExactIncomingCartanSlope.the_original_moving_cutoff_flux_has_total_mass_one_and_recovers_the_cartan_slope
  let dm (t : ℝ) := ∫ y : B, inner ℝ (dF (y,t)) color ∂μ
  have hWeighted (n : ℕ) (t : ℝ) : ρ n t * dm t = ρ n t * slope t := by
    by_cases ht : t ∈ I
    · rw [hSlope t ht]
    · have hρ : ρ n t = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro h
        have hSupp : tsupport (ρ n) ⊆ Icc (3 + (n : ℝ)) (3 + (n : ℝ) + 1) :=
          (hρFacts (3 + (n : ℝ))).2.2.1
        have hLow := (hSupp h).1
        apply ht
        change 1 < t
        linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [hρ,zero_mul,zero_mul]
  have hk : k = 0 := by
    obtain ⟨n,hn⟩ := hFluxZero
    refine hKill ⟨n,?_⟩
    calc
      _ = ∫ t : ℝ, ρ n t * slope t ∂dt := integral_congr_ae (ae_of_all _ (hWeighted n))
      _ = 0 := hn
  have haReal : a = (a.re : ℂ) := Complex.ext (Complex.ofReal_re _).symm
    (haIm.trans (Complex.ofReal_im _).symm)
  have hCartan : readScalar (a • b 0) = WithLp.toLp 2 (c • f,0) := by
    rw [haReal]
    change readScalar (a.re • b 0) = _
    rw [map_smul,hb]
    change WithLp.toLp 2 (a.re • (‖f‖⁻¹ • f),a.re • (0 : EndR)) = _
    rw [smul_smul,smul_zero,show c = a.re * ‖f‖⁻¹ from div_eq_mul_inv _ _]
  run_tac liftM (recordBoundary "SAME_SIGNED_ZERO_FLUX_KILLS_AFFINE_MODE_AND_READS_REAL_CARTAN_VALUE")
  let I₃ := Ioi (3 : ℝ)
  let mt₃ := dt.restrict I₃
  have hIncl : I₃ ⊆ I := fun t ht => (by norm_num : (1 : ℝ) < 3).trans ht
  have hIncl₀ : I₃ ⊆ Ioi t₀ := fun t ht => hSmall.trans ((by norm_num : (2 : ℝ) < 3).trans ht)
  have hRead₃ : ∀ᵐ t ∂mt₃,
      let xy := WithLp.ofLp (readScalar (a • b 0 + tail t));
      ((fun y : B => xy.1 y) =ᵐ[μ] fun y => F (y,t)) ∧ xy.2 = 0 := by
    have hRa := ae_restrict_of_ae_restrict_of_subset hIncl hRead
    have hRt := ae_restrict_of_ae_restrict_of_subset hIncl₀ hTailIdentity
    filter_upwards [hRa,hRt] with t ha ht
    have hV : phys t = a • b 0 + tail t := by
      simpa only [hk,zero_mul,add_zero] using ht
    rw [← hV]
    exact ha
  have hDeriv₃ (t : ℝ) (ht : t ∈ I₃) : HasDerivAt tail (dTail t) t := by
    change 3 < t at ht
    exact hTailDeriv t (by linarith)
  have hLocal₃ (t : ℝ) (ht : t ∈ I₃) :
      ∃ lo hi : ℝ, 3 ≤ lo ∧ lo < t ∧ t < hi ∧
        ∃ M : B → ℝ, MemLp M 2 μ ∧
          ∀ᵐ y ∂μ, ∀ s ∈ Ioo lo hi,
            HasDerivAt (fun z : ℝ => F (y,z)) (dF (y,s)) s ∧
            ‖F (y,s)‖ ≤ M y ∧ ‖dF (y,s)‖ ≤ M y := by
    obtain ⟨lo,hi,_hlo,hlt,hth,M,hM,hW⟩ := hLocal t (hIncl ht)
    refine ⟨max lo 3,hi,le_max_right _ _,max_lt_iff.mpr ⟨hlt,ht⟩,hth,M,hM,?_⟩
    exact hW.mono fun y hy s hs => hy s ⟨(le_max_left _ _).trans_lt hs.1,hs.2⟩
  obtain ⟨hTailPhysical,hMemPhysical,hMemDt⟩ :=
    OriginalASDConstantRemovedFourierTailReadsItsPhysicalNativeTemporalL2.the_same_constant_removed_tail_gives_its_actual_first_color_and_native_time_l2
      K ν hν readScalar (a • b 0) tail dTail hDeriv₃ hTail hDTail F dF hRead₃
      hF.aestronglyMeasurable hDF.aestronglyMeasurable (fun t ht => hMeas t (hIncl ht)) hLocal₃
  let aCartan := (WithLp.ofLp (readScalar (a • b 0))).1
  have haCartan : aCartan = c • f := by
    change (WithLp.ofLp (readScalar (a • b 0))).1 = _
    rw [hCartan] <;> rfl
  have haAE : (fun y : B => aCartan y) =ᵐ[μ] fun y => c • color := by
    rw [haCartan]
    filter_upwards [Lp.coeFn_smul c f,hc.coeFn_toLp] with y hy hcY
    change (c • f) y = c • f y at hy
    change f y = color at hcY
    change (c • f) y = c • color
    rw [hy,hcY]
  have hProd : (fun z : B × ℝ => aCartan z.1) =ᵐ[m3] fun z => c • color :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := mt₃)).ae_eq_comp haAE
  have hMem : MemLp (fun z : B × ℝ => F z - c • color) 2 m3 :=
    hMemPhysical.ae_eq (hProd.mono fun z hz => congrArg (fun value : C => F z - value) hz)
  refine ⟨haIm,hk,hCartan,?_,hMem,hMemDt⟩
  intro t ht
  obtain ⟨hV,hD,hZero⟩ := hTailPhysical t ht
  refine ⟨hV.trans ?_,hD,hZero⟩
  exact haAE.mono fun y hy => congrArg (fun value : C => F (y,t) - value) hy

run_cmd recordBoundary "ACTUAL_CARTAN_CORRECTION_RECOVERS_SAME_NATIVE_TEMPORAL_PRODUCT_L2"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDIncomingFluxZeroGivesActualCartanCorrectedTemporalDecay
