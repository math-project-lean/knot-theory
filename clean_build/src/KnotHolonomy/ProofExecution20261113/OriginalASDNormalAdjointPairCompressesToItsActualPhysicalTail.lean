import KnotHolonomy.ProofExecution20261113.OriginalASDNormalInversePlusAndMinusHaveTheirActualCutAdjointPair
import KnotHolonomy.ProofExecution20261113.OriginalASDChosenBoundaryCartanDataUsesTheSamePhysicalCutoffInverse
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquareWeightsHaveTheSameExactTimeProfiles

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff InnerProductSpace BigOperators ENNReal _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 23000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDNormalAdjointPairCompressesToItsActualPhysicalTail

universe u v

private abbrev TimeLp (V : Type u) [NormedAddCommGroup V] :=
  Lp (α := ℝ) V 2 (volume : Measure ℝ)

private abbrev TailLp (V : Type u) [NormedAddCommGroup V] :=
  Lp (α := ℝ) V 2 ((volume : Measure ℝ).restrict (Set.Ioi (1 : ℝ)))

private def farProfile (t : ℝ) : ℝ :=
  Real.sin ((Real.pi / 2) * Real.smoothTransition (t - 2))

private lemma farProfile_continuous : Continuous farProfile :=
  Real.continuous_sin.comp (continuous_const.mul
    ((show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).continuous.comp
      (continuous_id.sub continuous_const)))

private lemma farProfile_abs_le_one (t : ℝ) : |farProfile t| ≤ 1 :=
  Real.abs_sin_le_one _

private lemma farProfile_zero_of_not_mem_Ioi_one {t : ℝ} (ht : t ∉ Set.Ioi (1 : ℝ)) :
    farProfile t = 0 := by
  have hle : t ≤ 1 := not_lt.mp ht
  have hsub : t - 2 ≤ 0 := by linarith
  simp [farProfile, Real.smoothTransition.zero_of_nonpos hsub]

private lemma build_readTail {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    ∃ readTail : TimeLp V →L[ℂ] TailLp V,
      ‖readTail‖ ≤ 1 ∧
      ∀ f : TimeLp V, (fun t : ℝ => readTail f t) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioi 1)]
        fun t => f t := by
  let dt : Measure ℝ := volume
  let dtTail : Measure ℝ := dt.restrict (Set.Ioi 1)
  have hMem (f : TimeLp V) : MemLp f 2 dtTail := (Lp.memLp f).restrict (Set.Ioi 1)
  let readFun : TimeLp V → TailLp V := fun f => (hMem f).toLp f
  have hVal (f : TimeLp V) : (fun t : ℝ => readFun f t) =ᵐ[dtTail] fun t => f t :=
    (hMem f).coeFn_toLp
  let readLin : TimeLp V →ₗ[ℂ] TailLp V := {
    toFun := readFun
    map_add' := fun f g => by
      apply Lp.ext
      filter_upwards [hVal (f + g), hVal f, hVal g,
        ae_restrict_of_ae (Lp.coeFn_add f g), Lp.coeFn_add (readFun f) (readFun g)]
        with t hfg hf hg hadd1 hadd2
      simp only [Pi.add_apply] at hadd1 hadd2
      rw [hfg, hadd2, hadd1, hf, hg]
    map_smul' := fun c f => by
      apply Lp.ext
      filter_upwards [hVal (c • f), hVal f,
        ae_restrict_of_ae (Lp.coeFn_smul c f), Lp.coeFn_smul c (readFun f)]
        with t hcf hf hsm1 hsm2
      change readFun (c • f) t = (c • readFun f) t
      simp only [Pi.smul_apply] at hsm1 hsm2
      rw [hcf, hsm2, hsm1, hf]
  }
  have hBound (f : TimeLp V) : ‖readLin f‖ ≤ 1 * ‖f‖ := by
    rw [one_mul]
    change ‖(hMem f).toLp f‖ ≤ ‖f‖
    rw [Lp.norm_toLp f (hMem f), Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne
      (eLpNorm_mono_measure f Measure.restrict_le_self)
  exact ⟨readLin.mkContinuous 1 hBound, readLin.mkContinuous_norm_le zero_le_one hBound, hVal⟩

private lemma build_farMultiplier {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] :
    ∃ Fout : TimeLp V →L[ℂ] TimeLp V,
      Fout.adjoint = Fout ∧ ‖Fout‖ ≤ 1 ∧
      ∀ f : TimeLp V, (fun t : ℝ => Fout f t) =ᵐ[(volume : Measure ℝ)]
        fun t => (farProfile t : ℂ) • f t := by
  let dt : Measure ℝ := volume
  have hMem (f : TimeLp V) : MemLp (fun t : ℝ => (farProfile t : ℂ) • f t) 2 dt := by
    have hMeas : AEStronglyMeasurable (fun t : ℝ => (farProfile t : ℂ) • f t) dt :=
      (Complex.continuous_ofReal.comp farProfile_continuous).aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable f)
    refine (Lp.memLp f).norm.mono' hMeas (Eventually.of_forall fun t => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (farProfile_abs_le_one t) (norm_nonneg _)).trans_eq (one_mul _)
  let mulFun : TimeLp V → TimeLp V := fun f => (hMem f).toLp _
  have hVal (f : TimeLp V) :
      (fun t : ℝ => mulFun f t) =ᵐ[dt] fun t => (farProfile t : ℂ) • f t :=
    (hMem f).coeFn_toLp
  let mulLin : TimeLp V →ₗ[ℂ] TimeLp V := {
    toFun := mulFun
    map_add' := fun f g => by
      apply Lp.ext
      filter_upwards [hVal (f + g), hVal f, hVal g,
        Lp.coeFn_add f g, Lp.coeFn_add (mulFun f) (mulFun g)] with t hfg hf hg hadd1 hadd2
      simp only [Pi.add_apply] at hadd1 hadd2
      rw [hfg, hadd2, hadd1, smul_add, hf, hg]
    map_smul' := fun c f => by
      apply Lp.ext
      filter_upwards [hVal (c • f), hVal f,
        Lp.coeFn_smul c f, Lp.coeFn_smul c (mulFun f)] with t hcf hf hsm1 hsm2
      change mulFun (c • f) t = (c • mulFun f) t
      simp only [Pi.smul_apply] at hsm1 hsm2
      rw [hcf, hsm2, hsm1, hf, smul_comm]
  }
  have hBound (f : TimeLp V) : ‖mulLin f‖ ≤ 1 * ‖f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hVal f] with t ht
    rw [show mulLin f t = mulFun f t from rfl, ht, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (farProfile_abs_le_one t) (norm_nonneg _)
  let Fout : TimeLp V →L[ℂ] TimeLp V := mulLin.mkContinuous 1 hBound
  have hFout_val (f : TimeLp V) :
      (fun t : ℝ => Fout f t) =ᵐ[dt] fun t => (farProfile t : ℂ) • f t := hVal f
  have hAdj : Fout.adjoint = Fout := by
    apply Eq.symm
    apply (ContinuousLinearMap.eq_adjoint_iff Fout Fout).mpr
    intro x y
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hFout_val x, hFout_val y] with t hx hy
    rw [hx, hy, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  exact ⟨Fout, hAdj, mulLin.mkContinuous_norm_le zero_le_one hBound, hFout_val⟩

private lemma transfer_opNorm_le {E₁ E₂ : Type u}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (readTail : E₁ →L[ℂ] E₂) (Fout : E₁ →L[ℂ] E₁) (J : E₂ →L[ℂ] E₁) (R : E₁ →L[ℂ] E₁)
    (hRead : ‖readTail‖ ≤ 1) (hFout : ‖Fout‖ ≤ 1) (hJ : ‖J‖ ≤ 1) :
    ‖readTail.comp (Fout.comp (R.comp (Fout.comp J)))‖ ≤ ‖R‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg R) fun x => ?_
  calc
    ‖readTail (Fout (R (Fout (J x))))‖
        ≤ ‖readTail‖ * ‖Fout (R (Fout (J x)))‖ := ContinuousLinearMap.le_opNorm readTail _
    _ ≤ 1 * ‖Fout (R (Fout (J x)))‖ := mul_le_mul_of_nonneg_right hRead (norm_nonneg _)
    _ = ‖Fout (R (Fout (J x)))‖ := one_mul _
    _ ≤ ‖Fout‖ * ‖R (Fout (J x))‖ := ContinuousLinearMap.le_opNorm Fout _
    _ ≤ 1 * ‖R (Fout (J x))‖ := mul_le_mul_of_nonneg_right hFout (norm_nonneg _)
    _ = ‖R (Fout (J x))‖ := one_mul _
    _ ≤ ‖R‖ * ‖Fout (J x)‖ := ContinuousLinearMap.le_opNorm R _
    _ ≤ ‖R‖ * (‖Fout‖ * ‖J x‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm Fout _)
        (ContinuousLinearMap.opNorm_nonneg R)
    _ ≤ ‖R‖ * (1 * ‖J x‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFout (norm_nonneg _))
        (ContinuousLinearMap.opNorm_nonneg R)
    _ = ‖R‖ * ‖J x‖ := by rw [one_mul]
    _ ≤ ‖R‖ * (‖J‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm J _)
        (ContinuousLinearMap.opNorm_nonneg R)
    _ ≤ ‖R‖ * (1 * ‖x‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))
        (ContinuousLinearMap.opNorm_nonneg R)
    _ = ‖R‖ * ‖x‖ := by rw [one_mul]

private lemma transfer_adjoint {E₁ E₂ : Type u}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (readTail : E₁ →L[ℂ] E₂) (Fout : E₁ →L[ℂ] E₁) (J : E₂ →L[ℂ] E₁) (R : E₁ →L[ℂ] E₁)
    (hRead : readTail = J.adjoint) (hFout : Fout.adjoint = Fout) :
    (readTail.comp (Fout.comp (R.comp (Fout.comp J)))).adjoint =
      readTail.comp (Fout.comp (R.adjoint.comp (Fout.comp J))) := by
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    hRead, ContinuousLinearMap.adjoint_adjoint, hFout]
  simp only [ContinuousLinearMap.comp_assoc]

private lemma conjugate_real_isometry {E : Type u} {A : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (U : A ≃ₗᵢ[ℝ] E) (P : E →L[ℝ] E) :
    let G : A →L[ℝ] A :=
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (P.comp U.toContinuousLinearEquiv.toContinuousLinearMap)
    (∀ a : A, U (G a) = P (U a)) ∧
    ‖G‖ ≤ ‖P‖ ∧
    (IsCompactOperator P → IsCompactOperator G) := by
  intro G
  refine ⟨fun a => ?_, ?_, fun hP => ?_⟩
  · change U (U.symm (P (U a))) = P (U a)
    exact U.apply_symm_apply (P (U a))
  · refine ContinuousLinearMap.opNorm_le_bound G (ContinuousLinearMap.opNorm_nonneg P) fun a => ?_
    change ‖U.symm (P (U a))‖ ≤ ‖P‖ * ‖a‖
    rw [U.symm.norm_map, ← U.norm_map a]
    exact ContinuousLinearMap.le_opNorm P (U a)
  · exact (hP.comp_clm U.toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap

run_cmd IO.println "AGY39_TAIL_TRANSFER_HELPERS_CHECKED"

/-- Compress the actual ±δ normal inverse pair and compact cutoffs onto the physical tail. -/
theorem the_same_original_inverse_pair_has_its_actual_physical_tail_compressions :
∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
  ∀ (b : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ) (e : Bool)
    (TB : V →ₗ.[ℂ] V),
    (∀ x y, (x,y) ∈ TB.graph ↔
      ∀ j : ℕ, b.repr y j = ((freq e j : ℂ)^2) * b.repr x j) →
    (∀ j : ℕ, 0 ≤ freq e j) →
    (∀ R : ℝ, Set.Finite {j : ℕ | freq e j ≤ R}) →
    let dt := (volume : Measure ℝ);
    let L := Lp (α := ℝ) V 2 dt;
    let F := scalarFourierModes b;
    let q := normalWeight freq e;
    let τ := normalTimeFrequency;
    let ang := fun a : ℝ × ℕ => freq e a.2;
    ∀ (δ : ℝ) (T0 Tt Ttt Tww B : L →L[ℂ] L),
      (∀ f : L, (fun a => F (T0 f) a) =ᵐ[ScalarModeMeasure]
        fun a => (q a : ℂ)⁻¹ * F f a) →
      (∀ f : L, (fun a => F (Tt f) a) =ᵐ[ScalarModeMeasure]
        fun a => (Complex.I * (τ a : ℂ) / (q a : ℂ)) * F f a) →
      (∀ f : L, (fun a => F (Ttt f) a) =ᵐ[ScalarModeMeasure]
        fun a => (-((τ a : ℂ)^2) / (q a : ℂ)) * F f a) →
      (∀ f : L, (fun a => F (Tww f) a) =ᵐ[ScalarModeMeasure]
        fun a => ((ang a : ℂ)^2 / (q a : ℂ)) * F f a) →
      (∀ f : L, (fun a => F (B f) a) =ᵐ[ScalarModeMeasure]
        fun a => (normalSymbol δ freq e a / (q a : ℂ)) * F f a) →
      let κ := normalShift δ e;
      let Bo := Tww - Ttt + ((2 * κ : ℝ) : ℂ) • Tt - ((κ ^ 2 : ℝ) : ℂ) • T0;
      let ψ : ℝ → ℝ := fun t => Real.smoothTransition (2 + t) * Real.smoothTransition (2 - t);
      let χ := fun (n : ℕ) (t : ℝ) => ψ (t / ((n : ℝ) + 1));
      ∀ γ : ℝ, 0 < δ → δ < γ →
        (∀ j : ℕ, γ ≤ freq e j ∨ e = false ∧ freq e j = 0) →
        let σp := normalSymbol δ freq e;
        let σm := normalSymbol (-δ) freq e;
        ∃ C > (0 : ℝ), (∀ a, q a ≤ C * ‖σp a‖ ∧ q a ≤ C * ‖σm a‖) ∧
        ∃ (Ip Im : L →L[ℂ] L),
          Ip.comp B = ContinuousLinearMap.id ℂ L ∧ B.comp Ip = ContinuousLinearMap.id ℂ L ∧
          Im.comp Bo = ContinuousLinearMap.id ℂ L ∧ Bo.comp Im = ContinuousLinearMap.id ℂ L ∧
          Ip.adjoint = Im ∧ ‖Ip‖ ≤ C ∧ ‖Im‖ ≤ C ∧
          (∀ f : L, (fun a => F (Ip f) a) =ᵐ[ScalarModeMeasure]
            fun a => ((q a : ℂ) / σp a) * F f a) ∧
          (∀ f : L, (fun a => F (Im f) a) =ᵐ[ScalarModeMeasure]
            fun a => ((q a : ℂ) / σm a) * F f a) ∧
          let Rp := T0.comp Ip;
          let Rm := T0.comp Im;
          (∀ f : L, (fun a => F (Rp f) a) =ᵐ[ScalarModeMeasure]
            fun a => (σp a)⁻¹ * F f a) ∧
          (∀ f : L, (fun a => F (Rm f) a) =ᵐ[ScalarModeMeasure]
            fun a => (σm a)⁻¹ * F f a) ∧
          Rp.adjoint = Rm ∧ ‖Rp‖ ≤ C * ‖T0‖ ∧ ‖Rm‖ ≤ C * ‖T0‖ ∧
          ∃ M : ℕ → L →L[ℂ] L,
            (∀ n f, (fun t : ℝ => M n f t) =ᵐ[dt] fun t => (χ n t : ℂ) • f t) ∧
            (∀ n, (M n).adjoint = M n ∧ ‖M n‖ ≤ 1 ∧ IsCompactOperator ((M n).comp T0)) ∧
            let Cp := fun n => (M n).comp (Rp.comp (M n));
            let Cm := fun n => (M n).comp (Rm.comp (M n));
            (∀ n, (Cp n).adjoint = Cm n ∧ IsCompactOperator (Cp n) ∧ IsCompactOperator (Cm n)) ∧
            (∀ f : L,
              Tendsto (fun n => Cp n f) atTop (𝓝 (Rp f)) ∧
              Tendsto (fun n => Cm n f) atTop (𝓝 (Rm f))) ∧
            let timeSet : Set ℝ := Set.Ioi 1;
            let dtTail := dt.restrict timeSet;
            let Tail := Lp (α := ℝ) V 2 dtTail;
            let far := fun t : ℝ =>
              Real.sin ((Real.pi / 2) * Real.smoothTransition (t - 2));
            ∀ (zeroExtend : Tail →ₗᵢ[ℂ] L),
              (∀ g : Tail, (fun t : ℝ => zeroExtend g t) =ᵐ[dt]
                timeSet.indicator (fun t => g t)) →
              let J := zeroExtend.toContinuousLinearMap;
              ∃ (readTail : L →L[ℂ] Tail) (Fout : L →L[ℂ] L),
                readTail = J.adjoint ∧ readTail.comp J = ContinuousLinearMap.id ℂ Tail ∧
                (∀ f : L, (fun t : ℝ => readTail f t) =ᵐ[dtTail] fun t => f t) ∧
                (∀ f : L, (fun t : ℝ => J (readTail f) t) =ᵐ[dt]
                  timeSet.indicator (fun t => f t)) ∧
                ‖J‖ ≤ 1 ∧ ‖readTail‖ ≤ 1 ∧
                Fout.adjoint = Fout ∧ ‖Fout‖ ≤ 1 ∧
                (∀ f : L, (fun t : ℝ => Fout f t) =ᵐ[dt] fun t => (far t : ℂ) • f t) ∧
                J.comp (readTail.comp Fout) = Fout ∧
                let transfer := fun (R : L →L[ℂ] L) => readTail.comp (Fout.comp (R.comp (Fout.comp J)));
                let Pp := transfer Rp;
                let Pm := transfer Rm;
                let Ppn := fun n => transfer (Cp n);
                let Pmn := fun n => transfer (Cm n);
                Pp.adjoint = Pm ∧ ‖Pp‖ ≤ C * ‖T0‖ ∧ ‖Pm‖ ≤ C * ‖T0‖ ∧
                (∀ n, (Ppn n).adjoint = Pmn n ∧ IsCompactOperator (Ppn n) ∧ IsCompactOperator (Pmn n)) ∧
                (∀ f : Tail, Tendsto (fun n => Ppn n f) atTop (𝓝 (Pp f)) ∧
                  Tendsto (fun n => Pmn n f) atTop (𝓝 (Pm f))) ∧
                letI : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V;
                ∀ (A : Type v) [NormedAddCommGroup A] [NormedSpace ℝ A]
                  (U : A ≃ₗᵢ[ℝ] Tail),
                  ∃ (Gp Gm : A →L[ℝ] A) (Gpn Gmn : ℕ → A →L[ℝ] A),
                    (∀ a : A, U (Gp a) = Pp (U a) ∧ U (Gm a) = Pm (U a)) ∧
                    (∀ n (a : A), U (Gpn n a) = Ppn n (U a) ∧
                      U (Gmn n a) = Pmn n (U a)) ∧
                    ‖Gp‖ ≤ C * ‖T0‖ ∧ ‖Gm‖ ≤ C * ‖T0‖ ∧
                    (∀ a b : A, inner ℂ (U (Gp a)) (U b) = inner ℂ (U a) (U (Gm b))) ∧
                    (∀ n, IsCompactOperator (Gpn n) ∧ IsCompactOperator (Gmn n) ∧
                      ∀ a b : A, inner ℂ (U (Gpn n a)) (U b) = inner ℂ (U a) (U (Gmn n b))) ∧
                    ∀ a : A, Tendsto (fun n => Gpn n a) atTop (𝓝 (Gp a)) ∧
                      Tendsto (fun n => Gmn n a) atTop (𝓝 (Gm a)) := by
  intro V _ _ _ b freq e TB hTB hFreq hFinite dt L F q τ ang δ T0 Tt Ttt Tww B h0 ht htt hww hB
    κ Bo ψ χ γ hδ hδγ hGap σp σm
  obtain ⟨C, hC, hC_both, Ip, Im, hIpB, hBIp, hImBo, hBoIm, hIp_adj, hIp_norm, hIm_norm,
    hIp_val, hIm_val, hRp_val, hRm_val, hRp_adj, hRp_norm, hRm_norm,
    M, hM_val, hM_props, hC_props, hC_strong⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDNormalInversePlusAndMinusHaveTheirActualCutAdjointPair.the_same_original_rc_normal_inverse_gives_the_actual_opposite_weight_and_compact_cut_adjoint
      V b freq e TB hTB hFreq hFinite δ T0 Tt Ttt Tww B h0 ht htt hww hB γ hδ hδγ hGap
  refine ⟨C, hC, hC_both, Ip, Im, hIpB, hBIp, hImBo, hBoIm, hIp_adj, hIp_norm, hIm_norm,
    hIp_val, hIm_val, hRp_val, hRm_val, hRp_adj, hRp_norm, hRm_norm,
    M, hM_val, hM_props, hC_props, hC_strong, ?_⟩
  intro timeSet dtTail Tail far zeroExtend hZeroExtend J
  obtain ⟨readTail, hRead_norm, hRead_val⟩ := build_readTail (V := V)
  obtain ⟨Fout, hFout_adj, hFout_norm, hFout_val⟩ := build_farMultiplier (V := V)
  have hJ_norm : ‖J‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound J zero_le_one fun g => by
      rw [one_mul]
      exact (zeroExtend.norm_map g).le
  have hRead_adj : readTail = J.adjoint := by
    apply (ContinuousLinearMap.eq_adjoint_iff readTail J).mpr
    intro f g
    rw [L2.inner_def, L2.inner_def]
    calc
      (∫ t : ℝ, inner ℂ (readTail f t) (g t) ∂dtTail)
          = ∫ t : ℝ, inner ℂ (f t) (g t) ∂dtTail := by
            refine integral_congr_ae ?_
            filter_upwards [hRead_val f] with t ht
            rw [ht]
      _ = ∫ t : ℝ, timeSet.indicator (fun t => inner ℂ (f t) (g t)) t ∂dt :=
            (integral_indicator measurableSet_Ioi).symm
      _ = ∫ t : ℝ, inner ℂ (f t) (J g t) ∂dt := by
            refine integral_congr_ae ?_
            filter_upwards [hZeroExtend g] with t ht
            change timeSet.indicator (fun t => inner ℂ (f t) (g t)) t =
              inner ℂ (f t) (zeroExtend g t)
            rw [ht]
            by_cases hmem : t ∈ timeSet
            · simp [hmem]
            · simp [hmem]
  have hReadJ : readTail.comp J = ContinuousLinearMap.id ℂ Tail := by
    ext g : 1
    apply Lp.ext
    filter_upwards [hRead_val (J g), ae_restrict_of_ae (hZeroExtend g),
      ae_restrict_mem measurableSet_Ioi] with t hr hz hmem
    change readTail (J g) t = g t
    rw [hr]
    change zeroExtend g t = g t
    rw [hz, Set.indicator_of_mem hmem]
  have hJRead_val (f : L) :
      (fun t : ℝ => J (readTail f) t) =ᵐ[dt] timeSet.indicator (fun t => f t) := by
    have hMem : ∀ᵐ t ∂dt, t ∈ timeSet → readTail f t = f t :=
      (ae_restrict_iff' measurableSet_Ioi).mp (hRead_val f)
    filter_upwards [hZeroExtend (readTail f), hMem] with t hz hrf
    change zeroExtend (readTail f) t = timeSet.indicator (fun t => f t) t
    rw [hz]
    by_cases hmem : t ∈ timeSet
    · simp [hmem, hrf hmem]
    · simp [hmem]
  have hJReadFout : J.comp (readTail.comp Fout) = Fout := by
    ext f : 1
    apply Lp.ext
    filter_upwards [hJRead_val (Fout f), hFout_val f] with t hjr hf
    change J (readTail (Fout f)) t = Fout f t
    rw [hjr]
    by_cases hmem : t ∈ timeSet
    · simp [hmem]
    · rw [Set.indicator_of_notMem hmem, hf, farProfile_zero_of_not_mem_Ioi_one hmem]
      simp
  refine ⟨readTail, Fout, hRead_adj, hReadJ, hRead_val, hJRead_val,
    hJ_norm, hRead_norm, hFout_adj, hFout_norm, hFout_val, hJReadFout, ?_⟩
  intro transfer Pp Pm Ppn Pmn
  have hPp_adj : Pp.adjoint = Pm := by
    dsimp only [Pp, Pm, transfer]
    rw [transfer_adjoint readTail Fout J _ hRead_adj hFout_adj, hRp_adj]
  have hPp_norm : ‖Pp‖ ≤ C * ‖T0‖ :=
    (transfer_opNorm_le readTail Fout J _ hRead_norm hFout_norm hJ_norm).trans hRp_norm
  have hPm_norm : ‖Pm‖ ≤ C * ‖T0‖ :=
    (transfer_opNorm_le readTail Fout J _ hRead_norm hFout_norm hJ_norm).trans hRm_norm
  have hPn_props (n : ℕ) :
      (Ppn n).adjoint = Pmn n ∧ IsCompactOperator (Ppn n) ∧ IsCompactOperator (Pmn n) := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [Ppn, Pmn, transfer]
      rw [transfer_adjoint readTail Fout J _ hRead_adj hFout_adj, (hC_props n).1]
    · exact (((hC_props n).2.1.comp_clm (Fout.comp J)).clm_comp Fout).clm_comp readTail
    · exact (((hC_props n).2.2.comp_clm (Fout.comp J)).clm_comp Fout).clm_comp readTail
  have hPn_strong (f : Tail) :
      Tendsto (fun n => Ppn n f) atTop (𝓝 (Pp f)) ∧
      Tendsto (fun n => Pmn n f) atTop (𝓝 (Pm f)) := by
    have hCont : Continuous (fun x : L => readTail (Fout x)) :=
      (readTail.comp Fout).continuous
    exact ⟨(hCont.tendsto _).comp (hC_strong (Fout (J f))).1,
      (hCont.tendsto _).comp (hC_strong (Fout (J f))).2⟩
  refine ⟨hPp_adj, hPp_norm, hPm_norm, hPn_props, hPn_strong, ?_⟩
  let _ : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  intro A _ _ U
  let conjU : (Tail →L[ℂ] Tail) → (A →L[ℝ] A) := fun P =>
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((P.restrictScalars ℝ).comp U.toContinuousLinearEquiv.toContinuousLinearMap)
  let Gp : A →L[ℝ] A := conjU Pp
  let Gm : A →L[ℝ] A := conjU Pm
  let Gpn : ℕ → A →L[ℝ] A := fun n => conjU (Ppn n)
  let Gmn : ℕ → A →L[ℝ] A := fun n => conjU (Pmn n)
  have hGp := conjugate_real_isometry U (Pp.restrictScalars ℝ)
  have hGm := conjugate_real_isometry U (Pm.restrictScalars ℝ)
  have hGpn (n : ℕ) := conjugate_real_isometry U ((Ppn n).restrictScalars ℝ)
  have hGmn (n : ℕ) := conjugate_real_isometry U ((Pmn n).restrictScalars ℝ)
  have hNorm_restrict (P : Tail →L[ℂ] Tail) : ‖P.restrictScalars ℝ‖ ≤ ‖P‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg P) fun x =>
      ContinuousLinearMap.le_opNorm P x
  refine ⟨Gp, Gm, Gpn, Gmn,
    fun a => ⟨hGp.1 a, hGm.1 a⟩,
    fun n a => ⟨(hGpn n).1 a, (hGmn n).1 a⟩,
    (hGp.2.1.trans (hNorm_restrict Pp)).trans hPp_norm,
    (hGm.2.1.trans (hNorm_restrict Pm)).trans hPm_norm,
    fun a b => ?_,
    fun n => ⟨(hGpn n).2.2 (hPn_props n).2.1, (hGmn n).2.2 (hPn_props n).2.2, fun a b => ?_⟩,
    fun a => ?_⟩
  · rw [hGp.1 a, hGm.1 b, ← hPp_adj]
    exact (ContinuousLinearMap.adjoint_inner_right Pp (U a) (U b)).symm
  · rw [(hGpn n).1 a, (hGmn n).1 b, ← (hPn_props n).1]
    exact (ContinuousLinearMap.adjoint_inner_right (Ppn n) (U a) (U b)).symm
  · have hCont : Continuous (fun y : Tail => U.symm y) := U.symm.continuous
    have h1 : Tendsto (fun n => U.symm (Ppn n (U a))) atTop (𝓝 (U.symm (Pp (U a)))) :=
      (hCont.tendsto _).comp (hPn_strong (U a)).1
    have h2 : Tendsto (fun n => U.symm (Pmn n (U a))) atTop (𝓝 (U.symm (Pm (U a)))) :=
      (hCont.tendsto _).comp (hPn_strong (U a)).2
    exact ⟨h1, h2⟩

run_cmd IO.println "AGY39_SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNormalAdjointPairCompressesToItsActualPhysicalTail
