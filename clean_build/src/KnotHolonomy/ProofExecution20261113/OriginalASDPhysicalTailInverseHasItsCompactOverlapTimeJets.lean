import KnotHolonomy.ProofExecution20261113.OriginalASDNormalAdjointPairCompressesToItsActualPhysicalTail
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarCylinderHasCompactLocalizedFirstTimeJets

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff InnerProductSpace BigOperators ENNReal _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 23000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalTailInverseHasItsCompactOverlapTimeJets
universe u v

open ContinuousLinearMap

private theorem compact_adjoint_of_compact {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hT : IsCompactOperator T) : IsCompactOperator T.adjoint := by
  let K : Set (H →L[ℂ] H) := {S | IsCompactOperator S}
  have hK : IsClosed K := isClosed_setOfPred_isCompactOperator
  apply (hK.closure_subset_iff.mpr Set.Subset.rfl)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨s, _, hs, hcover⟩ :=
    (hT.isCompact_closure_image_ball (𝕜₁ := ℂ) 2).finite_cover_balls (half_pos hε)
  let W := Submodule.span ℂ s
  let finiteW : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ hs
  let completeW : CompleteSpace W := FiniteDimensional.complete ℂ W
  let Q := W.orthogonalProjectionOnto
  let P := W.subtypeL.comp Q
  have hnear : ‖T - P.comp T‖ ≤ ε / 2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le
    intro x hx
    have hxball : x ∈ Metric.ball (0 : H) 2 := by
      simp [Metric.mem_ball, dist_eq_norm, hx]
    have hTx : T x ∈ closure (T '' Metric.ball (0 : H) 2) :=
      subset_closure ⟨x, hxball, rfl⟩
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcover hTx)
    have hyW : y ∈ W := Submodule.subset_span hy
    change ‖T x - W.starProjection (T x)‖ ≤ ε / 2
    rw [W.starProjection_minimal]
    have hb : BddBelow (Set.range fun z : W => ‖T x - (z : H)‖) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨z, rfl⟩
      exact norm_nonneg _
    exact (ciInf_le hb (⟨y, hyW⟩ : W)).trans (by simpa [dist_eq_norm] using (Metric.mem_ball.mp hxy).le)
  have hId : IsCompactOperator (id : W → W) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).mpr inferInstance
  have hPt : IsCompactOperator (P.comp T).adjoint := by
    simp only [P, ContinuousLinearMap.adjoint_comp]
    exact ((hId.comp_clm W.subtypeL.adjoint).clm_comp Q.adjoint).clm_comp T.adjoint
  refine ⟨(P.comp T).adjoint, hPt, ?_⟩
  calc
    dist T.adjoint (P.comp T).adjoint = dist T (P.comp T) :=
      ContinuousLinearMap.adjoint.isometry.dist_eq _ _
    _ = ‖T - P.comp T‖ := dist_eq_norm _ _
    _ ≤ ε / 2 := hnear
    _ < ε := half_lt_self hε

private theorem weak_time_mul {V : Type u}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (b : HilbertBasis ℕ ℂ V) (x y xc yc : Lp (α := ℝ) V 2 volume) (c : ℝ → ℝ)
    (hc : ContDiff ℝ ∞ c)
    (hxy : ∀ (j : ℕ) (phi : ℝ → ℝ), ContDiff ℝ ∞ phi → HasCompactSupport phi →
      (∫ t : ℝ, b.repr (y t) j * (phi t : ℂ)) =
        -(∫ t : ℝ, b.repr (x t) j * ((deriv phi t : ℝ) : ℂ)))
    (hxc : (fun t : ℝ => xc t) =ᵐ[volume] fun t => (c t : ℂ) • x t)
    (hyc : (fun t : ℝ => yc t) =ᵐ[volume]
      fun t => (c t : ℂ) • y t + ((deriv c t : ℝ) : ℂ) • x t)
    (j : ℕ) (phi : ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi) (hphiC : HasCompactSupport phi) :
    (∫ t : ℝ, b.repr (yc t) j * (phi t : ℂ)) =
      -(∫ t : ℝ, b.repr (xc t) j * ((deriv phi t : ℝ) : ℂ)) := by
  let coord : V →L[ℂ] ℂ := (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j).comp
    b.repr.toContinuousLinearEquiv.toContinuousLinearMap
  have hcoord (z : V) : b.repr z j = coord z := rfl
  have hderiv (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (deriv g) :=
    (contDiff_succ_iff_deriv.mp (by simpa using hg)).2.2
  have hInt (z : Lp (α := ℝ) V 2 volume) (g : ℝ → ℝ)
      (hg : Continuous g) (hgC : HasCompactSupport g) :
      Integrable (fun t : ℝ => coord (z t) * (g t : ℂ)) volume := by
    have hgLp : MemLp (fun t : ℝ => (g t : ℂ)) 2 volume :=
      (Complex.continuous_ofReal.comp hg).memLp_of_hasCompactSupport
        (hgC.comp_left Complex.ofReal_zero)
    exact (coord.comp_memLp z).integrable_mul hgLp
  let a : ℝ → ℂ := fun t => coord (y t) * ((c * phi) t : ℂ)
  let d : ℝ → ℂ := fun t => coord (x t) * ((deriv c * phi) t : ℂ)
  let r : ℝ → ℂ := fun t => coord (x t) * ((c * deriv phi) t : ℂ)
  have ha : Integrable a volume :=
    hInt y _ (hc.continuous.mul hphi.continuous) hphiC.mul_left
  have hd : Integrable d volume :=
    hInt x _ ((hderiv c hc).continuous.mul hphi.continuous) hphiC.mul_left
  have hr : Integrable r volume :=
    hInt x _ (hc.continuous.mul (hderiv phi hphi).continuous) hphiC.deriv.mul_left
  have htest :
      (∫ t : ℝ, a t) = -((∫ t : ℝ, d t) + (∫ t : ℝ, r t)) := by
    have h := hxy j (c * phi) (hc.mul hphi) hphiC.mul_left
    simp only [hcoord] at h
    rw [h, ← integral_add hd hr]
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    rw [deriv_mul (hc.differentiable (by simp) t) (hphi.differentiable (by simp) t)]
    simp only [d, r, Pi.mul_apply, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  have hleft : (∫ t : ℝ, b.repr (yc t) j * (phi t : ℂ)) =
      (∫ t : ℝ, a t) + (∫ t : ℝ, d t) := by
    rw [← integral_add ha hd]
    apply integral_congr_ae
    filter_upwards [hyc] with t ht
    rw [hcoord, ht]
    simp only [map_add, map_smul, smul_eq_mul, a, d, Pi.mul_apply, Complex.ofReal_mul]
    ring
  have hright : (∫ t : ℝ, b.repr (xc t) j * ((deriv phi t : ℝ) : ℂ)) =
      ∫ t : ℝ, r t := by
    apply integral_congr_ae
    filter_upwards [hxc] with t ht
    rw [hcoord, ht]
    simp only [map_smul, smul_eq_mul, r, Pi.mul_apply, Complex.ofReal_mul]
    ring
  rw [hleft, hright, htest]
  ring


theorem the_same_physical_end_inverse_pair_has_actual_compact_overlap_time_jets : ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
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
                    (∀ a : A, Tendsto (fun n => Gpn n a) atTop (𝓝 (Gp a)) ∧
                      Tendsto (fun n => Gmn n a) atTop (𝓝 (Gm a))) ∧
                    ∀ chi : ℝ → ℝ, ContDiff ℝ ∞ chi → HasCompactSupport chi →
                      tsupport chi ⊆ timeSet →
                      let cut := fun t : ℝ => chi t * far t;
                      ∃ (Mchi Mcut Mdot : L →L[ℂ] L),
                        Mchi.adjoint = Mchi ∧
                        (∀ f : L, (fun t : ℝ => Mchi f t) =ᵐ[dt] fun t => (chi t : ℂ) • f t) ∧
                        (∀ f : L, (fun t : ℝ => Mcut f t) =ᵐ[dt] fun t => (cut t : ℂ) • f t) ∧
                        (∀ f : L, (fun t : ℝ => Mdot f t) =ᵐ[dt] fun t => ((deriv cut t : ℝ) : ℂ) • f t) ∧
                        let Lchi := readTail.comp (Mchi.comp J);
                        let Rhs := Fout.comp J;
                        let Vp := Lchi.comp Pp;
                        let Vm := Lchi.comp Pm;
                        let Tp := readTail.comp
                          ((Mcut.comp (Tt.comp Ip) + Mdot.comp Rp).comp Rhs);
                        let Tm := readTail.comp
                          ((Mcut.comp (Tt.comp Im) + Mdot.comp Rm).comp Rhs);
                        Lchi.adjoint = Lchi ∧
                        Vp = readTail.comp (Mcut.comp (Rp.comp Rhs)) ∧
                        Vm = readTail.comp (Mcut.comp (Rm.comp Rhs)) ∧
                        Vp.adjoint = Pm.comp Lchi ∧ Vm.adjoint = Pp.comp Lchi ∧
                        IsCompactOperator Vp ∧ IsCompactOperator Vm ∧
                        IsCompactOperator (Pp.comp Lchi) ∧ IsCompactOperator (Pm.comp Lchi) ∧
                        IsCompactOperator Tp ∧ IsCompactOperator Tm ∧
                        ‖Tp‖ ≤ C * (‖Mcut‖ * ‖Tt‖ + ‖Mdot‖ * ‖T0‖) ∧
                        ‖Tm‖ ≤ C * (‖Mcut‖ * ‖Tt‖ + ‖Mdot‖ * ‖T0‖) ∧
                        (∀ (f : Tail) (j : ℕ) (phi : ℝ → ℝ), ContDiff ℝ ∞ phi →
                          HasCompactSupport phi →
                          (∫ t : ℝ, b.repr (J (Tp f) t) j * (phi t : ℂ) ∂dt) =
                            -(∫ t : ℝ, b.repr (J (Vp f) t) j * ((deriv phi t : ℝ) : ℂ) ∂dt) ∧
                          (∫ t : ℝ, b.repr (J (Tm f) t) j * (phi t : ℂ) ∂dt) =
                            -(∫ t : ℝ, b.repr (J (Vm f) t) j * ((deriv phi t : ℝ) : ℂ) ∂dt)) ∧
                        ∃ DtP DtM : A →L[ℝ] A,
                          IsCompactOperator DtP ∧ IsCompactOperator DtM ∧
                          (∀ f : A, U (DtP f) = Tp (U f) ∧ U (DtM f) = Tm (U f)) ∧
                          ‖DtP‖ ≤ C * (‖Mcut‖ * ‖Tt‖ + ‖Mdot‖ * ‖T0‖) ∧
                          ‖DtM‖ ≤ C * (‖Mcut‖ * ‖Tt‖ + ‖Mdot‖ * ‖T0‖) := by
  intro V _ _ _ b freq e TB hTB hfreq hfinite dt L F q tau ang
    δ T0 Tt Ttt Tww B hT0 hTt hTtt hTww hB kappa Bo psi chiN γ hδ hδγ hgap σp σm
  obtain ⟨C, hC, hσ, Ip, Im, hIpB, hBIp, hImBo, hBoIm,
      hIadj, hIpNorm, hImNorm, hIpFourier, hImFourier, hAfterI⟩ :=
    OriginalASDNormalAdjointPairCompressesToItsActualPhysicalTail.the_same_original_inverse_pair_has_its_actual_physical_tail_compressions
        V b freq e TB hTB hfreq hfinite δ T0 Tt Ttt Tww B hT0 hTt hTtt hTww hB γ hδ hδγ hgap
  refine ⟨C, hC, hσ, Ip, Im, hIpB, hBIp, hImBo, hBoIm, hIadj, hIpNorm, hImNorm,
    hIpFourier, hImFourier, ?_⟩
  intro Rp Rm
  obtain ⟨hRpFourier, hRmFourier, hRadj, hRpNorm, hRmNorm, M, hM, hMNorm, hAfterM⟩ :=
    hAfterI
  refine ⟨hRpFourier, hRmFourier, hRadj, hRpNorm, hRmNorm, M, hM, hMNorm, ?_⟩
  intro Cp Cm
  obtain ⟨hCpair, hClimit, hTail⟩ := hAfterM
  refine ⟨hCpair, hClimit, ?_⟩
  intro timeSet dtTail Tail far zeroExtend hzeroExtend J
  obtain ⟨readTail, Fout, hRead, hReadJ, hReadAE, hJReadAE, hJNorm, hReadNorm,
      hFoutAdj, hFoutNorm, hFoutAE, hJRFout, hAfterRead⟩ := hTail zeroExtend hzeroExtend
  refine ⟨readTail, Fout, hRead, hReadJ, hReadAE, hJReadAE, hJNorm, hReadNorm,
    hFoutAdj, hFoutNorm, hFoutAE, hJRFout, ?_⟩
  intro transfer Pp Pm Ppn Pmn
  obtain ⟨hPadj, hPpNorm, hPmNorm, hPpair, hPlimit, hPhysical⟩ := hAfterRead
  refine ⟨hPadj, hPpNorm, hPmNorm, hPpair, hPlimit, ?_⟩
  intro A _ _ U
  obtain ⟨Gp, Gm, Gpn, Gmn, hG, hGn, hGpNorm, hGmNorm, hGadj, hGcompact, hGlimit⟩ :=
    hPhysical A U
  refine ⟨Gp, Gm, Gpn, Gmn, hG, hGn, hGpNorm, hGmNorm, hGadj, hGcompact, hGlimit, ?_⟩
  intro chi hchi hchiCompact hchiTail cut

  -- Identify the localized Fourier multipliers with the inputs of the physical inverses.
  obtain ⟨S0, S1, _, _, hS0, hS1, hWeak, hCompact⟩ :=
    OriginalASDWeightedScalarCylinderHasCompactLocalizedFirstTimeJets.the_same_modal_normal_domain_has_compact_localized_order_zero_and_one_time_jets
        V b freq e hfinite
  have hS0eq : S0 = T0 := by
    ext1 f
    apply F.injective
    exact Lp.ext ((hS0 f).trans (hT0 f).symm)
  have hS1eq : S1 = Tt := by
    ext1 f
    apply F.injective
    exact Lp.ext ((hS1 f).trans (hTt f).symm)
  subst S0
  subst S1
  have hfar : ContDiff ℝ ∞ far :=
    Real.contDiff_sin.comp
      (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))
  have hcut : ContDiff ℝ ∞ cut := hchi.mul hfar
  have hcutCompact : HasCompactSupport cut := hchiCompact.mul_right
  have hdot : ContDiff ℝ ∞ (deriv cut) :=
    (contDiff_succ_iff_deriv.mp (by simpa using hcut)).2.2
  have hcutTail : tsupport cut ⊆ timeSet := by
    apply Set.Subset.trans (closure_mono ?_) hchiTail
    intro t ht
    exact fun hzero => ht (by simp [cut, hzero])
  have hcutZero : ∀ t ∉ timeSet, cut t = 0 :=
    Function.support_subset_iff'.mp (subset_closure.trans hcutTail)
  have hdotZero : ∀ t ∉ timeSet, deriv cut t = 0 :=
    Function.support_subset_iff'.mp (subset_closure.trans (tsupport_deriv_subset.trans hcutTail))
  obtain ⟨Mchi, hMchi, _, _⟩ := hCompact chi hchi hchiCompact
  obtain ⟨Mcut, hMcut, hCut0, hCut1⟩ := hCompact cut hcut hcutCompact
  obtain ⟨Mdot, hMdot, hDot0, _⟩ := hCompact (deriv cut) hdot hcutCompact.deriv
  have hMchiAdj : Mchi.adjoint = Mchi := by
    symm
    apply (ContinuousLinearMap.eq_adjoint_iff Mchi Mchi).mpr
    intro f g
    simp only [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hMchi f, hMchi g] with t hf hg
    rw [hf, hg, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  refine ⟨Mchi, Mcut, Mdot, hMchiAdj, hMchi, hMcut, hMdot, ?_⟩
  intro Lchi Rhs Vp Vm Tp Tm

  have hCutMul (x : L) : Mchi (Fout x) = Mcut x := by
    apply Lp.ext
    filter_upwards [hMchi (Fout x), hFoutAE x, hMcut x] with t h₁ h₂ h₃
    rw [h₁, h₂, h₃, smul_smul, ← Complex.ofReal_mul]
  have hJRF (x : L) : J (readTail (Fout x)) = Fout x :=
    DFunLike.congr_fun hJRFout x
  have hValue (R : L →L[ℂ] L) :
      Lchi.comp (transfer R) = readTail.comp (Mcut.comp (R.comp Rhs)) := by
    ext1 f
    change readTail (Mchi (J (readTail (Fout (R (Rhs f)))))) =
      readTail (Mcut (R (Rhs f)))
    rw [hJRF, hCutMul]
  have hReadEq : readTail = J.adjoint := hRead
  have hLchiAdj : Lchi.adjoint = Lchi := by
    simp only [Lchi, ContinuousLinearMap.adjoint_comp, hMchiAdj, hReadEq,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]
  have hPadjEq : Pp.adjoint = Pm := hPadj
  have hVpAdj : Vp.adjoint = Pm.comp Lchi := by
    simp only [Vp, ContinuousLinearMap.adjoint_comp, hLchiAdj, hPadjEq]
  have hPmAdj : Pm.adjoint = Pp := by
    rw [← hPadjEq, ContinuousLinearMap.adjoint_adjoint]
  have hVmAdj : Vm.adjoint = Pp.comp Lchi := by
    simp only [Vm, ContinuousLinearMap.adjoint_comp, hLchiAdj, hPmAdj]
  let Val := fun I : L →L[ℂ] L => readTail.comp (Mcut.comp ((T0.comp I).comp Rhs))
  let Jet := fun I : L →L[ℂ] L => readTail.comp
    ((Mcut.comp (Tt.comp I) + Mdot.comp (T0.comp I)).comp Rhs)
  have hVp : Vp = Val Ip := hValue Rp
  have hVm : Vm = Val Im := hValue Rm
  have hRhsNorm : ‖Rhs‖ ≤ 1 := by
    exact (ContinuousLinearMap.opNorm_comp_le Fout J).trans
      (by simpa using mul_le_mul hFoutNorm hJNorm (norm_nonneg J) zero_le_one)

  have hLocal (I : L →L[ℂ] L) (hI : ‖I‖ ≤ C) :
      IsCompactOperator (Val I) ∧ IsCompactOperator (Jet I) ∧
        ‖Jet I‖ ≤ C * (‖Mcut‖ * ‖Tt‖ + ‖Mdot‖ * ‖T0‖) := by
    have hVal : IsCompactOperator (Val I) := by
      change IsCompactOperator (fun f : Tail => readTail (Mcut (T0 (I (Rhs f)))))
      exact (((hCut0.comp_clm I).comp_clm Rhs).clm_comp readTail)
    have h₁ : IsCompactOperator (Mcut.comp (Tt.comp I)) := by
      change IsCompactOperator (fun f : L => Mcut (Tt (I f)))
      exact hCut1.comp_clm I
    have h₂ : IsCompactOperator (Mdot.comp (T0.comp I)) := by
      change IsCompactOperator (fun f : L => Mdot (T0 (I f)))
      exact hDot0.comp_clm I
    have hsum : IsCompactOperator (Mcut.comp (Tt.comp I) + Mdot.comp (T0.comp I)) :=
      h₁.add h₂
    refine ⟨hVal, (hsum.comp_clm Rhs).clm_comp readTail, ?_⟩
    have hwrap (S : L →L[ℂ] L) : ‖readTail.comp (S.comp Rhs)‖ ≤ ‖S‖ := by
      have hSRhs : ‖S.comp Rhs‖ ≤ ‖S‖ :=
        (ContinuousLinearMap.opNorm_comp_le S Rhs).trans
          (by simpa using mul_le_mul_of_nonneg_left hRhsNorm (norm_nonneg S))
      exact (ContinuousLinearMap.opNorm_comp_le readTail (S.comp Rhs)).trans
        (by simpa using mul_le_mul hReadNorm hSRhs (norm_nonneg (S.comp Rhs)) zero_le_one)
    have hterm (X Y : L →L[ℂ] L) : ‖X.comp (Y.comp I)‖ ≤ ‖X‖ * ‖Y‖ * C := by
      calc
        ‖X.comp (Y.comp I)‖ ≤ ‖X‖ * ‖Y.comp I‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖X‖ * (‖Y‖ * C) :=
          mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le Y I).trans
            (mul_le_mul_of_nonneg_left hI (norm_nonneg Y))) (norm_nonneg X)
        _ = ‖X‖ * ‖Y‖ * C := by ring
    calc
      ‖Jet I‖ ≤ ‖Mcut.comp (Tt.comp I) + Mdot.comp (T0.comp I)‖ := hwrap _
      _ ≤ ‖Mcut.comp (Tt.comp I)‖ + ‖Mdot.comp (T0.comp I)‖ :=
        ContinuousLinearMap.opNorm_add_le _ _
      _ ≤ ‖Mcut‖ * ‖Tt‖ * C + ‖Mdot‖ * ‖T0‖ * C :=
        add_le_add (hterm Mcut Tt) (hterm Mdot T0)
      _ = C * (‖Mcut‖ * ‖Tt‖ + ‖Mdot‖ * ‖T0‖) := by ring
  obtain ⟨hValP, hJetP, hJetPNorm⟩ := hLocal Ip hIpNorm
  obtain ⟨hValM, hJetM, hJetMNorm⟩ := hLocal Im hImNorm
  have hVpCompact : IsCompactOperator Vp := hVp ▸ hValP
  have hVmCompact : IsCompactOperator Vm := hVm ▸ hValM
  have hRightP : IsCompactOperator (Pp.comp Lchi) :=
    hVmAdj ▸ compact_adjoint_of_compact Vm hVmCompact
  have hRightM : IsCompactOperator (Pm.comp Lchi) :=
    hVpAdj ▸ compact_adjoint_of_compact Vp hVpCompact

  -- Both product-rule terms vanish outside the actual tail, so extension recovers them.
  have hLift (z : L) (hz : ∀ᵐ t ∂dt, t ∉ timeSet → z t = 0) :
      (fun t : ℝ => J (readTail z) t) =ᵐ[dt] fun t => z t := by
    filter_upwards [hJReadAE z, hz] with t ht hzero
    rw [ht]
    by_cases hmem : t ∈ timeSet
    · exact Set.indicator_of_mem hmem _
    · rw [Set.indicator_of_notMem hmem, hzero hmem]
  have hWeakJet (I : L →L[ℂ] L) (f : Tail) (j : ℕ) (phi : ℝ → ℝ)
      (hphi : ContDiff ℝ ∞ phi) (hphiCompact : HasCompactSupport phi) :
      (∫ t : ℝ, b.repr (J (Jet I f) t) j * (phi t : ℂ) ∂dt) =
        -(∫ t : ℝ, b.repr (J (Val I f) t) j * ((deriv phi t : ℝ) : ℂ) ∂dt) := by
    let g := I (Rhs f)
    let x := T0 g
    let y := Tt g
    let xc := Mcut x
    let yc := Mcut y + Mdot x
    have hxc : (fun t : ℝ => xc t) =ᵐ[dt] fun t => (cut t : ℂ) • x t := hMcut x
    have hyc : (fun t : ℝ => yc t) =ᵐ[dt]
        fun t => (cut t : ℂ) • y t + ((deriv cut t : ℝ) : ℂ) • x t := by
      filter_upwards [Lp.coeFn_add (Mcut y) (Mdot x), hMcut y, hMdot x] with t h₀ h₁ h₂
      rw [h₀]
      exact congrArg₂ (· + ·) h₁ h₂
    have hxZero : ∀ᵐ t ∂dt, t ∉ timeSet → xc t = 0 := by
      filter_upwards [hxc] with t ht hmem
      simp [ht, hcutZero t hmem]
    have hyZero : ∀ᵐ t ∂dt, t ∉ timeSet → yc t = 0 := by
      filter_upwards [hyc] with t ht hmem
      simp [ht, hcutZero t hmem, hdotZero t hmem]
    exact weak_time_mul b x y (J (Val I f)) (J (Jet I f)) cut hcut
      ((hWeak g y).mp rfl) ((hLift xc hxZero).trans hxc)
      ((hLift yc hyZero).trans hyc) j phi hphi hphiCompact

  refine ⟨hLchiAdj, hVp, hVm, hVpAdj, hVmAdj, hVpCompact, hVmCompact,
    hRightP, hRightM, hJetP, hJetM, hJetPNorm, hJetMNorm, ?_, ?_⟩
  · intro f j phi hphi hphiCompact
    constructor
    · rw [hVp]
      exact hWeakJet Ip f j phi hphi hphiCompact
    · rw [hVm]
      exact hWeakJet Im f j phi hphi hphiCompact
  · let realTransport := fun X : Tail →L[ℂ] Tail =>
      U.symm.toLinearIsometry.toContinuousLinearMap.comp
        ((X.restrictScalars ℝ).comp U.toLinearIsometry.toContinuousLinearMap)
    have hTransportApply (X : Tail →L[ℂ] Tail) (a : A) :
        U (realTransport X a) = X (U a) := U.apply_symm_apply _
    have hTransportCompact (X : Tail →L[ℂ] Tail) (hX : IsCompactOperator X) :
        IsCompactOperator (realTransport X) :=
      (hX.comp_clm U.toLinearIsometry.toContinuousLinearMap).clm_comp
        U.symm.toLinearIsometry.toContinuousLinearMap
    have hTransportNorm (X : Tail →L[ℂ] Tail) : ‖realTransport X‖ ≤ ‖X‖ := by
      apply ContinuousLinearMap.opNorm_le_bound (realTransport X) (norm_nonneg X)
      intro a
      change ‖U.symm (X (U a))‖ ≤ ‖X‖ * ‖a‖
      simpa only [LinearIsometryEquiv.norm_map] using X.le_opNorm (U a)
    exact ⟨realTransport Tp, realTransport Tm,
      hTransportCompact Tp hJetP, hTransportCompact Tm hJetM,
      fun a => ⟨hTransportApply Tp a, hTransportApply Tm a⟩,
      (hTransportNorm Tp).trans hJetPNorm, (hTransportNorm Tm).trans hJetMNorm⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalTailInverseHasItsCompactOverlapTimeJets
