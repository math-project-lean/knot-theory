import KnotHolonomy.ProofExecution20261113.OriginalASDProductTimeTestsHaveTheirActualWeakHilbertJets
import KnotHolonomy.ProofExecution20261113.OriginalASDCommonComplexHilbertModesReadBothRealPhysicalColors
import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarComplexificationHasTheActualFourierInput

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013
open scoped ContDiff InnerProductSpace ENNReal BigOperators _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 320000
set_option maxHeartbeats 16000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalColorPairsGiveTimeTestsInTheSameSpectralHilbertSpace

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1244:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4c57be8f601d_B1244_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
∀ (K : Representative) (e : Bool) (ν : ℝ), 0 < ν →
  let Kb := ASDGeometry.endKnot (K := K) e;
  let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
  let μ := KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure Kb ν;
  let dt := (volume : Measure ℝ);
  let A := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2;
  let EndR := Lp A 2 μ;
  let V := lp (fun _ : ℕ => ℂ) 2;
  let L := Lp V 2 dt;
  let paired := fun (x₀ x₁ y₀ y₁ : A) =>
    ((inner ℝ x₀ y₀ + inner ℝ x₁ y₁ : ℝ) : ℂ) +
      Complex.I * ((inner ℝ x₀ y₁ - inner ℝ x₁ y₀ : ℝ) : ℂ);
  ∀ (readScalar : V ≃ₗᵢ[ℝ] WithLp 2 (EndR × EndR)),
    (∀ v : V, readScalar ((Complex.I : ℂ) • v) =
      WithLp.toLp 2 (-(readScalar v).snd,(readScalar v).fst)) →
  ∀ (a b C : ℝ), 1 < a → a ≤ b → 0 ≤ C →
  ∀ (f₀ f₁ : Fin 3 → B × ℝ → A),
    (∀ j, StronglyMeasurable (f₀ j) ∧ StronglyMeasurable (f₁ j)) →
    (∀ (j : Fin 2) (y : B) (t : ℝ),
      HasDerivAt (fun s : ℝ => f₀ j.castSucc (y,s)) (f₀ j.succ (y,t)) t ∧
      HasDerivAt (fun s : ℝ => f₁ j.castSucc (y,s)) (f₁ j.succ (y,t)) t) →
    (∀ y : B, Continuous (fun t : ℝ => f₀ 2 (y,t)) ∧
      Continuous (fun t : ℝ => f₁ 2 (y,t))) →
    (∀ j y t, ‖f₀ j (y,t)‖ ≤ C ∧ ‖f₁ j (y,t)‖ ≤ C) →
    (∀ y t, t ∉ Set.Icc a b → f₀ 0 (y,t) = 0 ∧ f₁ 0 (y,t) = 0) →
    ∃ (u : Fin 3 → ℝ → V) (z : Fin 3 → L),
      (∀ (j : Fin 3) (t : ℝ),
        (fun y : B => (readScalar (u j t)).fst y) =ᵐ[μ] fun y => f₀ j (y,t)) ∧
      (∀ (j : Fin 3) (t : ℝ),
        (fun y : B => (readScalar (u j t)).snd y) =ᵐ[μ] fun y => f₁ j (y,t)) ∧
      (∀ j, StronglyMeasurable (u j) ∧ MemLp (u j) 2 dt ∧
        ((fun t : ℝ => z j t) =ᵐ[dt] u j) ∧ tsupport (u j) ⊆ Set.Icc a b) ∧
      (∀ (j : Fin 2) (t : ℝ), HasDerivAt (u j.castSucc) (u j.succ t) t) ∧
      (∀ (eb : HilbertBasis ℕ ℂ V) (j : Fin 2) (k : ℕ) (ψ : ℝ → ℝ),
        ContDiff ℝ 1 ψ → HasCompactSupport ψ →
        (∫ t : ℝ, eb.repr (z j.succ t) k * (ψ t : ℂ) ∂dt) =
          -(∫ t : ℝ, eb.repr (z j.castSucc t) k * ((deriv ψ t : ℝ) : ℂ) ∂dt)) ∧
      ∀ (g₀ g₁ : B × ℝ → A) (v : L),
        MemLp g₀ 2 (μ.prod dt) → MemLp g₁ 2 (μ.prod dt) →
        (∀ᵐ t ∂dt,
          ((fun y : B => (readScalar (v t)).fst y) =ᵐ[μ] fun y => g₀ (y,t)) ∧
          ((fun y : B => (readScalar (v t)).snd y) =ᵐ[μ] fun y => g₁ (y,t))) →
        ∀ j : Fin 3,
          Integrable (fun p : B × ℝ => paired (g₀ p) (g₁ p) (f₀ j p) (f₁ j p)) (μ.prod dt) ∧
          (∫ t : ℝ, inner ℂ (v t) (z j t) ∂dt) =
            ∫ p : B × ℝ, paired (g₀ p) (g₁ p) (f₀ j p) (f₁ j p) ∂(μ.prod dt)


run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

private theorem norm_sq_angular_integral
    {X A : Type*} [MeasurableSpace X] [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {μ : Measure X} (u : Lp A 2 μ) :
    ‖u‖ ^ 2 = ∫ y, ‖u y‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq u, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private theorem bounded_L2_error_tendsTo_zero
    {X A ι : Type*} [MeasurableSpace X] [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    (μ : Measure X) [IsFiniteMeasure μ] {l : Filter ι} [l.IsCountablyGenerated]
    (u : ι → Lp A 2 μ) (error : ι → X → A)
    (hRead : ∀ i, (fun y => u i y) =ᵐ[μ] error i)
    (D : ℝ) (hBound : ∀ᶠ i in l, ∀ y, ‖error i y‖ ≤ D)
    (hLimit : ∀ y, Tendsto (fun i => error i y) l (𝓝 0)) :
    Tendsto (fun i => ‖u i‖) l (𝓝 0) := by
  have hMeasured (i : ι) : AEStronglyMeasurable (fun y => ‖error i y‖ ^ 2) μ :=
    (((Lp.aestronglyMeasurable (u i)).congr (hRead i)).norm).pow 2
  have hDominated : Tendsto (fun i => ∫ y, ‖error i y‖ ^ 2 ∂μ) l (𝓝 0) := by
    have hn := tendsto_integral_filter_of_dominated_convergence
      (μ := μ) (F := fun i y => ‖error i y‖ ^ 2) (f := fun _ => (0 : ℝ))
      (fun _ => D ^ 2) (Eventually.of_forall hMeasured)
      (hBound.mono fun i hi => Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hi y) 2)
      (integrable_const (D ^ 2))
      (Eventually.of_forall fun y => by simpa using (hLimit y).norm.pow 2)
    simpa only [integral_zero] using hn
  have hNorm (i : ι) : ‖u i‖ ^ 2 = ∫ y, ‖error i y‖ ^ 2 ∂μ := by
    rw [norm_sq_angular_integral]
    apply integral_congr_ae
    exact (hRead i).mono fun y hy => congrArg (fun a : A => ‖a‖ ^ 2) hy
  simp_rw [← hNorm] at hDominated
  have hS := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hDominated
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hS

private theorem continuous_angular_slice
    {X A : Type*} [MeasurableSpace X] [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ → A) (u : ℝ → Lp A 2 μ)
    (hu : ∀ t, (fun y => u t y) =ᵐ[μ] fun y => f y t)
    (C : ℝ) (hBound : ∀ y t, ‖f y t‖ ≤ C) (hCont : ∀ y, Continuous (f y)) :
    Continuous u := by
  refine continuous_iff_continuousAt.2 fun t => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine bounded_L2_error_tendsTo_zero μ (fun s => u s - u t)
    (fun s y => f y s - f y t) ?_ (2 * C) ?_ ?_
  · intro s
    filter_upwards [Lp.coeFn_sub (u s) (u t), hu s, hu t] with y h hs ht
    rw [h, Pi.sub_apply, hs, ht]
  · exact Eventually.of_forall fun s y => by
      calc
        ‖f y s - f y t‖ ≤ ‖f y s‖ + ‖f y t‖ := norm_sub_le _ _
        _ ≤ 2 * C := by linarith [hBound y s, hBound y t]
  · intro y
    have hc : Tendsto (fun _ : ℝ => f y t) (𝓝 t) (𝓝 (f y t)) := tendsto_const_nhds
    simpa only [sub_self] using ((hCont y).tendsto t).sub hc

private theorem bounded_time_slope {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f f' : ℝ → A) (C : ℝ) (hC : 0 ≤ C) (hD : ∀ t, HasDerivAt f (f' t) t)
    (hBound : ∀ t, ‖f' t‖ ≤ C) (s t : ℝ) : ‖slope f t s‖ ≤ C := by
  by_cases h : s = t
  · simpa [h] using hC
  have hDiff : ‖f s - f t‖ ≤ C * ‖s - t‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r (_ : r ∈ (Set.univ : Set ℝ)) => (hD r).hasDerivWithinAt)
      (fun r _ => hBound r) (convex_univ : Convex ℝ (Set.univ : Set ℝ))
      (mem_univ t) (mem_univ s)
  rw [slope_def_module, norm_smul, norm_inv]
  calc
    ‖s - t‖⁻¹ * ‖f s - f t‖ ≤ ‖s - t‖⁻¹ * (C * ‖s - t‖) :=
      mul_le_mul_of_nonneg_left hDiff (inv_nonneg.mpr (norm_nonneg _))
    _ = C := by
      have hn : ‖s - t‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
      rw [← mul_left_comm, inv_mul_cancel₀ hn, mul_one]

private theorem angular_slice_hasDerivative
    {X A : Type*} [MeasurableSpace X] [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    (μ : Measure X) [IsFiniteMeasure μ] (f f' : X → ℝ → A)
    (u v : ℝ → Lp A 2 μ)
    (hu : ∀ t, (fun y => u t y) =ᵐ[μ] fun y => f y t)
    (hv : ∀ t, (fun y => v t y) =ᵐ[μ] fun y => f' y t)
    (C : ℝ) (hC : 0 ≤ C) (hBound : ∀ y t, ‖f' y t‖ ≤ C)
    (hD : ∀ y t, HasDerivAt (f y) (f' y t) t) (t : ℝ) :
    HasDerivAt u (v t) t := by
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  refine bounded_L2_error_tendsTo_zero μ (fun s => slope u t s - v t)
    (fun s y => slope (f y) t s - f' y t) ?_ (2 * C) ?_ ?_
  · intro s
    let r := (s - t)⁻¹
    have hs : slope u t s = r • (u s - u t) := slope_def_module _ _ _
    filter_upwards [Lp.coeFn_sub (slope u t s) (v t), Lp.coeFn_smul r (u s - u t),
      Lp.coeFn_sub (u s) (u t), hu s, hu t, hv t] with y h₀ h₁ h₂ h₃ h₄ h₅
    rw [h₀, Pi.sub_apply, hs, h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃, h₄, h₅,
      slope_def_module]
  · exact Eventually.of_forall fun s y => by
      calc
        ‖slope (f y) t s - f' y t‖ ≤ ‖slope (f y) t s‖ + ‖f' y t‖ := norm_sub_le _ _
        _ ≤ 2 * C := by
          have hs := bounded_time_slope (f y) (f' y) C hC (hD y) (hBound y) s t
          linarith only [hs, hBound y t]
  · intro y
    have hc : Tendsto (fun _ : ℝ => f' y t) (𝓝[≠] t) (𝓝 (f' y t)) := tendsto_const_nhds
    simpa only [sub_self] using (hD y t).tendsto_slope.sub hc

run_cmd recordBoundary "POINTWISE_TANGENT_QUOTIENT_DOMINATION_AND_ANGULAR_L2_JETS"


private theorem derivative_zero_off_closed_interval
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (a b : ℝ) {f f₁ : ℝ → A} (hD : ∀ t, HasDerivAt f (f₁ t) t)
    (hf : ∀ t, t ∉ Icc a b → f t = 0) :
    ∀ t, t ∉ Icc a b → f₁ t = 0 := by
  intro t ht
  have hEq : f =ᶠ[𝓝 t] (fun _ => (0 : A)) := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with s hs
    exact hf s hs
  exact (hD t).unique ((hasDerivAt_const t (0 : A)).congr_of_eventuallyEq hEq)

private theorem interval_reads_whole (a b : ℝ) (hab : a ≤ b)
    (F : ℝ → ℂ) (hZero : ∀ t ∉ Icc a b, F t = 0) (ψ : ℝ → ℝ) :
    (∫ t in (a - 1)..(b + 1), ψ t • F t) = ∫ t : ℝ, ψ t • F t := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have hOut : t ∉ Icc a b := fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [hZero t hOut, smul_zero]

private theorem compact_time_ibp (a b : ℝ) (hab : a ≤ b) (F F₁ : ℝ → ℂ)
    (hD : ∀ t, HasDerivAt F (F₁ t) t) (hCont : Continuous F₁)
    (hZero : ∀ t ∉ Icc a b, F t = 0) (hZero₁ : ∀ t ∉ Icc a b, F₁ t = 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    (∫ t : ℝ, F₁ t * (ψ t : ℂ)) = -(∫ t : ℝ, F t * ((deriv ψ t : ℝ) : ℂ)) := by
  have hDψ (t : ℝ) : HasDerivAt ψ (deriv ψ t) t :=
    (hψ.differentiable one_ne_zero t).hasDerivAt
  have hDerivCont : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
  have hF : Continuous F := continuous_iff_continuousAt.2 fun t => (hD t).continuousAt
  have h := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    (a := a - 1) (b := b + 1) hψ.continuous.continuousOn hF.continuousOn
    (fun t _ => hDψ t) (fun t _ => hD t)
    (hDerivCont.intervalIntegrable _ _) (hCont.intervalIntegrable _ _)
  have hA : F (a - 1) = 0 := hZero _ (fun ht => by linarith [ht.1])
  have hB : F (b + 1) = 0 := hZero _ (fun ht => by linarith [ht.2])
  rw [hA, hB, smul_zero, smul_zero, sub_self, zero_sub,
    interval_reads_whole a b hab F₁ hZero₁ ψ,
    interval_reads_whole a b hab F hZero (deriv ψ)] at h
  simpa only [Complex.real_smul, mul_comm] using h

private theorem product_memLp_of_bounded_time_support {X A : Type*} [MeasurableSpace X]
    [NormedAddCommGroup A] (μ : Measure X) [IsFiniteMeasure μ]
    (a b C : ℝ) (hC : 0 ≤ C) (f : X × ℝ → A) (hf : StronglyMeasurable f)
    (hBound : ∀ x t, ‖f (x,t)‖ ≤ C) (hZero : ∀ x t, t ∉ Icc a b → f (x,t) = 0) :
    MemLp f 2 (μ.prod (volume : Measure ℝ)) := by
  let S : Set (X × ℝ) := Set.univ ×ˢ Icc a b
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  have hFinite : (μ.prod (volume : Measure ℝ)) S ≠ (⊤ : ℝ≥0∞) := by
    change (μ.prod (volume : Measure ℝ)) (Set.univ ×ˢ Icc a b) ≠ (⊤ : ℝ≥0∞)
    rw [Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_ne_top (measure_ne_top μ _) ENNReal.ofReal_ne_top
  have hMem : MemLp (S.indicator fun _ => C) 2 (μ.prod (volume : Measure ℝ)) :=
    memLp_indicator_const 2 hS C (Or.inr hFinite)
  apply hMem.of_le hf.aestronglyMeasurable
  exact Eventually.of_forall fun (p : X × ℝ) => by
    by_cases h : p.2 ∈ Icc a b
    · have hp : p ∈ S := ⟨mem_univ _, h⟩
      rw [indicator_of_mem hp, Real.norm_of_nonneg hC]
      exact hBound p.1 p.2
    · rw [show f p = 0 from hZero p.1 p.2 h]
      simpa only [norm_zero] using norm_nonneg ((S.indicator fun _ => C) p)


private theorem actual_angular_color
    {X A : Type*} [MeasurableSpace X] [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    (μ : Measure X) [IsFiniteMeasure μ]
    (a b C : ℝ) (hC : 0 ≤ C) (f : Fin 3 → X × ℝ → A)
    (hMeas : ∀ j, StronglyMeasurable (f j))
    (hD : ∀ (j : Fin 2) (y : X) (t : ℝ),
      HasDerivAt (fun s => f j.castSucc (y,s)) (f j.succ (y,t)) t)
    (hCont₂ : ∀ y, Continuous (fun t => f 2 (y,t)))
    (hBound : ∀ j y t, ‖f j (y,t)‖ ≤ C)
    (hZero₀ : ∀ y t, t ∉ Icc a b → f 0 (y,t) = 0) :
    ∃ u : Fin 3 → ℝ → Lp A 2 μ,
      (∀ j t, (fun y => u j t y) =ᵐ[μ] fun y => f j (y,t)) ∧
      (∀ j, Continuous (u j)) ∧
      (∀ (j : Fin 2) (t : ℝ), HasDerivAt (u j.castSucc) (u j.succ t) t) ∧
      (∀ j t, t ∉ Icc a b → u j t = 0) ∧
      (∀ j, MemLp (f j) 2 (μ.prod (volume : Measure ℝ))) := by
  have hMem (j : Fin 3) (t : ℝ) : MemLp (fun y : X => f j (y,t)) 2 μ :=
    MemLp.of_bound ((hMeas j).comp_measurable measurable_prodMk_right).aestronglyMeasurable
      C (Eventually.of_forall fun y => hBound j y t)
  let u (j : Fin 3) (t : ℝ) : Lp A 2 μ := (hMem j t).toLp (fun y => f j (y,t))
  have hRead (j : Fin 3) (t : ℝ) : (fun y => u j t y) =ᵐ[μ] fun y => f j (y,t) :=
    (hMem j t).coeFn_toLp
  have hColorCont (j : Fin 3) (y : X) : Continuous (fun t => f j (y,t)) := by
    fin_cases j
    · exact continuous_iff_continuousAt.2 fun t => (hD 0 y t).continuousAt
    · exact continuous_iff_continuousAt.2 fun t => (hD 1 y t).continuousAt
    · exact hCont₂ y
  have hZero₁ (y : X) (t : ℝ) (ht : t ∉ Icc a b) : f 1 (y,t) = 0 :=
    derivative_zero_off_closed_interval a b (hD 0 y) (hZero₀ y) t ht
  have hZero₂ (y : X) (t : ℝ) (ht : t ∉ Icc a b) : f 2 (y,t) = 0 :=
    derivative_zero_off_closed_interval a b (hD 1 y) (hZero₁ y) t ht
  have hZero (j : Fin 3) (y : X) (t : ℝ) (ht : t ∉ Icc a b) : f j (y,t) = 0 := by
    fin_cases j
    · exact hZero₀ y t ht
    · exact hZero₁ y t ht
    · exact hZero₂ y t ht
  refine ⟨u, hRead, ?_, ?_, ?_, ?_⟩
  · intro j
    exact continuous_angular_slice μ (fun y t => f j (y,t)) (u j) (hRead j) C
      (hBound j) (hColorCont j)
  · intro j t
    exact angular_slice_hasDerivative μ (fun y r => f j.castSucc (y,r))
      (fun y r => f j.succ (y,r)) (u j.castSucc) (u j.succ) (hRead j.castSucc)
      (hRead j.succ) C hC (hBound j.succ) (hD j) t
  · intro j t ht
    apply Lp.ext
    filter_upwards [hRead j t, Lp.coeFn_zero A 2 μ] with y hy hzero
    rw [hy, hzero, hZero j y t ht, Pi.zero_apply]
  · intro j
    exact product_memLp_of_bounded_time_support μ a b C hC (f j) (hMeas j)
      (hBound j) (hZero j)

private def colorPair {A : Type*} [Inner ℝ A] (x₀ x₁ y₀ y₁ : A) : ℂ :=
  ((inner ℝ x₀ y₀ + inner ℝ x₁ y₁ : ℝ) : ℂ) +
      Complex.I * ((inner ℝ x₀ y₁ - inner ℝ x₁ y₀ : ℝ) : ℂ)

private theorem exact_complex_color_pair
    {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : V ≃ₗᵢ[ℝ] WithLp 2 (E × E))
    (hI : ∀ v, r ((Complex.I : ℂ) • v) = WithLp.toLp 2 (-(r v).snd, (r v).fst))
    (v w : V) :
    inner ℂ v w = colorPair (r v).fst (r v).snd (r w).fst (r w).snd := by
  have hRe (x y : V) : (inner ℂ x y).re =
      inner ℝ (r x).fst (r y).fst + inner ℝ (r x).snd (r y).snd := by
    have hNorm := congrArg (fun a : ℝ => a ^ 2) (r.norm_map (x + y))
    rw [map_add, norm_add_sq_real, (norm_add_sq (𝕜 := ℂ) x y), r.norm_map, r.norm_map,
      WithLp.prod_inner_apply] at hNorm
    change ‖x‖ ^ 2 + 2 * (inner ℝ (r x).fst (r y).fst +
      inner ℝ (r x).snd (r y).snd) + ‖y‖ ^ 2 =
      ‖x‖ ^ 2 + 2 * (inner ℂ x y).re + ‖y‖ ^ 2 at hNorm
    linarith only [hNorm]
  have hIm := hRe ((Complex.I : ℂ) • v) w
  rw [hI v] at hIm
  change (inner ℂ ((Complex.I : ℂ) • v) w).re =
    inner ℝ (-(r v).snd) (r w).fst + inner ℝ (r v).fst (r w).snd at hIm
  rw [inner_smul_left, inner_neg_left] at hIm
  have him : (inner ℂ v w).im =
      inner ℝ (r v).fst (r w).snd - inner ℝ (r v).snd (r w).fst := by
    simpa [Complex.mul_re, sub_eq_add_neg, add_comm] using hIm
  apply Complex.ext
  · simpa [colorPair, Complex.mul_re] using hRe v w
  · simpa [colorPair, Complex.mul_im] using him

private theorem integrable_real_L2_pair
    {X A : Type*} [MeasurableSpace X] [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {μ : Measure X} (g f : X → A) (hg : MemLp g 2 μ) (hf : MemLp f 2 μ) :
    Integrable (fun x => inner ℝ (g x) (f x)) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hg.toLp g) (hf.toLp f)).congr
  filter_upwards [hg.coeFn_toLp, hf.coeFn_toLp] with x hx hy
  rw [hx, hy]

private theorem integrable_color_pair
    {X A : Type*} [MeasurableSpace X] [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {μ : Measure X} (g₀ g₁ f₀ f₁ : X → A)
    (hg₀ : MemLp g₀ 2 μ) (hg₁ : MemLp g₁ 2 μ) (hf₀ : MemLp f₀ 2 μ) (hf₁ : MemLp f₁ 2 μ) :
    Integrable (fun x => colorPair (g₀ x) (g₁ x) (f₀ x) (f₁ x)) μ := by
  have h00 := integrable_real_L2_pair g₀ f₀ hg₀ hf₀
  have h11 := integrable_real_L2_pair g₁ f₁ hg₁ hf₁
  have h01 := integrable_real_L2_pair g₀ f₁ hg₀ hf₁
  have h10 := integrable_real_L2_pair g₁ f₀ hg₁ hf₀
  exact (h00.add h11).ofReal.add ((h01.sub h10).ofReal.const_mul Complex.I)

private theorem angular_complex_integral
    {X A V : Type*} [MeasurableSpace X] [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
    (μ : Measure X) (r : V ≃ₗᵢ[ℝ] WithLp 2 (Lp A 2 μ × Lp A 2 μ))
    (hI : ∀ v, r ((Complex.I : ℂ) • v) = WithLp.toLp 2 (-(r v).snd, (r v).fst))
    (v w : V) :
    inner ℂ v w = ∫ y, colorPair ((r v).fst y) ((r v).snd y) ((r w).fst y) ((r w).snd y) ∂μ := by
  rw [exact_complex_color_pair r hI]
  let x₀ := (r v).fst
  let x₁ := (r v).snd
  let y₀ := (r w).fst
  let y₁ := (r w).snd
  change colorPair x₀ x₁ y₀ y₁ = ∫ y, colorPair (x₀ y) (x₁ y) (y₀ y) (y₁ y) ∂μ
  let reF := fun y => inner ℝ (x₀ y) (y₀ y) + inner ℝ (x₁ y) (y₁ y)
  let imF := fun y => inner ℝ (x₀ y) (y₁ y) - inner ℝ (x₁ y) (y₀ y)
  have h00 := L2.integrable_inner (𝕜 := ℝ) x₀ y₀
  have h11 := L2.integrable_inner (𝕜 := ℝ) x₁ y₁
  have h01 := L2.integrable_inner (𝕜 := ℝ) x₀ y₁
  have h10 := L2.integrable_inner (𝕜 := ℝ) x₁ y₀
  have hr : Integrable reF μ := h00.add h11
  have hi : Integrable imF μ := h01.sub h10
  calc
    colorPair x₀ x₁ y₀ y₁ =
        (((∫ y, reF y ∂μ) : ℝ) : ℂ) + Complex.I * (((∫ y, imF y ∂μ) : ℝ) : ℂ) := by
      unfold colorPair reF imF
      rw [integral_add h00 h11, integral_sub h01 h10]
      simp only [L2.inner_def]
    _ = (∫ y, (reF y : ℂ) ∂μ) + (∫ y, Complex.I * (imF y : ℂ) ∂μ) := by
      rw [integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]
    _ = _ := (integral_add hr.ofReal (hi.ofReal.const_mul Complex.I)).symm

run_cmd recordBoundary "ORIGINAL_COMPLEX_ROTATION_SIGN_AND_EXACT_ANGULAR_PAIR"


set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_physical_color_pair_time_tests_are_in_the_actual_spectral_Hilbert_space : literalOriginalJudgment := by
  classical
  intro K e ν hν Kb B μ dt A EndR V L paired readScalar hRot a b C _ha hab hC f₀ f₁
    hMeas hDeriv hLast hBound hZero
  letI : IsFiniteMeasure μ :=
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure_isFinite Kb hν
  obtain ⟨u₀, hRead₀, hc₀, hD₀, hz₀, hp₀⟩ :=
    actual_angular_color μ a b C hC f₀ (fun j => (hMeas j).1)
      (fun j y t => (hDeriv j y t).1) (fun y => (hLast y).1)
      (fun j y t => (hBound j y t).1) (fun y t ht => (hZero y t ht).1)
  obtain ⟨u₁, hRead₁, hc₁, hD₁, hz₁, hp₁⟩ :=
    actual_angular_color μ a b C hC f₁ (fun j => (hMeas j).2)
      (fun j y t => (hDeriv j y t).2) (fun y => (hLast y).2)
      (fun j y t => (hBound j y t).2) (fun y t ht => (hZero y t ht).2)
  run_tac liftM (recordBoundary "BOTH_EXACT_PHYSICAL_REAL_L2_COLOR_CURVES")
  let fromPair : (EndR × EndR) →L[ℝ] V :=
    readScalar.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ EndR EndR).symm.toContinuousLinearMap
  let u : Fin 3 → ℝ → V := fun j t => fromPair (u₀ j t,u₁ j t)
  have hDecode (j : Fin 3) (t : ℝ) :
      readScalar (u j t) = WithLp.toLp 2 (u₀ j t,u₁ j t) :=
    readScalar.apply_symm_apply _
  have hActual₀ (j : Fin 3) (t : ℝ) :
      (fun y : B => (readScalar (u j t)).fst y) =ᵐ[μ] fun y => f₀ j (y,t) := by
    rw [hDecode]
    exact hRead₀ j t
  have hActual₁ (j : Fin 3) (t : ℝ) :
      (fun y : B => (readScalar (u j t)).snd y) =ᵐ[μ] fun y => f₁ j (y,t) := by
    rw [hDecode]
    exact hRead₁ j t
  have hCont (j : Fin 3) : Continuous (u j) :=
    fromPair.continuous.comp ((hc₀ j).prodMk (hc₁ j))
  have hUJet (j : Fin 2) (t : ℝ) : HasDerivAt (u j.castSucc) (u j.succ t) t :=
    fromPair.hasFDerivAt.comp_hasDerivAt t ((hD₀ j t).prodMk (hD₁ j t))
  have hUZero (j : Fin 3) (t : ℝ) (ht : t ∉ Icc a b) : u j t = 0 := by
    change fromPair (u₀ j t, u₁ j t) = 0
    rw [hz₀ j t ht, hz₁ j t ht]
    exact fromPair.map_zero
  have hSupport (j : Fin 3) : tsupport (u j) ⊆ Icc a b := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra h
    exact ht (hUZero j t h)
  have hUMem (j : Fin 3) : MemLp (u j) 2 dt :=
    (hCont j).memLp_of_hasCompactSupport
      (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hSupport j))
  let z : Fin 3 → L := fun j => (hUMem j).toLp (u j)
  have hZ (j : Fin 3) : (fun t : ℝ => z j t) =ᵐ[dt] u j := (hUMem j).coeFn_toLp
  run_tac liftM (recordBoundary "SAME_READSCALAR_WITH_TWO_TIME_JETS_AND_SUPPORT")
  refine ⟨u,z,hActual₀,hActual₁,fun j => ⟨(hCont j).stronglyMeasurable,hUMem j,hZ j,hSupport j⟩,
    hUJet,?_,?_⟩
  · intro eb j k ψ hψ _hψSupp
    let read : V →L[ℝ] ℂ := (innerSL ℂ (eb k)).restrictScalars ℝ
    have hValue (v : V) : read v = eb.repr v k := by
      change (innerSL ℂ (eb k)) v = eb.repr v k
      rw [innerSL_apply_apply, HilbertBasis.repr_apply_apply]
    have hJet (t : ℝ) : HasDerivAt (fun s => read (u j.castSucc s)) (read (u j.succ t)) t :=
      read.hasFDerivAt.comp_hasDerivAt t (hUJet j t)
    have hEq := compact_time_ibp a b hab (fun t => read (u j.castSucc t))
      (fun t => read (u j.succ t)) hJet (read.continuous.comp (hCont j.succ))
      (fun t ht => by rw [hUZero j.castSucc t ht, map_zero])
      (fun t ht => by rw [hUZero j.succ t ht, map_zero]) hψ
    have hLeft : (∫ t : ℝ, eb.repr (z j.succ t) k * (ψ t : ℂ) ∂dt) =
        ∫ t : ℝ, read (u j.succ t) * (ψ t : ℂ) ∂dt := by
      apply integral_congr_ae
      filter_upwards [hZ j.succ] with t ht
      rw [ht, hValue]
    have hRight : (∫ t : ℝ, eb.repr (z j.castSucc t) k * ((deriv ψ t : ℝ) : ℂ) ∂dt) =
        ∫ t : ℝ, read (u j.castSucc t) * ((deriv ψ t : ℝ) : ℂ) ∂dt := by
      apply integral_congr_ae
      filter_upwards [hZ j.castSucc] with t ht
      rw [ht, hValue]
    rw [hLeft, hRight]
    exact hEq
  run_tac liftM (recordBoundary "SAME_SPECTRAL_BASIS_EXACT_MODAL_IBP")
  intro g₀ g₁ v hg₀ hg₁ hv j
  have hInt : Integrable (fun p : B × ℝ => paired (g₀ p) (g₁ p) (f₀ j p) (f₁ j p))
      (μ.prod dt) :=
    integrable_color_pair g₀ g₁ (f₀ j) (f₁ j) hg₀ hg₁ (hp₀ j) (hp₁ j)
  refine ⟨hInt, ?_⟩
  rw [integral_prod_symm _ hInt]
  apply integral_congr_ae
  filter_upwards [hv,hZ j] with t ht htZ
  rw [htZ, angular_complex_integral μ readScalar hRot]
  apply integral_congr_ae
  filter_upwards [ht.1,ht.2,hActual₀ j t,hActual₁ j t] with y hy₀ hy₁ hf₀ hf₁
  change colorPair ((readScalar (v t)).fst y) ((readScalar (v t)).snd y)
    ((readScalar (u j t)).fst y) ((readScalar (u j t)).snd y) =
      colorPair (g₀ (y,t)) (g₁ (y,t)) (f₀ j (y,t)) (f₁ j (y,t))
  rw [hy₀,hy₁,hf₀,hf₁]


run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_physical_color_pair_time_tests_are_in_the_actual_spectral_Hilbert_space

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalColorPairsGiveTimeTestsInTheSameSpectralHilbertSpace
