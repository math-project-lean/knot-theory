import KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCylinderTestsHaveTheirActualGraphAndGreenPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalInverseHasActualSmoothFiniteModeCutoffApproximants

noncomputable section
open Set Filter MeasureTheory KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013
open scoped ContDiff InnerProductSpace ENNReal BigOperators _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 320000
set_option maxHeartbeats 16000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDProductTimeTestsHaveTheirActualWeakHilbertJets

open _root_.Topology
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1231:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_12d894939046_B1231_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
∀ (K : Representative) (e : Bool) (ν : ℝ), 0 < ν →
  let B := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e);
  let μ := KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
    (ASDGeometry.endKnot (K := K) e) ν;
  let dt := (volume : Measure ℝ);
  ∀ (ι : Type) [Fintype ι],
    let A := EuclideanSpace ℂ ι;
    letI : NormedSpace ℝ A := NormedSpace.restrictScalars ℝ ℂ A;
    let V := Lp A 2 μ;
    letI : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V;
    let L := Lp V 2 dt;
    ∀ (a b C : ℝ), 1 < a → a ≤ b → 0 ≤ C →
    ∀ (f : Fin 4 → B × ℝ → A),
      (∀ j, StronglyMeasurable (f j)) →
      (∀ (j : Fin 3) (x : B) (t : ℝ),
        HasDerivAt (fun s : ℝ => f j.castSucc (x,s)) (f j.succ (x,t)) t) →
      (∀ j x t, ‖f j (x,t)‖ ≤ C) →
      (∀ x t, t ∉ Set.Icc a b → f 0 (x,t) = 0) →
      ∃ (u : Fin 3 → ℝ → V) (z : Fin 3 → L),
        (∀ (j : Fin 3) (t : ℝ),
          (fun x : B => u j t x) =ᵐ[μ] fun x => f j.castSucc (x,t)) ∧
        (∀ j, StronglyMeasurable (u j) ∧ MemLp (u j) 2 dt ∧
          (fun t : ℝ => z j t) =ᵐ[dt] u j) ∧
        (∀ j, tsupport (u j) ⊆ Set.Icc a b) ∧
        (∀ (j : Fin 2) (t : ℝ), HasDerivAt (u j.castSucc) (u j.succ t) t) ∧
        (∀ (basis : HilbertBasis ℕ ℂ V) (j : Fin 2) (k : ℕ) (ψ : ℝ → ℝ),
          ContDiff ℝ 1 ψ → HasCompactSupport ψ →
          (∫ t : ℝ, basis.repr (z j.succ t) k * (ψ t : ℂ) ∂dt) =
            -(∫ t : ℝ, basis.repr (z j.castSucc t) k * ((deriv ψ t : ℝ) : ℂ) ∂dt)) ∧
        ∀ (g : B × ℝ → A) (v : L),
          MemLp g 2 (μ.prod dt) →
          (∀ᵐ t ∂dt, (fun x : B => v t x) =ᵐ[μ] fun x => g (x,t)) →
          ∀ j : Fin 3,
            Integrable (fun p : B × ℝ => inner ℂ (g p) (f j.castSucc p)) (μ.prod dt) ∧
            (∫ t : ℝ, inner ℂ (v t) (z j t) ∂dt) =
              ∫ p : B × ℝ, inner ℂ (g p) (f j.castSucc p) ∂(μ.prod dt)


run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

private theorem uniform_time_difference {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f f₁ : ℝ → A) (C : ℝ) (hD : ∀ t, HasDerivAt f (f₁ t) t)
    (hBound : ∀ t, ‖f₁ t‖ ≤ C) (s t : ℝ) :
    ‖f s - f t‖ ≤ C * ‖s - t‖ :=
  Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r (_hr : r ∈ (Set.univ : Set ℝ)) => (hD r).hasDerivWithinAt)
    (fun r _ => hBound r) (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (mem_univ t) (mem_univ s)

private theorem uniform_time_remainder {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (f f₁ f₂ : ℝ → A) {C : ℝ} (hC : 0 ≤ C)
    (hD : ∀ t, HasDerivAt f (f₁ t) t) (hD₁ : ∀ t, HasDerivAt f₁ (f₂ t) t)
    (hBound : ∀ t, ‖f₂ t‖ ≤ C) (s t : ℝ) :
    ‖f s - f t - (s - t) • f₁ t‖ ≤ C * ‖s - t‖ ^ 2 := by
  let rem := fun r : ℝ => f r - f t - (r - t) • f₁ t
  have hr (r : ℝ) : HasDerivAt rem (f₁ r - f₁ t) r := by
    have hlin := ((hasDerivAt_id r).sub_const t).smul_const (f₁ t)
    simpa only [rem, id_eq, one_smul, Pi.sub_def] using ((hD r).sub_const (f t)).sub hlin
  have hLip (r : ℝ) (h : r ∈ uIcc t s) : ‖f₁ r - f₁ t‖ ≤ C * ‖s - t‖ := by
    have ht : ‖r - t‖ ≤ ‖s - t‖ := by
      simpa only [Real.norm_eq_abs] using abs_sub_left_of_mem_uIcc h
    exact (uniform_time_difference f₁ f₂ C hD₁ hBound r t).trans
      (mul_le_mul_of_nonneg_left ht hC)
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r (_hr : r ∈ uIcc t s) => (hr r).hasDerivWithinAt) hLip (convex_uIcc t s)
    left_mem_uIcc right_mem_uIcc
  have hz : rem t = 0 := by simp [rem]
  rw [hz, sub_zero] at hh
  simpa only [rem, pow_two, mul_assoc] using hh

private def angularMassFactor {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] : ℝ :=
  (measureUnivNNReal μ : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹

private theorem angularMassFactor_nonnegative {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] : 0 ≤ angularMassFactor μ :=
  Real.rpow_nonneg (by positivity) _

private theorem slice_continuous {X A : Type*} [MeasurableSpace X] [NormedAddCommGroup A]
    [NormedSpace ℝ A] (μ : Measure X) [IsFiniteMeasure μ]
    (f f₁ : X → ℝ → A) (u : ℝ → Lp A 2 μ)
    (hu : ∀ t, (fun x => u t x) =ᵐ[μ] fun x => f x t)
    {C : ℝ} (hC : 0 ≤ C) (hD : ∀ x t, HasDerivAt (f x) (f₁ x t) t)
    (hBound : ∀ x t, ‖f₁ x t‖ ≤ C) :
    Continuous u := by
  have hL : LipschitzWith ⟨angularMassFactor μ * C,
      mul_nonneg (angularMassFactor_nonnegative μ) hC⟩ u := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [dist_eq_norm, dist_eq_norm]
    have hPoint : ∀ᵐ x ∂μ, ‖(u s - u t) x‖ ≤ C * ‖s - t‖ := by
      filter_upwards [Lp.coeFn_sub (u s) (u t), hu s, hu t] with x hx hs ht
      rw [hx, Pi.sub_apply, hs, ht]
      exact uniform_time_difference (f x) (f₁ x) C (hD x) (hBound x) s t
    have hh := Lp.norm_le_of_ae_bound (mul_nonneg hC (norm_nonneg (s - t))) hPoint
    change ‖u s - u t‖ ≤ (angularMassFactor μ * C) * ‖s - t‖
    rw [mul_assoc]
    exact hh
  exact hL.continuous

set_option linter.style.haveILetI false in
private theorem slice_hasDerivative {X A : Type*} [MeasurableSpace X] [NormedAddCommGroup A]
    [NormedSpace ℂ A] (μ : Measure X) [IsFiniteMeasure μ] (f f₁ f₂ : X → ℝ → A)
    (u v : ℝ → Lp A 2 μ)
    (hu : ∀ t, (fun x => u t x) =ᵐ[μ] fun x => f x t)
    (hv : ∀ t, (fun x => v t x) =ᵐ[μ] fun x => f₁ x t)
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ x t, ‖f₂ x t‖ ≤ C) :
    letI : NormedSpace ℝ A := NormedSpace.restrictScalars ℝ ℂ A
    letI : NormedSpace ℝ (Lp A 2 μ) := NormedSpace.restrictScalars ℝ ℂ (Lp A 2 μ)
    (∀ x t, HasDerivAt (f x) (f₁ x t) t) →
    (∀ x t, HasDerivAt (f₁ x) (f₂ x t) t) →
    ∀ t, HasDerivAt u (v t) t := by
  letI : NormedSpace ℝ A := NormedSpace.restrictScalars ℝ ℂ A
  letI : NormedSpace ℝ (Lp A 2 μ) := NormedSpace.restrictScalars ℝ ℂ (Lp A 2 μ)
  intro hD hD₁ t
  apply HasDerivAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hScale : Continuous (fun s : ℝ => (angularMassFactor μ * C) * ‖s - t‖) :=
    continuous_const.mul ((continuous_id.sub continuous_const).norm)
  have hSmall : ∀ᶠ s in 𝓝 t, (angularMassFactor μ * C) * ‖s - t‖ < c := by
    have hz : (angularMassFactor μ * C) * ‖t - t‖ < c := by simpa using hc
    exact hScale.continuousAt (gt_mem_nhds hz)
  filter_upwards [hSmall] with s hs
  let w := u s - u t - ((s - t : ℝ) : ℂ) • v t
  change ‖w‖ ≤ c * ‖s - t‖
  have hPoint : ∀ᵐ x ∂μ, ‖w x‖ ≤ C * ‖s - t‖ ^ 2 := by
    filter_upwards [Lp.coeFn_sub (u s - u t) (((s - t : ℝ) : ℂ) • v t),
      Lp.coeFn_sub (u s) (u t), Lp.coeFn_smul ((s - t : ℝ) : ℂ) (v t), hu s, hu t, hv t]
      with x hx hsub hsmul hfs hft hgt
    change ‖w x‖ ≤ _
    rw [show w x = (u s - u t) x - (((s - t : ℝ) : ℂ) • v t) x from hx,
      hsub, hsmul, Pi.sub_apply, Pi.smul_apply, hfs, hft, hgt]
    exact uniform_time_remainder (f x) (f₁ x) (f₂ x) hC
      (hD x) (hD₁ x) (hBound x) s t
  have hNorm : ‖w‖ ≤ angularMassFactor μ * (C * ‖s - t‖ ^ 2) :=
    Lp.norm_le_of_ae_bound (mul_nonneg hC (sq_nonneg _)) hPoint
  calc
    ‖w‖ ≤ angularMassFactor μ * (C * ‖s - t‖ ^ 2) := hNorm
    _ = ((angularMassFactor μ * C) * ‖s - t‖) * ‖s - t‖ := by ring
    _ ≤ c * ‖s - t‖ := mul_le_mul_of_nonneg_right hs.le (norm_nonneg _)

run_cmd recordBoundary "UNIFORM_POINTWISE_ESTIMATES_AND_ACTUAL_ANGULAR_L2_DIFFERENTIATION"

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

private theorem product_L2_pair_integrable {X A : Type*} [MeasurableSpace X]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] (μ : Measure X)
    (g f : X × ℝ → A) (hg : MemLp g 2 (μ.prod (volume : Measure ℝ)))
    (hf : MemLp f 2 (μ.prod (volume : Measure ℝ))) :
    Integrable (fun p : X × ℝ => inner ℂ (g p) (f p)) (μ.prod (volume : Measure ℝ)) := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hg.toLp g) (hf.toLp f)).congr
  filter_upwards [hg.coeFn_toLp, hf.coeFn_toLp] with p hp hq
  rw [hp, hq]

run_cmd recordBoundary "ACTUAL_FULL_TIME_INTEGRATION_BY_PARTS_AND_PRODUCT_PAIR_INTEGRABILITY"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem actual_physical_product_tests_supply_their_literal_time_weak_graph : literalOriginalJudgment := by
  classical
  intro K e ν hν B μ dt ι _ A
  letI : NormedSpace ℝ A := NormedSpace.restrictScalars ℝ ℂ A
  intro V
  letI : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  intro L a b C _ha hab hC f hMeas hDeriv hBound hZero0
  letI : IsFiniteMeasure μ :=
    patchedConeMeasure_isFinite (ASDGeometry.endKnot (K := K) e) hν
  have hSliceMem (j : Fin 3) (t : ℝ) : MemLp (fun x : B => f j.castSucc (x,t)) 2 μ :=
    MemLp.of_bound ((hMeas j.castSucc).comp_measurable measurable_prodMk_right).aestronglyMeasurable
      C (Eventually.of_forall fun x => hBound j.castSucc x t)
  let u (j : Fin 3) (t : ℝ) : V :=
    (hSliceMem j t).toLp (fun x : B => f j.castSucc (x,t))
  have hRead (j : Fin 3) (t : ℝ) :
      (fun x : B => u j t x) =ᵐ[μ] fun x => f j.castSucc (x,t) := (hSliceMem j t).coeFn_toLp
  run_tac liftM (recordBoundary "ACTUAL_FINITE_PATCHED_ANGULAR_SLICES")
  have hCont (j : Fin 3) : Continuous (u j) :=
    slice_continuous μ (fun x t => f j.castSucc (x,t)) (fun x t => f j.succ (x,t))
      (u j) (hRead j) hC (hDeriv j) (hBound j.succ)
  have hUDeriv (j : Fin 2) (t : ℝ) : HasDerivAt (u j.castSucc) (u j.succ t) t :=
    slice_hasDerivative μ (fun x r => f j.castSucc.castSucc (x,r))
      (fun x r => f j.succ.castSucc (x,r)) (fun x r => f j.succ.succ (x,r))
      (u j.castSucc) (u j.succ) (hRead j.castSucc) (hRead j.succ)
      hC (hBound j.succ.succ) (hDeriv j.castSucc) (hDeriv j.succ) t
  have hZero1 (x : B) (t : ℝ) (ht : t ∉ Icc a b) : f 1 (x,t) = 0 :=
    derivative_zero_off_closed_interval a b (hDeriv 0 x) (hZero0 x) t ht
  have hZero2 (x : B) (t : ℝ) (ht : t ∉ Icc a b) : f 2 (x,t) = 0 :=
    derivative_zero_off_closed_interval a b (hDeriv 1 x) (hZero1 x) t ht
  have hZero (j : Fin 3) (x : B) (t : ℝ) (ht : t ∉ Icc a b) : f j.castSucc (x,t) = 0 := by
    fin_cases j
    · exact hZero0 x t ht
    · exact hZero1 x t ht
    · exact hZero2 x t ht
  have hUZero (j : Fin 3) (t : ℝ) (ht : t ∉ Icc a b) : u j t = 0 := by
    apply Lp.ext
    filter_upwards [hRead j t, Lp.coeFn_zero A 2 μ] with x hx hx0
    rw [hx, hx0]
    exact hZero j x t ht
  have hSupport (j : Fin 3) : tsupport (u j) ⊆ Icc a b := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra h
    exact ht (hUZero j t h)
  have hCompact (j : Fin 3) : HasCompactSupport (u j) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hSupport j)
  have hUMem (j : Fin 3) : MemLp (u j) 2 dt :=
    (hCont j).memLp_of_hasCompactSupport (hCompact j)
  let z (j : Fin 3) : L := (hUMem j).toLp (u j)
  have hZ (j : Fin 3) : (fun t : ℝ => z j t) =ᵐ[dt] u j := (hUMem j).coeFn_toLp
  run_tac liftM (recordBoundary "ACTUAL_TIME_DERIVATIVES_AND_COMPACT_TIME_L2_VALUES")
  refine ⟨u, z, hRead, fun j => ⟨(hCont j).stronglyMeasurable, hUMem j, hZ j⟩,
    hSupport, hUDeriv, ?_, ?_⟩
  · intro basis j k ψ hψ _hψSupp
    let read : V →L[ℝ] ℂ := (innerSL ℂ (basis k)).restrictScalars ℝ
    have hValue (w : V) : read w = basis.repr w k := by
      change (innerSL ℂ (basis k)) w = basis.repr w k
      rw [innerSL_apply_apply, HilbertBasis.repr_apply_apply]
    have hJet (t : ℝ) : HasDerivAt (fun s => read (u j.castSucc s)) (read (u j.succ t)) t :=
      read.hasFDerivAt.comp_hasDerivAt t (hUDeriv j t)
    have hEq := compact_time_ibp a b hab (fun t => read (u j.castSucc t))
      (fun t => read (u j.succ t)) hJet (read.continuous.comp (hCont j.succ))
      (fun t ht => by rw [hUZero j.castSucc t ht, map_zero])
      (fun t ht => by rw [hUZero j.succ t ht, map_zero]) hψ
    have hLeft : (∫ t : ℝ, basis.repr (z j.succ t) k * (ψ t : ℂ) ∂dt) =
        ∫ t : ℝ, read (u j.succ t) * (ψ t : ℂ) ∂dt := by
      apply integral_congr_ae
      filter_upwards [hZ j.succ] with t ht
      rw [ht, hValue]
    have hRight : (∫ t : ℝ, basis.repr (z j.castSucc t) k * ((deriv ψ t : ℝ) : ℂ) ∂dt) =
        ∫ t : ℝ, read (u j.castSucc t) * ((deriv ψ t : ℝ) : ℂ) ∂dt := by
      apply integral_congr_ae
      filter_upwards [hZ j.castSucc] with t ht
      rw [ht, hValue]
    rw [hLeft, hRight]
    exact hEq
  · intro g v hg hv j
    have hfMem : MemLp (f j.castSucc) 2 (μ.prod dt) :=
      product_memLp_of_bounded_time_support μ a b C hC (f j.castSucc) (hMeas j.castSucc)
        (hBound j.castSucc) (hZero j)
    have hInt := product_L2_pair_integrable μ g (f j.castSucc) hg hfMem
    refine ⟨hInt, ?_⟩
    rw [integral_prod_symm _ hInt]
    apply integral_congr_ae
    filter_upwards [hv, hZ j] with t ht htZ
    rw [htZ, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ht, hRead j t] with x hx hxj
    rw [hx, hxj]

run_cmd recordBoundary "SOURCE_EOF"
#print axioms actual_physical_product_tests_supply_their_literal_time_weak_graph

end KnotHolonomy.ProofExecution20261113.OriginalASDProductTimeTestsHaveTheirActualWeakHilbertJets
