import KnotHolonomy.ProofExecution20261113.S4NativeGaussianInitialMass
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

noncomputable section
open MeasureTheory Set Filter Function KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped Topology InnerProductSpace NNReal ENNReal Interval
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4SameSpectralDuhamelAndKernelUniqueness

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B670:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_338609d50926_B670_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B670" then
    IO.FS.withFile "B670_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

theorem actual_spectral_multiplier_gives_the_exact_inhomogeneous_duhamel_formula :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (ι : Type v) (b : HilbertBasis ι ℂ H) (ev : ι → ℝ)
      (T : ℝ≥0 → H →L[ℂ] H),
      (∀ a : ℝ≥0, ‖T a‖ ≤ 1) →
      (∀ x : H, Continuous (fun a : ℝ≥0 => T a x)) →
      (∀ (a : ℝ≥0) (x : H) (i : ι), b.repr (T a x) i =
        (Real.exp (-(a : ℝ) * (ev i) ^ 2) : ℂ) * b.repr x i) →
      ∀ (u r : ℝ → H) (u₀ : H),
      ContinuousOn u (Icc (0 : ℝ) 1) → ContinuousOn r (Icc (0 : ℝ) 1) →
      u 0 = u₀ →
      (∀ (t : ℝ), 0 < t → t < 1 → ∀ i : ι,
        HasDerivAt (fun s : ℝ => b.repr (u s) i)
          (b.repr (r t) i - (ev i : ℂ) ^ 2 * b.repr (u t) i) t) →
      ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
        IntervalIntegrable (fun s : ℝ => T (Real.toNNReal (t - s)) (r s)) volume 0 t ∧
        u t = T (Real.toNNReal t) u₀ + ∫ s in (0 : ℝ)..t, T (Real.toNNReal (t - s)) (r s) := by
  intro H _ _ _ ι b ev T hbound hstrong hmult u r u₀ hu hr hzero hderiv t ht ht1
  let flow : ℝ → H := fun s => T (Real.toNNReal (t - s)) (r s)
  have hsubset : Icc 0 t ⊆ Icc 0 1 := fun _ hs => ⟨hs.1, hs.2.trans ht1⟩
  have htime : Continuous (fun s : ℝ => Real.toNNReal (t - s)) :=
    continuous_real_toNNReal.comp (continuous_const.sub continuous_id)
  have hflow : ContinuousOn flow (Icc 0 t) := by
    rw [Metric.continuousOn_iff]
    intro s₀ hs₀ ε hε
    obtain ⟨δ₁, hδ₁, h₁⟩ :=
      Metric.continuousOn_iff.mp (hr.mono hsubset) s₀ hs₀ (ε / 2) (by positivity)
    have hfixed : Continuous (fun s : ℝ => T (Real.toNNReal (t - s)) (r s₀)) :=
      (hstrong (r s₀)).comp htime
    obtain ⟨δ₂, hδ₂, h₂⟩ :=
      Metric.continuous_iff.mp hfixed s₀ (ε / 2) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hdist => ?_⟩
    have hd₁ := h₁ s hs (hdist.trans_le (min_le_left _ _))
    have hd₂ := h₂ s (hdist.trans_le (min_le_right _ _))
    have hop : dist (T (Real.toNNReal (t - s)) (r s))
        (T (Real.toNNReal (t - s)) (r s₀)) ≤ dist (r s) (r s₀) := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      calc
        _ ≤ ‖T (Real.toNNReal (t - s))‖ * ‖r s - r s₀‖ := (T _).le_opNorm _
        _ ≤ ‖r s - r s₀‖ := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (hbound (Real.toNNReal (t - s))) (norm_nonneg _)
    change dist (T (Real.toNNReal (t - s)) (r s))
      (T (Real.toNNReal (t - s₀)) (r s₀)) < ε
    have htri := dist_triangle (T (Real.toNNReal (t - s)) (r s))
      (T (Real.toNNReal (t - s)) (r s₀)) (T (Real.toNNReal (t - s₀)) (r s₀))
    calc
      _ ≤ _ := htri
      _ ≤ dist (r s) (r s₀) + dist (T (Real.toNNReal (t - s)) (r s₀))
          (T (Real.toNNReal (t - s₀)) (r s₀)) := add_le_add hop le_rfl
      _ < ε := by linarith only [hd₁, hd₂]
  have hint : IntervalIntegrable flow volume 0 t :=
    hflow.intervalIntegrable_of_Icc ht
  refine ⟨hint, b.repr.injective (lp.ext (funext fun i => ?_))⟩
  let coordinate : H →L[ℂ] ℂ :=
    (lp.evalCLM ℂ (fun _ : ι => ℂ) 2 i).comp
      b.repr.toLinearIsometry.toContinuousLinearMap
  change coordinate (u t) = coordinate (T (Real.toNNReal t) u₀ + ∫ s in (0 : ℝ)..t, flow s)
  rw [map_add, ← coordinate.intervalIntegral_comp_comm hint]
  let phase : ℝ → ℂ := fun s => (Real.exp ((s - t) * (ev i) ^ 2) : ℂ)
  have hphase : Continuous phase :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      ((continuous_id.sub continuous_const).mul continuous_const))
  have hweighted : ContinuousOn (fun s => phase s * coordinate (u s)) (Icc 0 t) :=
    hphase.continuousOn.mul (coordinate.continuous.comp_continuousOn (hu.mono hsubset))
  have hflowCoordinate (s : ℝ) (hs : s ≤ t) : coordinate (flow s) = phase s * coordinate (r s) := by
    change b.repr (T (Real.toNNReal (t - s)) (r s)) i =
      (Real.exp ((s - t) * (ev i) ^ 2) : ℂ) * b.repr (r s) i
    rw [hmult, Real.coe_toNNReal _ (sub_nonneg.mpr hs), neg_sub]
  have hweightedDeriv (s : ℝ) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (fun x => phase x * coordinate (u x)) (coordinate (flow s)) s := by
    have hp : HasDerivAt phase (phase s * (ev i : ℂ) ^ 2) s := by
      have hpow : ((↑((ev i) ^ 2)) : ℂ) = (ev i : ℂ) ^ 2 :=
        RCLike.ofReal_pow (K := ℂ) (ev i) 2
      rw [← hpow]
      simpa only [phase, Function.comp_apply, one_mul, Complex.ofReal_mul] using
        (((Real.hasDerivAt_exp ((s - t) * (ev i) ^ 2)).comp s
          (((hasDerivAt_id' s).sub_const t).mul_const ((ev i) ^ 2))).ofReal_comp)
    have hdu : HasDerivAt (fun x => coordinate (u x))
        (coordinate (r s) - (ev i : ℂ) ^ 2 * coordinate (u s)) s :=
      hderiv s hs.1 (hs.2.trans_le ht1) i
    rw [hflowCoordinate s hs.2.le]
    convert hp.mul hdu using 1
    ring
  have hcalc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hweighted
    hweightedDeriv ((coordinate.continuous.comp_continuousOn hflow).intervalIntegrable_of_Icc ht)
  have hphaseStart : phase 0 * coordinate (u 0) = coordinate (T (Real.toNNReal t) u₀) := by
    change (Real.exp (((0 : ℝ) - t) * (ev i) ^ 2) : ℂ) * b.repr (u 0) i =
      b.repr (T (Real.toNNReal t) u₀) i
    rw [hzero, hmult, Real.coe_toNNReal _ ht, zero_sub]
  have hphaseEnd : phase t * coordinate (u t) = coordinate (u t) := by
    simp [phase]
  rw [hphaseStart, hphaseEnd] at hcalc
  rw [hcalc]
  abel

run_cmd recordBoundary "SAME_SPECTRAL_DUHAMEL_READY"

private theorem projectedContinuousKernelUnique
    {X F : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (P : X → F →L[ℂ] F) (K L : X × X → F →L[ℂ] F)
    (hK : Continuous K) (hL : Continuous L)
    (hP : ∀ x, (P x).adjoint = P x ∧ (P x).comp (P x) = P x)
    (hproj : ∀ x y, (P x).comp ((K (x,y)).comp (P y)) = K (x,y) ∧
      (P x).comp ((L (x,y)).comp (P y)) = L (x,y))
    (haction : ∀ f : ContinuousMap X F, (∀ x, P x (f x) = f x) →
      ∃ g h : ContinuousMap X F,
        (∀ x, g x = ∫ y, K (x,y) (f y) ∂μ) ∧
        (∀ x, h x = ∫ y, L (x,y) (f y) ∂μ) ∧
        ContinuousMap.toLp 2 μ ℂ g = ContinuousMap.toLp 2 μ ℂ h) :
    K = L := by
  have rightFactors (x y : X) (B : F →L[ℂ] F)
      (hB : (P x).comp (B.comp (P y)) = B) : B.comp (P y) = B := by
    calc
      B.comp (P y) = ((P x).comp (B.comp (P y))).comp (P y) :=
        congrArg (fun C : F →L[ℂ] F => C.comp (P y)) hB.symm
      _ = (P x).comp (B.comp ((P y).comp (P y))) := by
        ext v
        rfl
      _ = B := by rw [(hP y).2, hB]
  funext xy
  rcases xy with ⟨x, y⟩
  let A : X → F →L[ℂ] F := fun z => K (x,z) - L (x,z)
  have hA : Continuous A :=
    (hK.comp (continuous_const.prodMk continuous_id)).sub
      (hL.comp (continuous_const.prodMk continuous_id))
  have hAr (z : X) : (A z).comp (P z) = A z := by
    change (K (x,z) - L (x,z)).comp (P z) = K (x,z) - L (x,z)
    rw [ContinuousLinearMap.sub_comp, rightFactors x z _ (hproj x z).1,
      rightFactors x z _ (hproj x z).2]
  have hAa (z : X) : (P z).comp (A z).adjoint = (A z).adjoint := by
    have h := congrArg ContinuousLinearMap.adjoint (hAr z)
    simpa only [ContinuousLinearMap.adjoint_comp, (hP z).1] using h
  have hj (v : F) : (A y).adjoint v = 0 := by
    let f : ContinuousMap X F :=
      ⟨fun z => (A z).adjoint v,
        (ContinuousLinearMap.adjoint.continuous.comp hA).clm_apply continuous_const⟩
    have hf (z : X) : P z (f z) = f z :=
      congrArg (fun B : F →L[ℂ] F => B v) (hAa z)
    obtain ⟨g, h, hg, hh, hgh⟩ := haction f hf
    have heq : g = h := (ContinuousMap.toLp_inj μ).mp hgh
    have hKfCont : Continuous (fun z => K (x,z) (f z)) :=
      (hK.comp (continuous_const.prodMk continuous_id)).clm_apply f.continuous
    have hKf : Integrable (fun z => K (x,z) (f z)) μ :=
      hKfCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hLfCont : Continuous (fun z => L (x,z) (f z)) :=
      (hL.comp (continuous_const.prodMk continuous_id)).clm_apply f.continuous
    have hLf : Integrable (fun z => L (x,z) (f z)) μ :=
      hLfCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hAf : Integrable (fun z => A z (f z)) μ :=
      (hA.clm_apply f.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hAzero : (∫ z, A z (f z) ∂μ) = 0 := by
      change (∫ z, K (x,z) (f z) - L (x,z) (f z) ∂μ) = 0
      rw [integral_sub hKf hLf, ← hg x, ← hh x, heq, sub_self]
    let scalar : F →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ v).restrictScalars ℝ)
    have hnorm (z : X) : scalar (A z (f z)) = ‖f z‖ ^ 2 := by
      change (⟪v, A z (f z)⟫_ℂ).re = ‖f z‖ ^ 2
      rw [← (A z).adjoint_inner_left (f z) v]
      change (⟪f z, f z⟫_ℂ).re = ‖f z‖ ^ 2
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    have hnormCont : Continuous (fun z => ‖f z‖ ^ 2) := f.continuous.norm.pow _
    have hnormInt : Integrable (fun z => ‖f z‖ ^ 2) μ :=
      hnormCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hnormZero : (∫ z, ‖f z‖ ^ 2 ∂μ) = 0 := by
      simp_rw [← hnorm]
      rw [scalar.integral_comp_comm hAf, hAzero, map_zero]
    have hae : (fun z => ‖f z‖ ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg ‖f z‖) hnormInt).mp hnormZero
    have hp := congrFun (Measure.eq_of_ae_eq hae hnormCont continuous_const) y
    change ‖f y‖ ^ 2 = 0 at hp
    change f y = 0
    exact norm_eq_zero.mp (by nlinarith)
  have hAdjZero : (A y).adjoint = 0 := ContinuousLinearMap.ext (by simpa only
    [zero_apply] using hj)
  have hDiffZero : A y = 0 :=
    ContinuousLinearMap.adjoint.injective (by simpa using hAdjZero)
  exact sub_eq_zero.mp hDiffZero

run_cmd recordBoundary "PROJECTED_ADJOINT_TEST_READY"

theorem same_projected_continuous_round_kernels_with_equal_l2_actions_are_pointwise_equal :
    letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
    letI : BorelSpace S4 := S4RoundVolume.borelSpace;
    let μ := S4RoundVolume.roundVolume;
    letI : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1;
    ∀ n : ℕ,
    let F := EuclideanSpace ℂ (Fin (n+n));
    let M := F →L[ℂ] F;
    ∀ (P : S4 → M) (K L : S4 × S4 → M),
      Continuous P → Continuous K → Continuous L →
      (∀ x : S4, (P x).adjoint = P x ∧ (P x).comp (P x) = P x) →
      (∀ x y : S4, (P x).comp ((K (x,y)).comp (P y)) = K (x,y) ∧
        (P x).comp ((L (x,y)).comp (P y)) = L (x,y)) →
      (∀ f : ContinuousMap S4 F, (∀ x : S4, P x (f x) = f x) →
        ∃ g h : ContinuousMap S4 F,
          (∀ x : S4, g x = ∫ y : S4, K (x,y) (f y) ∂μ) ∧
          (∀ x : S4, h x = ∫ y : S4, L (x,y) (f y) ∂μ) ∧
          ContinuousMap.toLp 2 μ ℂ g = ContinuousMap.toLp 2 μ ℂ h) →
      K = L := by
  dsimp only
  intro n P K L _ hK hL hP hproj haction
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  letI : BorelSpace S4 := S4RoundVolume.borelSpace
  letI : IsFiniteMeasure S4RoundVolume.roundVolume :=
    S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  letI : S4RoundVolume.roundVolume.IsOpenPosMeasure :=
    S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.2
  exact projectedContinuousKernelUnique S4RoundVolume.roundVolume P K L hK hL hP hproj haction

run_cmd recordBoundary "ACTUAL_ROUND_KERNEL_UNIQUENESS_READY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameSpectralDuhamelAndKernelUniqueness
