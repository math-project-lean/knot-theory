import KnotHolonomy.ProofExecution20261113.OriginalASDWeakEndCutoffHasItsExactFullCylinderFourierGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedIncomingCartanUsesEverySamePhysicalNormalJet
import KnotHolonomy.ProofExecution20261113.OriginalASDReciprocalWeightedForcedCartanModeHasItsExactAffineSlope
import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarWeakModeTails

noncomputable section
open Set Filter Function MeasureTheory
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology InnerProductSpace ENNReal ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDReciprocalEndModesReconstructTheirPhysicalDecayingTail

universe v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1366:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  let path ← IO.getEnv "B1366_AUTHOR_BOUNDARIES"
  let path := path.orElse fun _ =>
    if cwd.fileName == some "s" then some ".lake/build/log_723e06af6389_B1366_BOUNDARIES.log" else none
  if let some path := path then
    IO.FS.withFile path .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"




private abbrev ModeSequence := lp (fun _ : ℕ => ℂ) 2

private theorem sequence_mem_of_bound (x : ModeSequence) {f : ℕ → ℂ}
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ j, ‖f j‖ ≤ M * ‖x j‖) : Memℓp f 2 := by
  apply ((lp.memℓp x).const_smul M).mono'
  intro j
  simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hM] using h j

private theorem sequence_norm_of_bound (x y : ModeSequence)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ j, ‖y j‖ ≤ M * ‖x j‖) : ‖y‖ ≤ M * ‖x‖ := by
  have h' : ‖y‖ ≤ ‖M • x‖ := by
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro j
    simpa only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hM] using h j
  simpa only [norm_smul, Real.norm_of_nonneg hM] using h'

private abbrev modeTail (freq : ℕ → ℝ) (t₀ : ℝ) (x : ModeSequence) (j : ℕ) (t : ℝ) : ℂ :=
  if freq j = 0 then 0 else (Real.exp (-(freq j) * (t - t₀)) : ℂ) * x j

private abbrev modeTailD (freq : ℕ → ℝ) (t₀ : ℝ) (x : ModeSequence) (j : ℕ) (t : ℝ) : ℂ :=
  -(freq j : ℂ) * modeTail freq t₀ x j t

private theorem derivative_exp_mode (t₀ w t : ℝ) :
    HasDerivAt (fun s : ℝ => (Real.exp (-w * (s - t₀)) : ℂ))
      (-(w : ℂ) * (Real.exp (-w * (t - t₀)) : ℂ)) t := by
  have h : HasDerivAt (fun s : ℝ => -w * (s - t₀)) (-w) t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (-w)
  have h' : HasDerivAt (fun s : ℝ => Real.exp (-w * (s - t₀)))
      (-w * Real.exp (-w * (t - t₀))) t := by simpa [mul_comm] using h.exp
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_mul,
    Complex.ofReal_neg] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h'

private theorem derivative_mode_tail (freq : ℕ → ℝ) (t₀ : ℝ) (x : ModeSequence)
    (j : ℕ) (t : ℝ) :
    HasDerivAt (modeTail freq t₀ x j) (modeTailD freq t₀ x j t) t := by
  by_cases hz : freq j = 0
  · have heq : modeTail freq t₀ x j = fun _ => 0 :=
      funext fun s => by simp only [modeTail, ite_eq_left hz]
    rw [modeTailD, heq, mul_zero]
    exact hasDerivAt_const t (0 : ℂ)
  · have heq : modeTail freq t₀ x j = fun s =>
        (Real.exp (-(freq j) * (s - t₀)) : ℂ) * x j :=
      funext fun s => by simp only [modeTail, ite_eq_right hz]
    rw [modeTailD, heq]
    simpa only [mul_assoc] using (derivative_exp_mode t₀ (freq j) t).mul_const (x j)

private theorem first_weight_half_bound {w s : ℝ} (hw : 0 ≤ w) (hs : 1 ≤ s) :
    w * Real.exp (-(w * s / 2)) ≤ 2 := by
  have hhalf : w / 2 ≤ w * s / 2 := by
    linarith [mul_nonneg hw (sub_nonneg.mpr hs)]
  have hExp : w ≤ 2 * Real.exp (w * s / 2) := by
    linarith [Real.add_one_le_exp (w * s / 2)]
  calc
    w * Real.exp (-(w * s / 2)) ≤ (2 * Real.exp (w * s / 2)) *
        Real.exp (-(w * s / 2)) := mul_le_mul_of_nonneg_right hExp (Real.exp_pos _).le
    _ = 2 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private theorem mode_value_bound (freq : ℕ → ℝ) (t₀ γ : ℝ) (x : ModeSequence)
    (hGap : ∀ j, freq j ≠ 0 → γ ≤ freq j) {t : ℝ} (ht : t₀ ≤ t) (j : ℕ) :
    ‖modeTail freq t₀ x j t‖ ≤ Real.exp (-γ * (t - t₀)) * ‖x j‖ := by
  by_cases hz : freq j = 0
  · simp only [modeTail, ite_eq_left hz, norm_zero]
    positivity
  · simp only [modeTail, ite_eq_right hz, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (hGap j hz)) (sub_nonneg.mpr ht))) (norm_nonneg _)

private theorem mode_derivative_bound (freq : ℕ → ℝ) (t₀ γ : ℝ) (x : ModeSequence)
    (hγ : 0 ≤ γ) (hGap : ∀ j, freq j ≠ 0 → γ ≤ freq j)
    {t : ℝ} (ht : t₀ + 1 ≤ t) (j : ℕ) :
    ‖modeTailD freq t₀ x j t‖ ≤ (2 * Real.exp (-(γ / 2) * (t - t₀))) * ‖x j‖ := by
  by_cases hz : freq j = 0
  · simp only [modeTailD, modeTail, ite_eq_left hz, mul_zero, norm_zero]
    positivity
  have hw : 0 ≤ freq j := hγ.trans (hGap j hz)
  have hhalf := first_weight_half_bound hw (show 1 ≤ t - t₀ by linarith)
  have he : Real.exp (-(freq j * (t - t₀) / 2)) ≤ Real.exp (-(γ / 2) * (t - t₀)) := by
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_right (hGap j hz) (show 0 ≤ t - t₀ by linarith)]
  simp only [modeTailD, modeTail, ite_eq_right hz, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hw, abs_of_pos (Real.exp_pos _)]
  have hRewrite : Real.exp (-freq j * (t - t₀)) =
      Real.exp (-(freq j * (t - t₀) / 2)) * Real.exp (-(freq j * (t - t₀) / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hRewrite]
  calc
    freq j * ((Real.exp (-(freq j * (t - t₀) / 2)) *
        Real.exp (-(freq j * (t - t₀) / 2))) * ‖x j‖) =
      (freq j * Real.exp (-(freq j * (t - t₀) / 2))) *
        Real.exp (-(freq j * (t - t₀) / 2)) * ‖x j‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul hhalf he (Real.exp_pos _).le (by norm_num)) (norm_nonneg _)

private theorem second_mode_bound (freq : ℕ → ℝ) (t₀ : ℝ) (x : ModeSequence)
    (hNonneg : ∀ j, 0 ≤ freq j) {t : ℝ} (ht : t₀ + 1 ≤ t) (j : ℕ) :
    ‖-(freq j : ℂ) * modeTailD freq t₀ x j t‖ ≤ 4 * ‖x j‖ := by
  by_cases hz : freq j = 0
  · simp only [modeTailD, modeTail, ite_eq_left hz, mul_zero, norm_zero]
    positivity
  have hw := hNonneg j
  have hh := first_weight_half_bound hw (show 1 ≤ t - t₀ by linarith)
  have hRewrite : Real.exp (-freq j * (t - t₀)) =
      Real.exp (-(freq j * (t - t₀) / 2)) * Real.exp (-(freq j * (t - t₀) / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [modeTailD, modeTail, ite_eq_right hz, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hw, abs_of_pos (Real.exp_pos _)]
  rw [hRewrite]
  let z := freq j * Real.exp (-(freq j * (t - t₀) / 2))
  have hz0 : 0 ≤ z := mul_nonneg hw (Real.exp_pos _).le
  calc
    _ = z * z * ‖x j‖ := by dsimp [z]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hz0 (sub_nonneg.mpr hh)])
      (norm_nonneg _)


private theorem norm_sub_le_of_mem_uIcc {a b s : ℝ} (hs : s ∈ uIcc a b) :
    ‖s - a‖ ≤ ‖b - a‖ := by
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hs
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hs.1), Real.norm_of_nonneg (sub_nonneg.mpr hab)]
    linarith [hs.2]
  · rw [uIcc_comm, uIcc_of_le hba] at hs
    simp only [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hs.2),
      abs_of_nonpos (sub_nonpos.mpr hba)]
    linarith [hs.1]

private theorem scalar_remainder {f f' f'' : ℝ → ℂ} {k a b C : ℝ}
    (ha : k ≤ a) (hb : k ≤ b) (hC : 0 ≤ C)
    (hF : ∀ t, HasDerivAt f (f' t) t) (hD : ∀ t, HasDerivAt f' (f'' t) t)
    (hBound : ∀ t ≥ k, ‖f'' t‖ ≤ C) :
    ‖f b - f a - (b - a) • f' a‖ ≤ C * ‖b - a‖ ^ 2 := by
  have hIn : uIcc a b ⊆ Ici k := fun t ht => (le_min ha hb).trans ht.1
  have hSlope (t : ℝ) (ht : t ∈ uIcc a b) : ‖f' t - f' a‖ ≤ C * ‖b - a‖ :=
    (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hD t).hasDerivWithinAt) hBound (convex_Ici k) ha (hIn ht)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_uIcc ht) hC)
  let rem : ℝ → ℂ := fun t => f t - f a - (t - a) • f' a
  have hRem (t : ℝ) : HasDerivAt rem (f' t - f' a) t := by
    have hs : HasDerivAt (fun s : ℝ => (s - a) • f' a) (f' a) t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).sub_const a).smul_const (f' a)
    have hd := ((hF t).sub_const (f a)).sub hs
    have heq : ((fun s : ℝ => f s - f a) - fun s : ℝ => (s - a) • f' a) = rem := by
      funext s
      rfl
    rw [heq] at hd
    exact hd
  have hM := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hRem t).hasDerivWithinAt) hSlope (convex_uIcc a b)
    (left_mem_uIcc (a := a) (b := b)) (right_mem_uIcc (a := a) (b := b))
  have h0 : rem a = 0 := by simp [rem]
  simpa only [h0, sub_zero, rem, pow_two, mul_assoc] using hM

private theorem mode_tail_two_jets (freq : ℕ → ℝ) (t₀ γ : ℝ) (x : ModeSequence)
    (hγ : 0 < γ) (hNonneg : ∀ j, 0 ≤ freq j)
    (hGap : ∀ j, freq j ≠ 0 → γ ≤ freq j) :
    ∃ (T D : ℝ → ModeSequence),
      (∀ t ≥ t₀, ∀ j, T t j = modeTail freq t₀ x j t) ∧
      (∀ t ≥ t₀ + 1, ∀ j, D t j = modeTailD freq t₀ x j t) ∧
      (∀ t > t₀ + 1, HasDerivAt T (D t) t) ∧
      ContinuousOn D (Ioi (t₀ + 1)) ∧
      (∀ t ≥ t₀, ‖T t‖ ≤ Real.exp (-γ * (t - t₀)) * ‖x‖) ∧
      ∀ t ≥ t₀ + 1, ‖D t‖ ≤ (2 * Real.exp (-(γ / 2) * (t - t₀))) * ‖x‖ := by
  let T : ℝ → ModeSequence := fun t =>
    if ht : t₀ ≤ t then
      ⟨fun j => modeTail freq t₀ x j t, sequence_mem_of_bound x (Real.exp_pos _).le
        (mode_value_bound freq t₀ γ x hGap ht)⟩ else 0
  let D : ℝ → ModeSequence := fun t =>
    if ht : t₀ + 1 ≤ t then
      ⟨fun j => modeTailD freq t₀ x j t, sequence_mem_of_bound x (by positivity)
        (mode_derivative_bound freq t₀ γ x hγ.le hGap ht)⟩ else 0
  have hT (t : ℝ) (ht : t₀ ≤ t) (j : ℕ) : T t j = modeTail freq t₀ x j t := by
    simp only [T, dite_eq_left ht]
  have hD (t : ℝ) (ht : t₀ + 1 ≤ t) (j : ℕ) : D t j = modeTailD freq t₀ x j t := by
    simp only [D, dite_eq_left ht]
  have hd₂ (j : ℕ) (t : ℝ) :
      HasDerivAt (modeTailD freq t₀ x j)
        (-(freq j : ℂ) * modeTailD freq t₀ x j t) t :=
    (derivative_mode_tail freq t₀ x j t).const_mul (-(freq j : ℂ))
  have hRem (a b : ℝ) (ha : t₀ + 1 ≤ a) (hb : t₀ + 1 ≤ b) :
      ‖T b - T a - (b-a) • D a‖ ≤ (4 * ‖b - a‖ ^ 2) * ‖x‖ := by
    apply sequence_norm_of_bound x _ (by positivity)
    intro j
    change ‖T b j - T a j - (b-a) • D a j‖ ≤ _
    rw [hT b (by linarith) j, hT a (by linarith) j, hD a ha j]
    calc
      _ ≤ (4 * ‖x j‖) * ‖b - a‖ ^ 2 :=
        scalar_remainder ha hb (by positivity) (derivative_mode_tail freq t₀ x j) (hd₂ j)
          (fun t ht => second_mode_bound freq t₀ x hNonneg ht j)
      _ = _ := by ring
  have hDeriv (t : ℝ) (ht : t₀ + 1 < t) : HasDerivAt T (D t) t := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hCont : Continuous (fun s : ℝ => ‖s - t‖ * (4 * ‖x‖)) :=
      (continuous_id.sub continuous_const).norm.mul continuous_const
    have hLim : Tendsto (fun s : ℝ => ‖s - t‖ * (4 * ‖x‖)) (𝓝 t) (𝓝 0) := by
      have hTend : Tendsto (fun s : ℝ => ‖s - t‖ * (4 * ‖x‖)) (𝓝 t)
          (𝓝 (‖t - t‖ * (4 * ‖x‖))) := hCont.continuousAt
      simpa only [sub_self, norm_zero, zero_mul] using hTend
    have hSmall : ∀ᶠ s : ℝ in 𝓝 t, ‖s - t‖ * (4 * ‖x‖) < ε :=
      hLim (Iio_mem_nhds hε)
    filter_upwards [Ioi_mem_nhds ht, hSmall] with s hs hsSmall
    calc
      _ ≤ (4 * ‖s - t‖ ^ 2) * ‖x‖ := hRem t s ht.le hs.le
      _ = (‖s - t‖ * (4 * ‖x‖)) * ‖s - t‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsSmall.le (norm_nonneg _)
  have hDC : ContinuousOn D (Ioi (t₀ + 1)) := by
    let L : NNReal := ⟨4 * ‖x‖, by positivity⟩
    have hLip : LipschitzOnWith L D (Ioi (t₀ + 1)) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro s hs t ht
      change dist (D s) (D t) ≤ (4 * ‖x‖) * dist s t
      rw [dist_eq_norm, dist_eq_norm]
      have hs' : s ∈ Ici (t₀ + 1) := (show t₀ + 1 < s from hs).le
      have ht' : t ∈ Ici (t₀ + 1) := (show t₀ + 1 < t from ht).le
      calc
        _ ≤ (4 * ‖s-t‖) * ‖x‖ := by
          apply sequence_norm_of_bound x _ (by positivity)
          intro j
          change ‖D s j - D t j‖ ≤ _
          rw [hD s hs' j, hD t ht' j]
          calc
            _ ≤ (4 * ‖x j‖) * ‖s-t‖ :=
              Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
                (fun a _ => (hd₂ j a).hasDerivWithinAt)
                (fun a ha => second_mode_bound freq t₀ x hNonneg ha j)
                (convex_Ici (t₀ + 1)) ht' hs'
            _ = _ := by ring
        _ = _ := by ring
    exact hLip.continuousOn
  refine ⟨T, D, hT, hD, hDeriv, hDC, ?_, ?_⟩
  · intro t ht
    apply sequence_norm_of_bound x _ (Real.exp_pos _).le
    intro j
    rw [hT t ht j]
    exact mode_value_bound freq t₀ γ x hGap ht j
  · intro t ht
    apply sequence_norm_of_bound x _ (by positivity)
    intro j
    rw [hD t ht j]
    exact mode_derivative_bound freq t₀ γ x hγ.le hGap ht j

private theorem memLp_exponential_tail {V : Type v} [NormedAddCommGroup V]
    {g : ℝ → V} (hg : ContinuousOn g (Ioi (3 : ℝ))) (A k t₀ : ℝ) (hk : 0 < k)
    (hBound : ∀ t > 3, ‖g t‖ ≤ A * Real.exp (-k * (t - t₀))) :
    MemLp g 2 ((volume : Measure ℝ).restrict (Ioi (3 : ℝ))) := by
  have hExp : IntegrableOn (fun t : ℝ => Real.exp (-(2*k) * t)) (Ioi 3) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 3
  have hMajor := hExp.const_mul (A ^ 2 * Real.exp (2 * k * t₀))
  apply (memLp_two_iff_integrable_sq_norm (hg.aestronglyMeasurable measurableSet_Ioi)).mpr
  apply hMajor.mono' ((hg.norm.pow 2).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioi (3 : ℝ))
    measurableSet_Ioi] with t ht
  change ‖‖g t‖ ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc
    ‖g t‖ ^ 2 ≤ (A * Real.exp (-k * (t - t₀))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hBound t ht) 2
    _ = (A ^ 2 * Real.exp (2 * k * t₀)) * Real.exp (-(2*k) * t) := by
      rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2
      ring


private theorem physical_exponential_product (κ w t : ℝ) :
    (Real.exp (κ * t) : ℂ) * (Real.exp ((-κ - w) * (t - 1)) : ℂ) =
      (Real.exp (-w * (t - 1)) : ℂ) * (Real.exp κ : ℂ) := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

private theorem decay_transport (w t₀ t : ℝ) :
    (Real.exp (-w * (t - t₀)) : ℂ) * (Real.exp (-w * (t₀ - 1)) : ℂ) =
      (Real.exp (-w * (t - 1)) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 28000000 in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_same_reciprocal_end_modes_have_the_actual_affine_cartan_part_and_strong_decaying_tail :
  ∀ (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
    ∀ (b : HilbertBasis ℕ ℂ V) (freq : ℕ → ℝ) (e : Bool) (κ γ : ℝ),
      0 ≤ κ → 0 < γ → κ < γ →
      (e = true → κ = 0) → (e = false → 0 < κ ∧ freq 0 = 0) →
      (∀ j, γ ≤ freq j ∨ e = false ∧ j = 0 ∧ freq j = 0) →
      let I := Set.Ioi (1 : ℝ);
      let dt := (volume : Measure ℝ);
      let μ := dt.restrict I;
      let Test := fun ψ : ℝ → ℝ =>
        ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ I;
      ∀ u : Lp V 2 μ,
        let mode := fun j t => b.repr (u t) j;
        (∀ (j : ℕ) (ψ : ℝ → ℝ), Test ψ →
          (∫ t : ℝ, mode j t * (((freq j : ℂ)^2 - (κ : ℂ)^2) * (ψ t : ℂ) -
            ((deriv (deriv ψ) t : ℝ) : ℂ) + (2 * (κ : ℂ)) * ((deriv ψ t : ℝ) : ℂ)) ∂μ) = 0) →
        let phys := fun t : ℝ => (Real.exp (κ * t) : ℂ) • u t;
        ∃ (t₀ : ℝ) (a slope : ℂ) (tail dTail : ℝ → V),
          1 < t₀ ∧ t₀ < 2 ∧ (e = true → a = 0 ∧ slope = 0) ∧
          let cartan := fun t : ℝ => (a + slope * ((t-1 : ℝ) : ℂ)) • b 0;
          (e = false → ∀ᵐ t : ℝ ∂μ, b.repr (phys t) 0 = a + slope * ((t-1 : ℝ) : ℂ)) ∧
          (∀ᵐ t : ℝ ∂(dt.restrict (Set.Ioi t₀)), phys t = cartan t + tail t) ∧
          (∀ t ≥ t₀, ∀ j : ℕ, b.repr (tail t) j = if freq j = 0 then 0 else
            (Real.exp (-(freq j) * (t-t₀)) : ℂ) * b.repr (phys t₀) j) ∧
          (∀ t > t₀ + 1, ∀ j : ℕ,
            b.repr (dTail t) j = -(freq j : ℂ) * b.repr (tail t) j) ∧
          (∀ t > t₀ + 1, HasDerivAt tail (dTail t) t) ∧
          (∀ t ≥ t₀, ‖tail t‖ ≤ Real.exp (-γ * (t-t₀)) * ‖phys t₀‖) ∧
          (∀ t > t₀ + 1, ‖dTail t‖ ≤ 2 * Real.exp (-(γ/2) * (t-t₀)) * ‖phys t₀‖) ∧
          MemLp tail 2 (dt.restrict (Set.Ioi 3)) ∧
          MemLp dTail 2 (dt.restrict (Set.Ioi 3)) := by
  classical
  intro V vNorm vInner vComplete b freq e κ γ hκ hγ hκγ _hOut hIn hBands
    I dt μ Test u mode hWeak phys
  have hNonneg (j : ℕ) : 0 ≤ freq j := by
    rcases hBands j with hj | hj
    · exact hγ.le.trans hj
    · exact hj.2.2.symm.le
  have hGap (j : ℕ) (hj : freq j ≠ 0) : γ ≤ freq j :=
    (hBands j).resolve_right fun h => hj h.2.2
  have hZero (j : ℕ) (hj : freq j = 0) : e = false ∧ j = 0 := by
    rcases hBands j with h | h
    · rw [hj] at h
      exact (hγ.not_ge h).elim
    · exact ⟨h.1, h.2.1⟩
  have hModes (j : ℕ) : ∃ a s : ℂ, ∀ᵐ t : ℝ ∂μ,
      b.repr (phys t) j = if freq j = 0 then a + s * ((t - 1 : ℝ) : ℂ) else
        (Real.exp (-(freq j) * (t - 1)) : ℂ) * a := by
    let eval : V →L[ℂ] ℂ := (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j).comp
      b.repr.toContinuousLinearEquiv.toContinuousLinearMap
    let uMode := eval.compLp u
    have hEval : (fun t => uMode t) =ᵐ[μ] fun t => mode j t := eval.coeFn_compLp u
    have hWeakMode (ψ : ℝ → ℝ) (hψ : Test ψ) :
        (∫ t, uMode t * (((freq j : ℂ)^2 - (κ : ℂ)^2) * (ψ t : ℂ) -
          ((deriv (deriv ψ) t : ℝ) : ℂ) + (2 * (κ : ℂ)) * ((deriv ψ t : ℝ) : ℂ)) ∂μ) = 0 := by
      refine Eq.trans (integral_congr_ae (hEval.mono fun t ht => ?_)) (hWeak j ψ hψ)
      change uMode t = mode j t at ht
      dsimp only
      rw [ht]
    obtain ⟨pair, hProfile, _, _, hAdmissible, _, _⟩ :=
      KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarWeakModeTails.weak_weighted_scalar_half_line_modes_have_the_exact_L2_branches
        (freq j) κ (hNonneg j) uMode hWeakMode
    let mass : ℂ := (Real.exp κ : ℂ)
    refine ⟨mass * pair.1, mass * pair.2, ?_⟩
    filter_upwards [hEval, hProfile] with t ht hAt
    have hRead : b.repr (phys t) j = (Real.exp (κ * t) : ℂ) * uMode t := by
      change _ = _ 
      simp only [phys, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      exact congrArg ((Real.exp (κ * t) : ℂ) * ·) ht.symm
    by_cases hj : freq j = 0
    · have hExact : uMode t = (Real.exp (-κ * (t - 1)) : ℂ) *
          (pair.1 + pair.2 * ((t-1 : ℝ) : ℂ)) := by
        simpa only [hj, eq_self, ↓reduceIte] using hAt
      have hp : (Real.exp (κ * t) : ℂ) * (Real.exp (-κ * (t - 1)) : ℂ) = mass := by
        simpa [mass] using physical_exponential_product κ 0 t
      rw [hRead, hExact, ite_eq_left hj, ← mul_assoc, hp]
      ring
    · have hz : pair.2 = 0 := hAdmissible.2.2
        (lt_of_lt_of_le hγ (hGap j hj)) (by linarith [hGap j hj])
      have hExact : uMode t = (Real.exp ((-κ - freq j) * (t - 1)) : ℂ) * pair.1 := by
        simpa [hj, hz] using hAt
      rw [hRead, hExact, ite_eq_right hj, ← mul_assoc, physical_exponential_product]
      ring
  choose co slope hModes' using hModes
  have hEvery : ∀ᵐ t : ℝ ∂μ, ∀ j : ℕ,
      b.repr (phys t) j = if freq j = 0 then co j + slope j * ((t - 1 : ℝ) : ℂ) else
        (Real.exp (-(freq j) * (t - 1)) : ℂ) * co j :=
    ae_all_iff.mpr hModes'
  have hSmall : (volume : Measure ℝ) (Ioo (1 : ℝ) 2) ≠ 0 := by
    rw [Real.volume_Ioo]
    norm_num
  obtain ⟨t₀, ht₀, hAt₀⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hSmall
    (hEvery.filter_mono (ae_mono ((volume : Measure ℝ).restrict_mono_set
      (show Ioo (1 : ℝ) 2 ⊆ I from fun _ hx => hx.1))))
  run_tac liftM (recordBoundary "SAME_PHYSICAL_MODE_EXPANSIONS")
  let x := b.repr (phys t₀)
  obtain ⟨T, D, hT, hD, hDeriv, hDC, hTNorm, hDNorm⟩ :=
    mode_tail_two_jets freq t₀ γ x hγ hNonneg hGap
  let tail : ℝ → V := fun t => b.repr.symm (T t)
  let dTail : ℝ → V := fun t => b.repr.symm (D t)
  have hTCoe (t : ℝ) (ht : t₀ ≤ t) (j : ℕ) :
      b.repr (tail t) j = modeTail freq t₀ x j t := by
    change b.repr (b.repr.symm (T t)) j = _
    rw [b.repr.apply_symm_apply, hT t ht j]
  have hDCoe (t : ℝ) (ht : t₀ + 1 < t) (j : ℕ) :
      b.repr (dTail t) j = -(freq j : ℂ) * b.repr (tail t) j := by
    change b.repr (b.repr.symm (D t)) j = _
    rw [b.repr.apply_symm_apply, hD t ht.le j, hTCoe t (by linarith) j]
  let returnModes := b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hStrong (t : ℝ) (ht : t₀ + 1 < t) : HasDerivAt tail (dTail t) t :=
    returnModes.hasFDerivAt.comp_hasDerivAt t (hDeriv t ht)
  have hTN (t : ℝ) (ht : t₀ ≤ t) :
      ‖tail t‖ ≤ Real.exp (-γ * (t - t₀)) * ‖phys t₀‖ := by
    simpa only [tail, x, LinearIsometryEquiv.norm_map] using hTNorm t ht
  have hDN (t : ℝ) (ht : t₀ + 1 < t) :
      ‖dTail t‖ ≤ 2 * Real.exp (-(γ/2) * (t - t₀)) * ‖phys t₀‖ := by
    simpa only [dTail, x, LinearIsometryEquiv.norm_map] using hDNorm t ht.le
  run_tac liftM (recordBoundary "STRONG_TAIL_AND_FIRST_JET")
  have hLate : Ioi (3 : ℝ) ⊆ Ioi (t₀ + 1) := Ioi_subset_Ioi (by linarith [ht₀.2])
  have hTC : ContinuousOn tail (Ioi (3 : ℝ)) :=
    fun t ht => (hStrong t (hLate ht)).continuousAt.continuousWithinAt
  have hDC' : ContinuousOn dTail (Ioi (3 : ℝ)) :=
    b.repr.symm.continuous.comp_continuousOn (hDC.mono hLate)
  have hMemT := memLp_exponential_tail hTC ‖phys t₀‖ γ t₀ hγ
    (fun t ht => by simpa only [mul_comm] using hTN t (by linarith [ht₀.2]))
  have hMemD := memLp_exponential_tail hDC' (2 * ‖phys t₀‖) (γ / 2) t₀ (by positivity)
    (fun t ht => (hDN t (hLate ht)).trans_eq (by ring))
  let a := if e = false then co 0 else 0
  let s := if e = false then slope 0 else 0
  refine ⟨t₀, a, s, tail, dTail, ht₀.1, ht₀.2, ?_, ?_, ?_, hTCoe, hDCoe, hStrong,
    hTN, hDN, hMemT, hMemD⟩
  · intro h
    simp [a, s, h]
  · intro h
    filter_upwards [hEvery] with t ht
    simpa [a, s, h, (hIn h).2] using ht 0
  · have hLater : Ioi t₀ ⊆ I := Ioi_subset_Ioi ht₀.1.le
    filter_upwards [hEvery.filter_mono (ae_mono (dt.restrict_mono_set hLater)),
      ae_restrict_mem (μ := dt) (s := Ioi t₀) measurableSet_Ioi] with t ht htGt
    apply b.repr.injective
    ext j
    simp only [map_add, lp.coeFn_add, Pi.add_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, b.repr_self, lp.single_apply]
    rw [hTCoe t htGt.le j]
    by_cases hj : freq j = 0
    · obtain ⟨he, hj0⟩ := hZero j hj
      subst j
      simpa [modeTail, hj, a, s, he] using ht 0
    · have hCartan :
          (a + s * ((t - 1 : ℝ) : ℂ)) * ((Pi.single (0 : ℕ) (1 : ℂ) : ℕ → ℂ) j) = 0 := by
        by_cases he : e = false
        · have hj0 : j ≠ 0 := fun h => hj (h ▸ (hIn he).2)
          simp [hj0]
        · simp [a, s, he]
      have hBase : x j = (Real.exp (-(freq j) * (t₀ - 1)) : ℂ) * co j := by
        simpa only [x, ite_eq_right hj] using hAt₀ j
      have hHere : b.repr (phys t) j = (Real.exp (-(freq j) * (t - 1)) : ℂ) * co j := by
        simpa only [ite_eq_right hj] using ht j
      rw [hHere, hCartan, zero_add, modeTail, ite_eq_right hj, hBase, ← mul_assoc,
        decay_transport]

run_cmd recordBoundary "CARTAN_RECONSTRUCTION_AND_TAIL_L2"

end KnotHolonomy.ProofExecution20261113.OriginalASDReciprocalEndModesReconstructTheirPhysicalDecayingTail
