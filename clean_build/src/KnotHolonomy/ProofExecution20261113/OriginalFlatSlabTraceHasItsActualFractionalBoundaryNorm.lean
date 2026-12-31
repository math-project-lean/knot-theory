import KnotHolonomy.ProofExecution20261113.FourCoordinateCompactSmoothHessianLp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalFlatSlabTraceHasItsActualFractionalBoundaryNorm

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1039:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2edf6235e438_B1039_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B1039" then
    IO.FS.withFile "B1039_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

set_option backward.isDefEq.respectTransparency false


private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev X := E3 × ℝ
private abbrev v3 : Measure E3 := volume
private abbrev volI (a b : ℝ) : Measure ℝ := volume.restrict (Ioo a b)
private abbrev slabTime : Measure ℝ := volI 0 1
private abbrev powAbs (p a : ℝ) : ℝ≥0∞ := ENNReal.ofReal (|a| ^ p)
private abbrev pen (a b : ℝ) : ℝ≥0∞ := ENNReal.ofReal (a ^ b)

private theorem measurable_powAbs (p : ℝ) : Measurable (powAbs p) := by
  unfold powAbs
  fun_prop

private theorem measurable_pen (p : ℝ) : Measurable (fun x : ℝ => pen x p) := by
  unfold pen
  fun_prop

private theorem pen_mul (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℝ) :
    pen (a * b) p = pen a p * pen b p := by
  unfold pen
  rw [Real.mul_rpow ha hb, ENNReal.ofReal_mul (Real.rpow_nonneg ha _)]

private theorem pen_add_exp {a : ℝ} (ha : 0 < a) (p q : ℝ) :
    pen a p * pen a q = pen a (p + q) := by
  unfold pen
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _), ← Real.rpow_add ha]

private theorem powAbs_neg (p a : ℝ) : powAbs p (-a) = powAbs p a := by
  simp only [powAbs, abs_neg]

private theorem powAbs_sub_swap (p a b : ℝ) : powAbs p (a-b) = powAbs p (b-a) := by
  rw [← powAbs_neg p (b-a), neg_sub]

private theorem powAbs_smul {s : ℝ} (hs : 0 ≤ s) (p a : ℝ) :
    powAbs p (s*a) = pen s p * powAbs p a := by
  simpa only [powAbs, abs_mul, abs_of_nonneg hs, pen] using pen_mul s |a| hs (abs_nonneg _) p

private theorem powAbs_sum_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : ℝ) (hp : 0 ≤ p) (a : ι → ℝ) :
    powAbs p (∑ i, a i) ≤ pen (Fintype.card ι : ℝ) p * ∑ i, powAbs p (a i) := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => |a i|) Finset.univ_nonempty
  have h : |∑ i, a i| ≤ (Fintype.card ι : ℝ) * |a j| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      (∑ i, |a i|) ≤ ∑ _ : ι, |a j| := Finset.sum_le_sum hj
      _ = _ := by simp
  refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) h hp)).trans ?_
  change pen ((Fintype.card ι : ℝ) * |a j|) p ≤ _
  rw [pen_mul _ _ (Nat.cast_nonneg _) (abs_nonneg _) p]
  gcongr
  exact Finset.single_le_sum (f := fun i => powAbs p (a i))
    (fun _ _ => zero_le) (Finset.mem_univ j)

private theorem two_powers (p : ℝ) (hp : 0 ≤ p) (a b : ℝ) :
    powAbs p (a+b) ≤ pen 2 p * (powAbs p a + powAbs p b) := by
  simpa [Fin.sum_univ_two] using powAbs_sum_bound p hp (![a,b] : Fin 2 → ℝ)

private theorem three_powers (p : ℝ) (hp : 0 ≤ p) (a b c : ℝ) :
    powAbs p (a+b+c) ≤ pen 3 p * (powAbs p a + powAbs p b + powAbs p c) := by
  simpa [Fin.sum_univ_succ, add_assoc] using
    powAbs_sum_bound p hp (![a,b,c] : Fin 3 → ℝ)

private theorem power_mean (p : ℝ) (hp : 1 < p) {μ : Measure ℝ}
    {f a b : ℝ → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b)
    (h : f =ᵐ[μ] fun t => a t ^ (1/p) * b t ^ ((p-1)/p)) :
    (∫⁻ t, f t ∂μ) ^ p ≤ (∫⁻ t, a t ∂μ) * (∫⁻ t, b t ∂μ) ^ (p-1) := by
  have hp' : 0 < p := by linarith
  have hq : 0 ≤ (p-1)/p := div_nonneg (by linarith) hp'.le
  have hs : 1/p + (p-1)/p = 1 := by field_simp; ring
  have ht := ENNReal.lintegral_mul_norm_pow_le ha.aemeasurable hb.aemeasurable
    (one_div_nonneg.mpr hp'.le) hq hs (μ := μ)
  rw [lintegral_congr_ae h]
  refine (ENNReal.rpow_le_rpow ht hp'.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp'.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  have h1 : 1/p*p = 1 := by field_simp
  have h2 : (p-1)/p*p = p-1 := by field_simp
  rw [h1,h2,ENNReal.rpow_one]

private theorem volume_pow_near (r : ℝ) (hr : 0 < r) :
    (∫⁻ t, pen t (-1/2) ∂volI 0 r) = ENNReal.ofReal (2 * r ^ (1/2 : ℝ)) := by
  have hi : IntegrableOn (fun t : ℝ => t ^ (-1/2 : ℝ)) (Ioo 0 r) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hr).2 (by norm_num)
  unfold pen volI
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  ·
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
      integral_rpow (Or.inl (by norm_num))]
    rw [show (-1/2 : ℝ) + 1 = 1/2 from by norm_num,
      Real.zero_rpow (by norm_num : (1/2 : ℝ) ≠ 0), sub_zero]
    congr 1
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := (volume : Measure ℝ))] with t ht
    exact Real.rpow_nonneg ht.1.le _

private theorem volume_pow_tail (a r : ℝ) (ha : a < -1) (hr : 0 < r) :
    (∫⁻ t in Ioi r, pen t a ∂volume) = ENNReal.ofReal (-r ^ (a+1) / (a+1)) := by
  have hi := integrableOn_Ioi_rpow_of_lt ha hr
  unfold pen
  rw [← ofReal_integral_eq_lintegral_ofReal hi, integral_Ioi_rpow_of_lt ha hr]
  filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with t ht
  exact Real.rpow_nonneg (hr.trans ht).le _

private theorem ftc_absolute_bound
    {g g' : ℝ → ℝ} (hd : ∀ t, HasDerivAt g (g' t) t) (hc : Continuous g')
    {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal |g r-g 0| ≤ ∫⁻ t, ENNReal.ofReal |g' t| ∂volI 0 r := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable 0 r)
  rw [intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo] at he
  have hi : IntegrableOn (fun t => |g' t|) (Ioo 0 r) volume :=
    (hc.abs.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  unfold volI
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun t => abs_nonneg _)]
  have hn : ‖∫ t, g' t ∂volI 0 r‖ ≤ ∫ t, ‖g' t‖ ∂volI 0 r :=
    norm_integral_le_integral_norm _
  unfold volI at hn
  rw [he] at hn
  exact ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs, volI] using hn)

private theorem ordinary_ftc_power (p : ℝ) (hp : 1 < p)
    {g g' : ℝ → ℝ} (hd : ∀ t, HasDerivAt g (g' t) t) (hc : Continuous g')
    {r : ℝ} (hr : 0 < r) :
    powAbs p (g r-g 0) ≤ pen r (p-1) * (∫⁻ t, powAbs p (g' t) ∂volI 0 r) := by
  have hp0 : 0 < p := by linarith
  have hf : (fun t => ENNReal.ofReal |g' t|) =ᵐ[volI 0 r]
      fun t => powAbs p (g' t) ^ (1/p) * (1 : ℝ≥0∞) ^ ((p-1)/p) := by
    filter_upwards with t
    simp only [ENNReal.one_rpow, mul_one, powAbs]
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, ← ENNReal.rpow_mul]
    have hm : p * (1/p) = 1 := by field_simp
    rw [hm, ENNReal.rpow_one]
  have h := power_mean p hp ((measurable_powAbs p).comp hc.measurable) measurable_const hf
  have hb := ftc_absolute_bound hd hc hr
  rw [powAbs, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  refine (ENNReal.rpow_le_rpow hb hp0.le).trans (h.trans_eq ?_)
  rw [lintegral_const, one_mul]
  have hm : volI 0 r univ = ENNReal.ofReal r := by simp [Real.volume_Ioo]
  rw [hm, ENNReal.ofReal_rpow_of_nonneg hr.le (by linarith : 0 ≤ p-1), mul_comm]
  rfl

private theorem weighted_ftc_power (p : ℝ) (hp : 1 < p)
    {g g' : ℝ → ℝ} (hd : ∀ t, HasDerivAt g (g' t) t) (hc : Continuous g')
    {r : ℝ} (hr : 0 < r) :
    let α := (p-1)/2;
    powAbs p (g r-g 0) ≤ pen 2 (p-1) * pen r α *
      (∫⁻ t, pen t α * powAbs p (g' t) ∂volI 0 r) := by
  intro α
  have hp0 : 0 < p := by linarith
  have hp1 : 0 ≤ 1/p := one_div_nonneg.mpr hp0.le
  have hq : 0 ≤ (p-1)/p := div_nonneg (by linarith) hp0.le
  have halg : α * (1/p) + (-1/2)*((p-1)/p) = 0 := by dsimp [α]; ring
  have hf : (fun t => ENNReal.ofReal |g' t|) =ᵐ[volI 0 r]
      fun t => (pen t α * powAbs p (g' t)) ^ (1/p) * pen t (-1/2) ^ ((p-1)/p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := (volume : Measure ℝ)) (s := Ioo 0 r)]
      with t ht
    have ht' : 0 < t := ht.1
    change ENNReal.ofReal |g' t| = (pen t α * powAbs p (g' t)) ^ (1/p) * pen t (-1/2) ^ ((p-1)/p)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp1]
    have hpen (u : ℝ) (s : ℝ) (hs : 0 ≤ s) : pen t u ^ s = pen t (u*s) := by
      unfold pen
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ht'.le _) hs, ← Real.rpow_mul ht'.le]
    rw [hpen α _ hp1, hpen (-1/2) _ hq]
    have hg : powAbs p (g' t) ^ (1/p) = ENNReal.ofReal |g' t| := by
      unfold powAbs
      rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, ← ENNReal.rpow_mul]
      have hpp : p*(1/p) = 1 := by field_simp
      rw [hpp,ENNReal.rpow_one]
    rw [hg, mul_right_comm, pen_add_exp ht', halg]
    simp [pen]

  have h := power_mean p hp
    ((measurable_pen α).mul ((measurable_powAbs p).comp hc.measurable)) (measurable_pen (-1/2)) hf
  have hb := ftc_absolute_bound hd hc hr
  rw [powAbs, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  refine (ENNReal.rpow_le_rpow hb hp0.le).trans (h.trans_eq ?_)
  rw [volume_pow_near r hr]
  have hR : ENNReal.ofReal (2 * r ^ (1/2 : ℝ)) ^ (p-1) =
      pen 2 (p-1) * pen r α := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith : 0 ≤ p-1)]
    unfold pen
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hr.le _),
      ← Real.rpow_mul hr.le, ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
    congr 2
    dsimp [α]
    ring
  rw [hR,mul_comm]
  rfl

run_cmd recordBoundary "EXACT_VERTICAL_WEIGHTED_HOLDER_AND_REAL_FTC"



private theorem shift_lintegral (f : E3 → ℝ≥0∞) (hf : Measurable f) (z : E3) :
    (∫⁻ x : E3, f (x+z) ∂v3) = ∫⁻ x : E3, f x ∂v3 :=
  (measurePreserving_add_right v3 z).lintegral_comp hf

private def angularMass : ℝ≥0∞ := v3.toSphere univ

private theorem angularMass_ne_top : angularMass ≠ ⊤ := (measure_lt_top v3.toSphere univ).ne

private theorem norm_lintegral (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z : E3, f ‖z‖ ∂v3) =
      angularMass * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (2 : ℕ)) * f r ∂volume := by
  have hdim : Module.finrank ℝ E3 - 1 = 2 := by simp [E3]
  let g : Metric.sphere (0 : E3) 1 × Ioi (0 : ℝ) → ℝ≥0∞ :=
    fun x => f x.2.val
  have hg : Measurable g := hf.comp (measurable_subtype_coe.comp measurable_snd)
  have hp := v3.measurePreserving_homeomorphUnitSphereProd.lintegral_comp hg
  have hp' :
      (∫⁻ x : ({(0 : E3)}ᶜ : Set E3), f ‖x.val‖ ∂v3.comap Subtype.val) =
        ∫⁻ x, g x ∂v3.toSphere.prod (Measure.volumeIoiPow 2) := by
    simpa only [g,Function.comp_def,homeomorphUnitSphereProd_apply_snd_coe,hdim] using hp
  calc
    _ = ∫⁻ x : ({(0 : E3)}ᶜ : Set E3), f ‖x.val‖ ∂v3.comap Subtype.val := by
      have hs := lintegral_subtype_comap (μ := v3) (measurableSet_singleton (0 : E3)).compl
        (fun z : E3 => f ‖z‖)
      rw [restrict_compl_singleton] at hs
      exact hs.symm
    _ = ∫⁻ x, g x ∂v3.toSphere.prod (Measure.volumeIoiPow 2) := hp'
    _ = angularMass * ∫⁻ r : Ioi (0 : ℝ), f r.val ∂Measure.volumeIoiPow 2 := by
      rw [lintegral_prod g hg.aemeasurable]
      simp [g,angularMass,mul_comm]
    _ = _ := by
      congr 1
      unfold Measure.volumeIoiPow
      rw [lintegral_withDensity_eq_lintegral_mul₀]
      · exact lintegral_subtype_comap (μ := (volume : Measure ℝ)) measurableSet_Ioi
          (fun r : ℝ => ENNReal.ofReal (r ^ (2 : ℕ)) * f r)
      · exact ((measurable_subtype_coe.pow_const _).ennreal_ofReal).aemeasurable
      · exact (hf.comp measurable_subtype_coe).aemeasurable

private theorem hardy_time (α : ℝ) (hα : 0 < α) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ r, pen r (-1-α) * (∫⁻ t, pen t α * F t ∂volI 0 r) ∂slabTime) ≤
      ENNReal.ofReal (1/α) * ∫⁻ t, F t ∂slabTime := by
  let W (t : ℝ) := pen t α * F t
  have hW : Measurable W := (measurable_pen α).mul hF
  let K (q : ℝ × ℝ) : ℝ≥0∞ := if q.2 < q.1 then pen q.1 (-1-α) * W q.2 else 0
  have hK : Measurable K :=
    ((measurable_pen (-1-α)).comp measurable_fst |>.mul (hW.comp measurable_snd)).ite
      (measurableSet_lt measurable_snd measurable_fst) measurable_const
  have hFirst (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      (∫⁻ t, K (r,t) ∂slabTime) = pen r (-1-α) * ∫⁻ t, W t ∂volI 0 r := by
    have he : (fun t : ℝ => K (r,t)) = (Iio r).indicator (fun t => pen r (-1-α) * W t) := by
      funext t
      simp [K, indicator, mem_Iio]
    have hS : Iio r ∩ Ioo 0 1 = Ioo (0 : ℝ) r := by
      ext t
      exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans hr.2⟩⟩
    rw [he, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      hS, lintegral_const_mul _ hW]
  have hLast (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      (∫⁻ r, K (r,t) ∂slabTime) ≤ ENNReal.ofReal (1/α) * F t := by
    have he : (fun r : ℝ => K (r,t)) = (Ioi t).indicator (fun r => pen r (-1-α) * W t) := by
      funext r
      simp [K,indicator,mem_Ioi]
    rw [he, lintegral_indicator measurableSet_Ioi]
    calc
      _ ≤ ∫⁻ r in Ioi t, pen r (-1-α) * W t ∂volume :=
        lintegral_mono' (Measure.restrict_mono Subset.rfl Measure.restrict_le_self) le_rfl
      _ = ENNReal.ofReal (1/α) * F t := by
        rw [lintegral_mul_const _ (measurable_pen _), volume_pow_tail _ t (by linarith) ht.1]
        have hq : -t ^ (-1-α+1) / (-1-α+1) = (1/α) * t ^ (-α) := by
          rw [show (-1-α+1 : ℝ) = -α from by ring]
          ring
        rw [hq, ENNReal.ofReal_mul (by positivity : 0 ≤ 1/α)]
        change (ENNReal.ofReal (1/α) * pen t (-α)) * (pen t α * F t) = _
        rw [mul_assoc, ← mul_assoc (pen t (-α)), pen_add_exp ht.1, neg_add_cancel]
        simp [pen]
  calc
    _ = ∫⁻ r, (∫⁻ t, K (r,t) ∂slabTime) ∂slabTime := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := (volume : Measure ℝ))
        (s := Ioo (0 : ℝ) 1)] with r hr
      exact (hFirst r hr).symm
    _ = ∫⁻ t, (∫⁻ r, K (r,t) ∂slabTime) ∂slabTime :=
      (lintegral_prod K hK.aemeasurable).symm.trans (lintegral_prod_symm' K hK)
    _ ≤ ∫⁻ t, ENNReal.ofReal (1/α) * F t ∂slabTime := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := (volume : Measure ℝ))
        (s := Ioo (0 : ℝ) 1)] with t ht
      exact hLast t ht
    _ = _ := lintegral_const_mul _ hF

private theorem kernel_near_horizontal (p : ℝ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z : E3, (Ioo (0 : ℝ) 1).indicator
      (fun r => pen r (-(p+2)) * (pen r p * F r)) ‖z‖ ∂v3) =
      angularMass * ∫⁻ r, F r ∂slabTime := by
  have hMeas : Measurable (fun r : ℝ => pen r (-(p+2)) * (pen r p * F r)) :=
    (measurable_pen _).mul ((measurable_pen _).mul hF)
  rw [norm_lintegral _ (hMeas.indicator measurableSet_Ioo)]
  congr 1
  have he (r : ℝ) :
      ENNReal.ofReal (r ^ (2 : ℕ)) * (Ioo (0 : ℝ) 1).indicator
          (fun r => pen r (-(p+2)) * (pen r p * F r)) r =
        (Ioo (0 : ℝ) 1).indicator F r := by
    by_cases hr : r ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hr, indicator_of_mem hr]
      have hpow : ENNReal.ofReal (r ^ (2 : ℕ)) = pen r 2 := by simp [pen]
      rw [hpow, ← mul_assoc (pen r (-(p+2))), ← mul_assoc, pen_add_exp hr.1,
        pen_add_exp hr.1, show ((2:ℝ) + (-(p+2) + p)) = 0 from by ring]
      simp [pen]
    · simp [indicator_of_notMem hr]
  simp_rw [he]
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr Ioo_subset_Ioi_self]

private theorem measurable_interval_lintegral {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun r => ∫⁻ t, F t ∂volI 0 r) := by
  let K (z : ℝ × ℝ) := if 0 < z.2 ∧ z.2 < z.1 then F z.2 else 0
  have hs : MeasurableSet {z : ℝ × ℝ | 0 < z.2 ∧ z.2 < z.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)
  have hK : Measurable K := (hF.comp measurable_snd).ite hs measurable_const
  have he : (fun r : ℝ => ∫⁻ t, K (r,t) ∂volume) = fun r => ∫⁻ t, F t ∂volI 0 r := by
    funext r
    have hK' : (fun t => K (r,t)) = (Ioo (0:ℝ) r).indicator F := by
      funext t
      simp [K, indicator, mem_Ioo]
    rw [hK']
    exact lintegral_indicator measurableSet_Ioo _
  exact he ▸ hK.lintegral_prod_right'

private theorem kernel_near_vertical (p : ℝ) (hp : 1 < p)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    let α := (p-1)/2;
    (∫⁻ z : E3, (Ioo (0 : ℝ) 1).indicator
      (fun r => pen r (-(p+2)) * (pen r α *
        (∫⁻ t, pen t α * F t ∂volI 0 r))) ‖z‖ ∂v3) ≤
      (angularMass * ENNReal.ofReal (1/α)) * ∫⁻ t, F t ∂slabTime := by
  intro α
  have hα : 0 < α := by dsimp [α]; linarith
  let Y : ℝ → ℝ≥0∞ := fun r => ∫⁻ t, pen t α * F t ∂volI 0 r
  have hY : Measurable Y := measurable_interval_lintegral ((measurable_pen α).mul hF)
  have hMeas : Measurable (fun r : ℝ => pen r (-(p+2)) * (pen r α * Y r)) :=
    (measurable_pen _).mul ((measurable_pen _).mul hY)
  change (∫⁻ z : E3, (Ioo (0 : ℝ) 1).indicator
    (fun r => pen r (-(p+2)) * (pen r α * Y r)) ‖z‖ ∂v3) ≤ _
  rw [norm_lintegral _ (hMeas.indicator measurableSet_Ioo), mul_assoc]
  gcongr
  have he (r : ℝ) :
      ENNReal.ofReal (r ^ (2 : ℕ)) * (Ioo (0 : ℝ) 1).indicator
          (fun r => pen r (-(p+2)) * (pen r α * Y r)) r =
        (Ioo (0 : ℝ) 1).indicator (fun r => pen r (-1-α) * Y r) r := by
    by_cases hr : r ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hr, indicator_of_mem hr]
      have hpow : ENNReal.ofReal (r ^ (2 : ℕ)) = pen r 2 := by simp [pen]
      rw [hpow, ← mul_assoc (pen r (-(p+2))), ← mul_assoc, pen_add_exp hr.1,
        pen_add_exp hr.1, show ((2:ℝ) + (-(p+2) + α)) = -1-α from by dsimp [α]; ring]
    · simp [indicator_of_notMem hr]
  simp_rw [he]
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr Ioo_subset_Ioi_self]
  exact hardy_time α hα F hF

private theorem kernel_far (p : ℝ) (hp : 1 < p) :
    (∫⁻ z : E3, (Ici (1 : ℝ)).indicator (fun r => pen r (-(p+2))) ‖z‖ ∂v3) =
      angularMass * ENNReal.ofReal (1/(p-1)) := by
  rw [norm_lintegral _ ((measurable_pen _).indicator measurableSet_Ici)]
  congr 1
  have he (r : ℝ) :
      ENNReal.ofReal (r ^ (2 : ℕ)) * (Ici (1 : ℝ)).indicator
          (fun r => pen r (-(p+2))) r =
        (Ici (1 : ℝ)).indicator (fun r => pen r (-p)) r := by
    by_cases hr : r ∈ Ici (1 : ℝ)
    · rw [indicator_of_mem hr, indicator_of_mem hr]
      have hpow : ENNReal.ofReal (r ^ (2 : ℕ)) = pen r 2 := by simp [pen]
      rw [hpow, pen_add_exp (zero_lt_one.trans_le hr),
        show ((2:ℝ) + -(p+2)) = -p from by ring]
    · simp [indicator_of_notMem hr]
  simp_rw [he]
  rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    inter_eq_left.mpr (Ici_subset_Ioi.mpr zero_lt_one),
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
    volume_pow_tail (-p) 1 (by linarith) zero_lt_one]
  rw [Real.one_rpow, show (-p+1 : ℝ) = -(p-1) from by ring, div_neg, neg_div, neg_neg]

run_cmd recordBoundary "ACTUAL_E3_RADIAL_MEASURE_AND_WEIGHTED_HARDY_EXCHANGE"



private abbrev basis3 := EuclideanSpace.basisFun (Fin 3) ℝ
private def τ (v : X → ℝ) (a : X) := fderiv ℝ v a (0,1)
private def σ (v : X → ℝ) (i : Fin 3) (a : X) := fderiv ℝ v a (basis3 i,0)
private def sliceNorm (p : ℝ) (u : X → ℝ) (r : ℝ) :=
  ∫⁻ x : E3, powAbs p (u (x,r)) ∂v3
private def vertNorm (p : ℝ) (v : X → ℝ) (r : ℝ) :=
  ∫⁻ x : E3, powAbs p (v (x,r) - v (x,0)) ∂v3

private theorem continuous_τ {v : X → ℝ} (hv : ContDiff ℝ 1 v) : Continuous (τ v) :=
  (hv.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem continuous_σ {v : X → ℝ} (hv : ContDiff ℝ 1 v) (i : Fin 3) :
    Continuous (σ v i) :=
  (hv.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem sliceNorm_measurable (p : ℝ) {u : X → ℝ} (hu : Continuous u) :
    Measurable (sliceNorm p u) :=
  (((measurable_powAbs p).comp hu.measurable).comp measurable_swap).lintegral_prod_right'

private theorem slab_norm_eq_time_integral (p : ℝ) {u : X → ℝ} (hu : Continuous u) :
    (∫⁻ a : X, powAbs p (u a) ∂v3.prod slabTime) =
      ∫⁻ r, sliceNorm p u r ∂slabTime :=
  lintegral_prod_symm' _ ((measurable_powAbs p).comp hu.measurable)

private theorem hasDerivAt_vertical {v : X → ℝ} (hv : ContDiff ℝ 1 v) (x : E3) (r : ℝ) :
    HasDerivAt (fun t => v (x,t)) (τ v (x,r)) r := by
  have hs : HasDerivAt (fun t : ℝ => (x,t)) ((0 : E3), (1 : ℝ)) r :=
    (hasDerivAt_const r x).prodMk (hasDerivAt_id r)
  exact ((hv.differentiable (by norm_num) (x,r)).hasFDerivAt).comp_hasDerivAt r hs

private theorem hasDerivAt_horizontal {v : X → ℝ} (hv : ContDiff ℝ 1 v)
    (x z : E3) (r s : ℝ) :
    HasDerivAt (fun t : ℝ => v (x+t•z,r)) (fderiv ℝ v (x+s•z,r) (z,0)) s := by
  have hsz : HasDerivAt (fun t : ℝ => t • z) z s := by
    simpa only [one_smul,id_eq] using (hasDerivAt_id s).smul_const z
  have hs : HasDerivAt (fun t : ℝ => (x+t•z,r)) (z, (0:ℝ)) s :=
    (hsz.const_add x).prodMk (hasDerivAt_const s r)
  exact ((hv.differentiable (by norm_num) (x+s•z,r)).hasFDerivAt).comp_hasDerivAt s hs

private theorem vertical_integral_bound (p : ℝ) (hp : 1 < p) {v : X → ℝ}
    (hv : ContDiff ℝ 1 v) {r : ℝ} (hr : 0 < r) :
    let α := (p-1)/2;
    vertNorm p v r ≤ pen 2 (p-1) * pen r α *
      (∫⁻ t, pen t α * sliceNorm p (τ v) t ∂volI 0 r) := by
  intro α
  have hτ := continuous_τ hv
  have hM : Measurable (fun a : X => pen a.2 α * powAbs p (τ v a)) :=
    ((measurable_pen α).comp measurable_snd).mul ((measurable_powAbs p).comp hτ.measurable)
  have he :
      (∫⁻ x : E3, ∫⁻ t, pen t α * powAbs p (τ v (x,t)) ∂volI 0 r ∂v3) =
        ∫⁻ t, pen t α * sliceNorm p (τ v) t ∂volI 0 r := by
    calc
      _ = ∫⁻ a : X, pen a.2 α * powAbs p (τ v a) ∂v3.prod (volI 0 r) :=
        (lintegral_prod _ hM.aemeasurable).symm
      _ = ∫⁻ t, ∫⁻ x : E3, pen t α * powAbs p (τ v (x,t)) ∂v3 ∂volI 0 r :=
        lintegral_prod_symm' _ hM
      _ = _ := by
        congr 1
        funext t
        exact lintegral_const_mul _ (((measurable_powAbs p).comp hτ.measurable).comp
          (measurable_id.prodMk measurable_const))
  calc
    _ ≤ ∫⁻ x : E3, (pen 2 (p-1) * pen r α) *
        (∫⁻ t, pen t α * powAbs p (τ v (x,t)) ∂volI 0 r) ∂v3 :=
      lintegral_mono fun x => weighted_ftc_power p hp (hasDerivAt_vertical hv x)
        (hτ.comp (continuous_const.prodMk continuous_id)) hr
    _ = _ := by
      rw [lintegral_const_mul _ hM.lintegral_prod_right',he]

private theorem vertical_ordinary_bound (p : ℝ) (hp : 1 < p) {v : X → ℝ}
    (hv : ContDiff ℝ 1 v) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    vertNorm p v r ≤ ∫⁻ a : X, powAbs p (τ v a) ∂v3.prod slabTime := by
  have hτ := continuous_τ hv
  have hMr : volI 0 r ≤ slabTime :=
    Measure.restrict_mono (Ioo_subset_Ioo_right hr.2.le) le_rfl
  have hPr : pen r (p-1) ≤ 1 := by
    unfold pen
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hr.1.le hr.2.le (by linarith : 0 ≤ p-1)
  calc
    _ ≤ ∫⁻ x : E3, pen r (p-1) * (∫⁻ t, powAbs p (τ v (x,t)) ∂volI 0 r) ∂v3 :=
      lintegral_mono fun x => ordinary_ftc_power p hp (hasDerivAt_vertical hv x)
        (hτ.comp (continuous_const.prodMk continuous_id)) hr.1
    _ ≤ ∫⁻ x : E3, ∫⁻ t, powAbs p (τ v (x,t)) ∂slabTime ∂v3 := by
      apply lintegral_mono
      intro x
      have h := lintegral_mono' hMr (show (fun t => powAbs p (τ v (x,t))) ≤ _ from le_rfl)
      exact (mul_le_mul' hPr h).trans_eq (one_mul _)
    _ = _ := (lintegral_prod _ ((measurable_powAbs p).comp hτ.measurable).aemeasurable).symm

private theorem horizontal_coord_bound (p : ℝ) (hp : 0 ≤ p) (v : X → ℝ)
    (a : X) (z : E3) :
    powAbs p (fderiv ℝ v a (z,0)) ≤
      pen 3 p * pen ‖z‖ p * ∑ i : Fin 3, powAbs p (σ v i a) := by
  let k (i : Fin 3) := inner ℝ (basis3 i) z
  let L := (fderiv ℝ v a).comp (ContinuousLinearMap.inl ℝ E3 ℝ)
  have hz : fderiv ℝ v a (z,0) = ∑ i, k i * σ v i a := by
    have hz' : ∑ i, k i • basis3 i = z := basis3.sum_repr' z
    have hh := congrArg L hz'.symm
    rw [map_sum] at hh
    simp only [map_smul,smul_eq_mul] at hh
    exact hh
  rw [hz]
  refine (powAbs_sum_bound p hp _).trans ?_
  simp only [Fintype.card_fin,Nat.cast_ofNat,mul_assoc]
  gcongr
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hk : |k i| ≤ ‖z‖ := by
    simpa [k, basis3.norm_eq_one] using abs_real_inner_le_norm (basis3 i) z
  have he : powAbs p (k i * σ v i a) = pen |k i| p * powAbs p (σ v i a) := by
    unfold powAbs pen
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ENNReal.ofReal_mul
      (Real.rpow_nonneg (abs_nonneg _) _)]
  rw [he]
  gcongr
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) hk hp)

private theorem horizontal_integral_bound (p : ℝ) (hp : 1 < p)
    {v : X → ℝ} (hv : ContDiff ℝ 1 v) (z : E3) (r : ℝ) :
    (∫⁻ x : E3, powAbs p (v (x+z,r) - v (x,r)) ∂v3) ≤
      pen 3 p * pen ‖z‖ p * ∑ i : Fin 3, sliceNorm p (σ v i) r := by
  have hp0 : 0 ≤ p := by linarith
  let path (a : E3 × ℝ) : X := (a.1+a.2•z,r)
  have hpath : Continuous path :=
    (continuous_fst.add (continuous_snd.smul continuous_const)).prodMk continuous_const
  let F (a : E3 × ℝ) := ∑ i : Fin 3, powAbs p (σ v i (path a))
  have hF : Measurable F :=
    Finset.measurable_sum _ (fun i _ => (measurable_powAbs p).comp
      (((continuous_σ hv i).comp hpath).measurable))
  have hlift (x : E3) :
      powAbs p (v (x+z,r) - v (x,r)) ≤
        (pen 3 p * pen ‖z‖ p) * ∫⁻ s, F (x,s) ∂slabTime := by
    have hd := ordinary_ftc_power p hp (hasDerivAt_horizontal hv x z r)
      (((hv.continuous_fderiv (by simp)).comp
        (hpath.comp (continuous_const.prodMk continuous_id))).clm_apply continuous_const)
      (r := 1) zero_lt_one
    have h1 : pen 1 (p-1) = 1 := by simp [pen]
    rw [h1,one_mul] at hd
    have he : powAbs p (v (x+z,r) - v (x,r)) ≤
        ∫⁻ s, powAbs p (fderiv ℝ v (path (x,s)) (z,0)) ∂slabTime := by
      simpa [path] using hd
    refine he.trans ?_
    rw [← lintegral_const_mul (f := fun s => F (x,s)) _
      (hF.comp (measurable_const.prodMk measurable_id))]
    exact lintegral_mono fun s => horizontal_coord_bound p hp0 v (path (x,s)) z
  have hSlice (s : ℝ) : (∫⁻ x : E3, F (x,s) ∂v3) = ∑ i, sliceNorm p (σ v i) r := by
    have hm (i : Fin 3) : Measurable (fun x : E3 => powAbs p (σ v i (x,r))) :=
      (measurable_powAbs p).comp ((continuous_σ hv i).comp
        (continuous_id.prodMk continuous_const)).measurable
    change (∫⁻ x : E3, ∑ i : Fin 3, powAbs p (σ v i (x+s•z,r)) ∂v3) = _
    rw [lintegral_finsetSum Finset.univ (f := fun i x => powAbs p (σ v i (x+s•z,r)))
      (fun i _ => (hm i).comp (measurable_id.add measurable_const))]
    exact Finset.sum_congr rfl fun i _ => shift_lintegral _ (hm i) (s•z)
  calc
    _ ≤ ∫⁻ x : E3, (pen 3 p * pen ‖z‖ p) * (∫⁻ s, F (x,s) ∂slabTime) ∂v3 :=
      lintegral_mono hlift
    _ = (pen 3 p * pen ‖z‖ p) * ∫⁻ s, (∫⁻ x : E3, F (x,s) ∂v3) ∂slabTime := by
      rw [lintegral_const_mul _ hF.lintegral_prod_right',
        ← lintegral_prod _ hF.aemeasurable,lintegral_prod_symm' _ hF]
    _ = _ := by
      simp_rw [hSlice]
      simp [Real.volume_Ioo]

run_cmd recordBoundary "ACTUAL_VERTICAL_AND_HORIZONTAL_SLICE_ESTIMATES"



private theorem trace_memLp_and_base_bound (p : ℝ) (hp : 1 < p) {v : X → ℝ}
    (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) :
    let h := fun x : E3 => v (x,0);
    MemLp h (ENNReal.ofReal p) v3 ∧
    (∫⁻ x : E3, powAbs p (h x) ∂v3) ≤ pen 2 p *
      ((∫⁻ a : X, powAbs p (v a) ∂v3.prod slabTime) +
        ∫⁻ a : X, powAbs p (τ v a) ∂v3.prod slabTime) := by
  intro h
  have hp0 : 0 ≤ p := by linarith
  have hh : Continuous h := hv.continuous.comp (continuous_id.prodMk continuous_const)
  have hhC : HasCompactSupport h := by
    have hK : IsCompact (Prod.fst '' tsupport v) := hc.image continuous_fst
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    intro x hx
    exact ⟨(x,0),subset_tsupport v hx,rfl⟩
  refine ⟨hh.memLp_of_hasCompactSupport hhC,?_⟩
  let H := ∫⁻ x : E3, powAbs p (h x) ∂v3
  let DT := ∫⁻ a : X, powAbs p (τ v a) ∂v3.prod slabTime
  have hOne (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : H ≤
      pen 2 p * (sliceNorm p v r + DT) := by
    calc
      _ ≤ ∫⁻ x : E3, pen 2 p * (powAbs p (v (x,r)) + powAbs p (v (x,r)-v (x,0))) ∂v3 := by
        apply lintegral_mono
        intro x
        have he : h x = v (x,r) + (v (x,0)-v (x,r)) := by dsimp [h]; ring
        change powAbs p (h x) ≤ _
        rw [he]
        simpa only [powAbs_sub_swap p (v (x,0)) (v (x,r))] using
          two_powers p hp0 (v (x,r)) (v (x,0)-v (x,r))
      _ = pen 2 p * (sliceNorm p v r + vertNorm p v r) := by
        have hm : Measurable (fun x : E3 => v (x,r)) :=
          hv.continuous.measurable.comp (measurable_id.prodMk measurable_const)
        have hx := (measurable_powAbs p).comp hm
        have hd := (measurable_powAbs p).comp (hm.sub hh.measurable)
        rw [lintegral_const_mul (f := fun x => powAbs p (v (x,r)) + powAbs p (v (x,r)-v (x,0))) _
          (hx.add hd),lintegral_add_left (f := fun x => powAbs p (v (x,r))) hx]
        rfl
      _ ≤ _ := by
        gcongr
        exact vertical_ordinary_bound p hp hv hr
  change H ≤ pen 2 p * (_ + DT)
  have hμ : slabTime univ = 1 := by simp [Real.volume_Ioo]
  calc
    _ = ∫⁻ r, H ∂slabTime := by rw [lintegral_const,hμ,mul_one]
    _ ≤ ∫⁻ r, pen 2 p * (sliceNorm p v r + DT) ∂slabTime := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := (volume : Measure ℝ))
        (s := Ioo (0 : ℝ) 1)] with r hr
      exact hOne r hr
    _ = _ := by
      rw [lintegral_const_mul (f := fun r => sliceNorm p v r + DT) _ ((sliceNorm_measurable p hv.continuous).add measurable_const),
        lintegral_add_left (sliceNorm_measurable p hv.continuous),lintegral_const,hμ,mul_one,
        ← slab_norm_eq_time_integral p hv.continuous]

private theorem trace_difference_integral_bound (p : ℝ) (hp : 1 < p) {v : X → ℝ}
    (hv : ContDiff ℝ 1 v) :
    let h := fun x : E3 => v (x,0);
    let H := ∫⁻ x : E3, powAbs p (h x) ∂v3;
    let T := ∫⁻ a : X, powAbs p (τ v a) ∂v3.prod slabTime;
    let S := ∑ i : Fin 3, ∫⁻ a : X, powAbs p (σ v i a) ∂v3.prod slabTime;
    let α := (p-1)/2;
    let BV := (pen 3 p * (2 * pen 2 (p-1))) * (angularMass * ENNReal.ofReal (1/α));
    let BS := (pen 3 p * pen 3 p) * angularMass;
    let BF := (2 * pen 2 p) * (angularMass * ENNReal.ofReal (1/(p-1)));
    (∫⁻ a : E3 × E3, ENNReal.ofReal (|h (a.1+a.2) - h a.1| ^ p / ‖a.2‖ ^ (p+2))
      ∂v3.prod v3) ≤ BV * T + BS * S + BF * H := by
  intro h H T S α BV BS BF
  have hp0 : 0 ≤ p := by linarith
  have hh : Continuous h := hv.continuous.comp (continuous_id.prodMk continuous_const)
  let U (z : E3) := ∫⁻ x : E3, powAbs p (h (x+z)-h x) ∂v3
  have hU : Measurable U :=
    ((measurable_powAbs p).comp
      ((hh.measurable.comp (measurable_snd.add measurable_fst)).sub
        (hh.measurable.comp measurable_snd))).lintegral_prod_right'
  let k (z : E3) := pen ‖z‖ (-(p+2))
  have hk : Measurable k := (measurable_pen _).comp continuous_norm.measurable
  let near := (fun z : E3 => ‖z‖) ⁻¹' Ioo (0 : ℝ) 1
  let far := (fun z : E3 => ‖z‖) ⁻¹' Ici (1 : ℝ)
  have hnear : MeasurableSet near := measurableSet_Ioo.preimage continuous_norm.measurable
  have hfar : MeasurableSet far := measurableSet_Ici.preimage continuous_norm.measurable
  have hsplit (z : E3) : k z * U z = near.indicator (fun z => k z * U z) z +
      far.indicator (fun z => k z * U z) z := by
    by_cases hz : ‖z‖ < 1
    · by_cases ho : 0 < ‖z‖
      · rw [indicator_of_mem (show z ∈ near from ⟨ho,hz⟩),
          indicator_of_notMem (show z ∉ far from not_le.mpr hz),add_zero]
      · have h0 : ‖z‖ = 0 := le_antisymm (le_of_not_gt ho) (norm_nonneg _)
        rw [indicator_of_notMem (show z ∉ near from fun h => ho h.1),
          indicator_of_notMem (show z ∉ far from not_le.mpr hz),zero_add]
        have hz0 : k z = 0 := by
          unfold k
          change ENNReal.ofReal (‖z‖ ^ (-(p+2))) = 0
          rw [h0,Real.zero_rpow (show -(p+2) ≠ 0 by linarith),ENNReal.ofReal_zero]
        rw [hz0,zero_mul]
    · rw [indicator_of_notMem (show z ∉ near from fun h => hz h.2),
        indicator_of_mem (show z ∈ far from le_of_not_gt hz),zero_add]
  have hWeight : (∫⁻ a : E3 × E3, ENNReal.ofReal
        (|h (a.1+a.2) - h a.1| ^ p / ‖a.2‖ ^ (p+2)) ∂v3.prod v3) =
      ∫⁻ z : E3, k z * U z ∂v3 := by
    have hMeas : Measurable (fun a : E3 × E3 => k a.2 * powAbs p (h (a.1+a.2)-h a.1)) :=
      (hk.comp measurable_snd).mul ((measurable_powAbs p).comp
        ((hh.measurable.comp (measurable_fst.add measurable_snd)).sub
          (hh.measurable.comp measurable_fst)))
    calc
      _ = ∫⁻ a : E3 × E3, k a.2 * powAbs p (h (a.1+a.2)-h a.1) ∂v3.prod v3 := by
        apply lintegral_congr
        intro a
        dsimp [k,pen,powAbs]
        rw [div_eq_inv_mul, ← Real.rpow_neg (norm_nonneg a.2),
          ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
      _ = ∫⁻ z : E3, (∫⁻ x : E3, k z * powAbs p (h (x+z)-h x) ∂v3) ∂v3 :=
        lintegral_prod_symm' _ hMeas
      _ = _ := by
        congr 1
        funext z
        exact lintegral_const_mul _ ((measurable_powAbs p).comp
          ((hh.measurable.comp (measurable_id.add measurable_const)).sub hh.measurable))
  let FT := sliceNorm p (τ v)
  let FS (r : ℝ) := ∑ i : Fin 3, sliceNorm p (σ v i) r
  have hFT : Measurable FT := sliceNorm_measurable p (continuous_τ hv)
  have hFS : Measurable FS :=
    Finset.measurable_sum _ (fun i _ => sliceNorm_measurable p (continuous_σ hv i))
  let V (r : ℝ) := pen r α * ∫⁻ t, pen t α * FT t ∂volI 0 r
  let J (r : ℝ) := pen r p * FS r
  have hV : Measurable V := (measurable_pen α).mul
    (measurable_interval_lintegral ((measurable_pen α).mul hFT))
  have hJ : Measurable J := (measurable_pen _).mul hFS
  have hNearPoint (z : E3) (hz : z ∈ near) : U z ≤
      (pen 3 p * (2 * pen 2 (p-1))) * V ‖z‖ +
      (pen 3 p * pen 3 p) * J ‖z‖ := by
    let r := ‖z‖
    have hr : 0 < r := hz.1
    let E (x : E3) := powAbs p (v (x+z,r) - v (x+z,0))
    let F (x : E3) := powAbs p (v (x+z,r) - v (x,r))
    let G (x : E3) := powAbs p (v (x,r) - v (x,0))
    have hE : Measurable E := (measurable_powAbs p).comp
      ((hv.continuous.comp ((continuous_id.add continuous_const).prodMk continuous_const)).measurable.sub
        (hv.continuous.comp ((continuous_id.add continuous_const).prodMk continuous_const)).measurable)
    have hF : Measurable F := (measurable_powAbs p).comp
      ((hv.continuous.comp ((continuous_id.add continuous_const).prodMk continuous_const)).measurable.sub
        (hv.continuous.comp (continuous_id.prodMk continuous_const)).measurable)
    have hG : Measurable G := (measurable_powAbs p).comp
      ((hv.continuous.comp (continuous_id.prodMk continuous_const)).measurable.sub hh.measurable)
    have he : (∫⁻ x : E3, E x ∂v3) = vertNorm p v r := shift_lintegral G hG z
    have hvb : vertNorm p v r ≤ pen 2 (p-1) * V r := by
      simpa only [V,mul_assoc] using vertical_integral_bound p hp hv hr
    have hhb : (∫⁻ x : E3, F x ∂v3) ≤ pen 3 p * J r := by
      simpa only [J,FS,r,mul_assoc] using horizontal_integral_bound p hp hv z r
    calc
      _ ≤ ∫⁻ x : E3, pen 3 p * (E x + F x + G x) ∂v3 := by
        apply lintegral_mono
        intro x
        have heq : h (x+z)-h x = (v (x+z,0)-v (x+z,r)) +
            (v (x+z,r)-v (x,r)) + (v (x,r)-v (x,0)) := by dsimp [h]; ring
        change powAbs p (h (x+z)-h x) ≤ _
        rw [heq]
        simpa only [E,F,G,powAbs_sub_swap p (v (x+z,0)) (v (x+z,r))]
          using three_powers p hp0 (v (x+z,0)-v (x+z,r)) (v (x+z,r)-v (x,r)) (v (x,r)-v (x,0))
      _ = pen 3 p * (vertNorm p v r + (∫⁻ x : E3, F x ∂v3) + vertNorm p v r) := by
        rw [lintegral_const_mul (f := fun x => E x + F x + G x) _ ((hE.add hF).add hG),
          lintegral_add_left (f := fun x => E x + F x) (hE.add hF), lintegral_add_left hE, he]
        rfl
      _ ≤ pen 3 p * (pen 2 (p-1) * V r + pen 3 p * J r + pen 2 (p-1) * V r) := by
        gcongr
      _ = _ := by ring
  have hNear :
      (∫⁻ z : E3, near.indicator (fun z => k z * U z) z ∂v3) ≤ BV * T + BS * S := by
    let KV := pen 3 p * (2 * pen 2 (p-1))
    let KH := pen 3 p * pen 3 p
    let GV (z : E3) := (Ioo (0 : ℝ) 1).indicator (fun r => pen r (-(p+2)) * V r) ‖z‖
    let GS (z : E3) := (Ioo (0 : ℝ) 1).indicator (fun r => pen r (-(p+2)) * J r) ‖z‖
    have hGV : Measurable GV :=
      (((measurable_pen _).mul hV).indicator measurableSet_Ioo).comp continuous_norm.measurable
    have hGS : Measurable GS :=
      (((measurable_pen _).mul hJ).indicator measurableSet_Ioo).comp continuous_norm.measurable
    have hVT : (∫⁻ t, FT t ∂slabTime) = T := (slab_norm_eq_time_integral p (continuous_τ hv)).symm
    have hSS : (∫⁻ t, FS t ∂slabTime) = S := by
      change (∫⁻ t, ∑ i : Fin 3, sliceNorm p (σ v i) t ∂slabTime) = _
      rw [lintegral_finsetSum _ (fun i _ => sliceNorm_measurable p (continuous_σ hv i))]
      exact Finset.sum_congr rfl (fun i _ => (slab_norm_eq_time_integral p (continuous_σ hv i)).symm)
    calc
      _ ≤ ∫⁻ z : E3, KV * GV z + KH * GS z ∂v3 := by
        apply lintegral_mono
        intro z
        by_cases hz : z ∈ near
        · have hz' : ‖z‖ ∈ Ioo (0 : ℝ) 1 := hz
          rw [indicator_of_mem hz]
          have hle : k z * U z ≤ k z * (KV * V ‖z‖ + KH * J ‖z‖) := by
            gcongr
            exact hNearPoint z hz
          refine hle.trans_eq ?_
          dsimp [GV,GS,k]
          rw [indicator_of_mem hz', indicator_of_mem hz']
          ring
        · rw [indicator_of_notMem hz]
          exact zero_le
      _ = KV * (∫⁻ z : E3, GV z ∂v3) + KH * (∫⁻ z : E3, GS z ∂v3) := by
        rw [lintegral_add_left (f := fun z => KV * GV z) (measurable_const.mul hGV),
          lintegral_const_mul _ hGV,lintegral_const_mul _ hGS]
      _ ≤ KV * ((angularMass * ENNReal.ofReal (1/α))*T) + KH * (angularMass*S) := by
        gcongr
        · rw [← hVT]
          exact kernel_near_vertical p hp FT hFT
        · rw [← hSS]
          exact (kernel_near_horizontal p FS hFS).le
      _ = _ := by simp only [BV,BS,KV,KH,mul_assoc]
  have hFarPoint (z : E3) : U z ≤ (2 * pen 2 p) * H := by
    have hP : Measurable (fun x : E3 => powAbs p (h x)) := (measurable_powAbs p).comp hh.measurable
    have hPz : Measurable (fun x : E3 => powAbs p (h (x+z))) :=
      hP.comp (measurable_id.add measurable_const)
    calc
      _ ≤ ∫⁻ x : E3, pen 2 p * (powAbs p (h (x+z)) + powAbs p (h x)) ∂v3 := by
        apply lintegral_mono
        intro x
        simpa only [sub_eq_add_neg,powAbs_neg] using two_powers p hp0 (h (x+z)) (-(h x))
      _ = _ := by
        rw [lintegral_const_mul (f := fun x => powAbs p (h (x+z)) + powAbs p (h x)) _ (hPz.add hP),
          lintegral_add_left (f := fun x => powAbs p (h (x+z))) hPz,shift_lintegral _ hP z]
        change pen 2 p * (H+H) = _
        ring
  have hFar :
      (∫⁻ z : E3, far.indicator (fun z => k z * U z) z ∂v3) ≤ BF * H := by
    let K (z : E3) := (Ici (1 : ℝ)).indicator (fun r => pen r (-(p+2))) ‖z‖
    have hK : Measurable K := ((measurable_pen _).indicator measurableSet_Ici).comp continuous_norm.measurable
    calc
      _ ≤ ∫⁻ z : E3, ((2 * pen 2 p) * H) * K z ∂v3 := by
        apply lintegral_mono
        intro z
        by_cases hz : z ∈ far
        · rw [indicator_of_mem hz]
          have hle : k z * U z ≤ k z * ((2 * pen 2 p) * H) := by
            gcongr
            exact hFarPoint z
          refine hle.trans_eq ?_
          have hz' : ‖z‖ ∈ Ici (1 : ℝ) := hz
          dsimp [K,k]
          rw [indicator_of_mem hz']
          ring
        · rw [indicator_of_notMem hz]
          exact zero_le
      _ = _ := by rw [lintegral_const_mul _ hK]; rw [show (∫⁻ z : E3, K z ∂v3) =
          angularMass * ENNReal.ofReal (1/(p-1)) from kernel_far p hp]; dsimp [BF]; ring
  rw [hWeight, lintegral_congr hsplit]
  rw [lintegral_add_left (f := near.indicator (fun z => k z * U z)) ((hk.mul hU).indicator hnear)]
  exact add_le_add hNear hFar

run_cmd recordBoundary "LITERAL_BESOV_DENOMINATOR_NEAR_AND_FAR_SHIFT_BOUNDS"


set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
theorem same_original_flat_trace_has_its_Besov_p_p_difference_bound :
let E3 := EuclideanSpace ℝ (Fin 3);
  let X := E3 × ℝ;
  let b := EuclideanSpace.basisFun (Fin 3) ℝ;
  let vol3 := (volume : Measure E3);
  let dvol := vol3.prod ((volume : Measure ℝ).restrict (Set.Ioo 0 1));
  let bvol := vol3.prod vol3;
  let time := fun (v : X → ℝ) (x : X) => fderiv ℝ v x (0,1);
  let space := fun (v : X → ℝ) (i : Fin 3) (x : X) => fderiv ℝ v x (b i,0);
  ∀ p : ℝ, 2 < p →
    let qpow := fun (r : ℝ) => ENNReal.ofReal (|r| ^ p);
    let boundary := fun (h : E3 → ℝ) =>
      (∫⁻ x : E3, qpow (h x) ∂vol3) +
        ∫⁻ a : E3 × E3, ENNReal.ofReal
          (|h (a.1+a.2) - h a.1| ^ p / ‖a.2‖ ^ (p+2)) ∂bvol;
    let slab := fun (v : X → ℝ) =>
      (∫⁻ x : X, qpow (v x) ∂dvol) +
      (∫⁻ x : X, qpow (time v x) ∂dvol) +
      ∑ i : Fin 3, ∫⁻ x : X, qpow (space v i x) ∂dvol;
    ∃ A > (0 : ℝ), ∀ v : X → ℝ, ContDiff ℝ 1 v → HasCompactSupport v →
      let h := fun y : E3 => v (y,0);
      MemLp h (ENNReal.ofReal p) vol3 ∧ boundary h ≤ ENNReal.ofReal A * slab v := by
  intro e3 domain b vol3 dvol bvol time space p hp qpow boundary slab
  have hp1 : 1 < p := by linarith
  let α := (p-1)/2
  let BV := (pen 3 p * (2 * pen 2 (p-1))) * (angularMass * ENNReal.ofReal (1/α))
  let BS := (pen 3 p * pen 3 p) * angularMass
  let BF := (2 * pen 2 p) * (angularMass * ENNReal.ofReal (1/(p-1)))
  let C := (1+BF)*pen 2 p + BV + BS + 1
  have hCfin : C ≠ ⊤ := by
    have hpfin (x y : ℝ) : pen x y ≠ ⊤ := ENNReal.ofReal_ne_top
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨by simp,
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (hpfin _ _))
          (ENNReal.mul_ne_top angularMass_ne_top ENNReal.ofReal_ne_top)⟩) (hpfin _ _),
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (hpfin _ _) (ENNReal.mul_ne_top (by norm_num) (hpfin _ _)))
          (ENNReal.mul_ne_top angularMass_ne_top ENNReal.ofReal_ne_top)⟩,
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (hpfin _ _) (hpfin _ _)) angularMass_ne_top⟩,by simp⟩
  have hCpos : 0 < C := by
    dsimp [C]
    exact zero_lt_one.trans_le (le_add_of_nonneg_left (zero_le))
  refine ⟨C.toReal,ENNReal.toReal_pos hCpos.ne' hCfin,?_⟩
  intro v hv hc h
  obtain ⟨hMem,hBase⟩ := trace_memLp_and_base_bound p hp1 hv hc
  refine ⟨hMem,?_⟩
  let H := ∫⁻ x : E3, powAbs p (h x) ∂v3
  let V := ∫⁻ a : X, powAbs p (v a) ∂v3.prod slabTime
  let T := ∫⁻ a : X, powAbs p (τ v a) ∂v3.prod slabTime
  let S := ∑ i : Fin 3, ∫⁻ a : X, powAbs p (σ v i a) ∂v3.prod slabTime
  let I := ∫⁻ a : E3 × E3, ENNReal.ofReal (|h (a.1+a.2) - h a.1| ^ p / ‖a.2‖ ^ (p+2))
    ∂v3.prod v3
  have hI : I ≤ BV*T + BS*S + BF*H := trace_difference_integral_bound p hp1 hv
  have hh : H ≤ pen 2 p * (V+T) := hBase
  have hVT : V+T ≤ V+T+S := le_add_of_nonneg_right (zero_le)
  have hT : T ≤ V+T+S := (le_add_of_nonneg_left (zero_le)).trans hVT
  have hS : S ≤ V+T+S := le_add_of_nonneg_left (zero_le)
  change H+I ≤ ENNReal.ofReal C.toReal*(V+T+S)
  rw [ENNReal.ofReal_toReal hCfin]
  calc
    _ ≤ H+(BV*T + BS*S + BF*H) := add_le_add_right hI _
    _ = (1+BF)*H+BV*T+BS*S := by ring
    _ ≤ ((1+BF)*pen 2 p)*(V+T) + BV*T + BS*S := by
      have hm : (1+BF)*H ≤ ((1+BF)*pen 2 p)*(V+T) := by
        rw [mul_assoc]
        exact mul_le_mul' le_rfl hh
      exact add_le_add (add_le_add hm le_rfl) le_rfl
    _ ≤ ((1+BF)*pen 2 p)*(V+T+S) + BV*(V+T+S) + BS*(V+T+S) := by gcongr
    _ ≤ _ := by
      rw [← add_mul,← add_mul]
      gcongr
      exact le_add_of_nonneg_right (zero_le)


run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalFlatSlabTraceHasItsActualFractionalBoundaryNorm
