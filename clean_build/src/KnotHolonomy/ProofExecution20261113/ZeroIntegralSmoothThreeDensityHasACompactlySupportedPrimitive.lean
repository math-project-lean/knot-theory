import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open Set MeasureTheory
open scoped BigOperators ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.ZeroIntegralSmoothThreeDensityHasACompactlySupportedPrimitive


open Filter
open scoped Interval

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B805:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_1be6bab78c27_B805_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private def parameterDerivative
    {H Y : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (G : H × ℝ → Y) (p : H × ℝ) : H →L[ℝ] Y :=
  (fderiv ℝ G p).comp (ContinuousLinearMap.inl ℝ H ℝ)

private theorem parameterDerivative_smooth
    {H Y : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (G : H × ℝ → Y) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (parameterDerivative G) := by
  let pre := (ContinuousLinearMap.compL ℝ H (H × ℝ) Y).flip (ContinuousLinearMap.inl ℝ H ℝ)
  exact pre.contDiff.comp (contDiff_infty_iff_fderiv.mp hG).2

private theorem fixed_interval_differentiation
    {H Y : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (G : H × ℝ → Y) (hG : ContDiff ℝ ∞ G) (a b : ℝ) (x : H) :
    HasFDerivAt (fun p => ∫ t, G (p,t) ∂(volume.restrict (Icc a b)))
      (∫ t, parameterDerivative G (x,t) ∂(volume.restrict (Icc a b))) x := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  have hd := (parameterDerivative_smooth G hG).continuous
  have hK : IsCompact (Metric.closedBall x 1 ×ˢ Icc a b) :=
    (isCompact_closedBall x 1).prod isCompact_Icc
  obtain ⟨C, hC⟩ := (hK.image hd.norm).bddAbove
  have hSlice (p : H) : Continuous (fun t : ℝ => G (p,t)) :=
    hG.continuous.comp (continuous_const.prodMk continuous_id)
  have hMeas (p : H) : AEStronglyMeasurable (fun t : ℝ => G (p,t)) μ :=
    (hSlice p).aestronglyMeasurable
  have hInt : Integrable (fun t : ℝ => G (x,t)) μ :=
    (hSlice x).continuousOn.integrableOn_compact isCompact_Icc
  have hdMeas : AEStronglyMeasurable (fun t : ℝ => parameterDerivative G (x,t)) μ :=
    (hd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := μ) (F' := fun p t => parameterDerivative G (p,t)) (bound := fun _ => C)
    (Metric.ball_mem_nhds x zero_lt_one) (Eventually.of_forall hMeas) hInt hdMeas
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with t ht p hp
    exact hC ⟨(p,t), ⟨Metric.ball_subset_closedBall hp, ht⟩, rfl⟩
  · exact continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  · exact Eventually.of_forall fun t p _ => by
      have he : HasFDerivAt (fun v : H => (v,t)) (ContinuousLinearMap.inl ℝ H ℝ) p := by
        exact (hasFDerivAt_id p).prodMk (hasFDerivAt_const t p)
      exact ((hG.differentiable (by simp) (p,t)).hasFDerivAt.comp p he)

private theorem fixed_interval_smooth_finite
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    (a b : ℝ) (n : ℕ) :
    ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      (G : H × ℝ → Y), ContDiff ℝ ∞ G →
      ContDiff ℝ n (fun p => ∫ t, G (p,t) ∂(volume.restrict (Icc a b))) := by
  induction n with
  | zero =>
      intro Y _ _ _ G hG
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
        (fixed_interval_differentiation G hG a b x).continuousAt)
  | succ n ih =>
      intro Y _ _ _ G hG
      let I := fun p => ∫ t, G (p,t) ∂(volume.restrict (Icc a b))
      have hdI : fderiv ℝ I =
          fun p => ∫ t, parameterDerivative G (p,t) ∂(volume.restrict (Icc a b)) :=
        funext fun p => (fixed_interval_differentiation G hG a b p).fderiv
      change ContDiff ℝ ((n : ℕ∞) + 1) I
      refine contDiff_succ_iff_fderiv.mpr
        ⟨fun p => (fixed_interval_differentiation G hG a b p).differentiableAt,
          fun h => by simp at h, ?_⟩
      rw [hdI]
      exact ih (parameterDerivative G) (parameterDerivative_smooth G hG)

private theorem fixed_interval_smooth {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] (G : H × ℝ → ℝ) (hG : ContDiff ℝ ∞ G)
    {a b : ℝ} (hab : a ≤ b) : ContDiff ℝ ∞ (fun p => ∫ t in a..b, G (p,t)) := by
  have h : (fun p => ∫ t in a..b, G (p,t)) =
      fun p => ∫ t, G (p,t) ∂(volume.restrict (Icc a b)) := by
    funext p
    rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  rw [h, contDiff_infty]
  exact fun n => fixed_interval_smooth_finite a b n G hG

run_cmd recordBoundary "FIXED_INTERVAL_SMOOTH_END"

private def integralAxis {H : Type} (g : ℝ × H → ℝ) (a : ℝ) (p : ℝ × H) : ℝ :=
  ∫ t in a..p.1, g (t,p.2)

private theorem integralAxis_smooth {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] (g : ℝ × H → ℝ) (hg : ContDiff ℝ ∞ g) (a : ℝ) :
    ContDiff ℝ ∞ (integralAxis g a) := by
  have hx : ContDiff ℝ ∞ (fun p : (ℝ × H) × ℝ => a + (p.1.1 - a) * p.2) :=
    contDiff_const.add (((contDiff_fst.comp contDiff_fst).sub contDiff_const).mul contDiff_snd)
  have hs : ContDiff ℝ ∞ (fun p : ℝ × H => (p.1 - a) *
      ∫ u in (0:ℝ)..1, g (a + (p.1 - a) * u, p.2)) :=
    (contDiff_fst.sub contDiff_const).mul
      (fixed_interval_smooth _ (hg.comp (hx.prodMk (contDiff_snd.comp contDiff_fst))) zero_le_one)
  convert hs using 1
  funext p
  have h := intervalIntegral.smul_integral_comp_add_mul (a := (0:ℝ)) (b := 1)
    (fun t => g (t,p.2)) (p.1 - a) a
  simpa [integralAxis, smul_eq_mul] using h.symm

private theorem interval_eq_global {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ t ∉ Ioc a b, g t = 0) :
    (∫ t in a..b, g t) = ∫ t, g t := by
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero hg

private theorem primitive_vanishes_outside {g : ℝ → ℝ} {a b x : ℝ}
    (hg : ∀ t ∉ Ioc a b, g t = 0)
    (hMass : (∫ t, g t) = 0) (hx : x ∉ Icc a b) :
    (∫ t in a..x, g t) = 0 := by
  by_cases hxa : x ≤ a
  · rw [intervalIntegral.integral_of_ge hxa]
    rw [setIntegral_eq_zero_of_forall_eq_zero fun t ht => hg t (fun h => (not_lt_of_ge ht.2) h.1),
      neg_zero]
  · have hax : a ≤ x := le_of_not_ge hxa
    have hbx : b ≤ x := le_of_not_ge fun h => hx ⟨hax,h⟩
    rw [interval_eq_global hax (fun t ht => hg t (fun h => ht ⟨h.1,h.2.trans hbx⟩)), hMass]

private theorem primitive_derivative (g : ℝ → ℝ) (hg : Continuous g) (a x : ℝ) :
    HasDerivAt (fun y => ∫ t in a..y, g t) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a x)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

private def marginal {H : Type} (g : ℝ × H → ℝ) (p : H) : ℝ := ∫ t, g (t,p)

private theorem marginal_smooth {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] (g : ℝ × H → ℝ) (hg : ContDiff ℝ ∞ g)
    {a b : ℝ} (hab : a ≤ b) (h : ∀ t ∉ Ioc a b, ∀ p, g (t,p) = 0) :
    ContDiff ℝ ∞ (marginal g) := by
  have he : marginal g = fun p => ∫ t in a..b, g (t,p) :=
    funext fun p => (interval_eq_global hab (fun t ht => h t ht p)).symm
  rw [he]
  exact fixed_interval_smooth _ (hg.comp (contDiff_snd.prodMk contDiff_fst)) hab

private theorem box_fiber_integrable (g : ℝ → ℝ) (hg : Continuous g) {a b : ℝ}
    (h : ∀ t ∉ Ioc a b, g t = 0) : Integrable g := by
  apply hg.integrable_of_hasCompactSupport
  apply (isCompact_Icc : IsCompact (Icc a b)).of_isClosed_subset (isClosed_tsupport g)
  refine closure_minimal ?_ isClosed_Icc
  intro t ht
  exact Ioc_subset_Icc_self (by_contra fun h' => ht (h t h'))

private def residual {H : Type} (ψ : ℝ → ℝ) (g : ℝ × H → ℝ) (p : ℝ × H) : ℝ :=
  g p - ψ p.1 * marginal g p.2

private theorem residual_zero_integral {H : Type} (ψ : ℝ → ℝ) (g : ℝ × H → ℝ)
    (hψ : Integrable ψ) (hψMass : (∫ t, ψ t) = 1)
    (p : H) (hg : Integrable (fun t => g (t,p))) :
    (∫ t, residual ψ g (t,p)) = 0 := by
  change (∫ t, (g (t,p) - ψ t * marginal g p)) = 0
  rw [integral_sub hg (hψ.mul_const _), integral_mul_const, hψMass, one_mul]
  exact sub_self _

private theorem integralAxis_vanishes {H : Type} {K : Set H} (g : ℝ × H → ℝ)
    {a b : ℝ}
    (hg₁ : ∀ t ∉ Ioc a b, ∀ p, g (t,p) = 0)
    (hg₂ : ∀ p ∉ K, ∀ t, g (t,p) = 0)
    (hgMass : ∀ p, (∫ t, g (t,p)) = 0)
    (p : ℝ × H) (hp : p ∉ Icc a b ×ˢ K) : integralAxis g a p = 0 := by
  by_cases h : p.2 ∈ K
  · exact primitive_vanishes_outside (fun t ht => hg₁ t ht p.2) (hgMass p.2)
      (fun hx => hp ⟨hx,h⟩)
  · simp [integralAxis, hg₂ p.2 h]

run_cmd recordBoundary "ONE_COORDINATE_PRIMITIVE_END"


open scoped Matrix

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev X3 := ℝ × ℝ × ℝ

private def euclOfTriple : X3 →L[ℝ] E3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ),
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)),
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))])

private def tripleOfEucl : E3 →L[ℝ] X3 :=
  (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0).prod
    ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1).prod (PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2))

private theorem euclOfTriple_inverse (p : E3) : euclOfTriple (tripleOfEucl p) = p := by
  ext i
  fin_cases i <;> rfl

private theorem euclOfTriple_preserves_integral (f : E3 → ℝ) :
    (∫ p : X3, f (euclOfTriple p)) = ∫ p : E3, f p := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (0 : Fin 3)
  let d := MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    (@MeasurableEquiv.finTwoArrow ℝ _)
  have hd : MeasurePreserving d :=
    (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
  have de : MeasurePreserving (e.trans d) :=
    hd.comp (volume_preserving_piFinSuccAbove _ 0)
  let L := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hm : MeasurePreserving ((e.trans d).symm.trans L) :=
    (PiLp.volume_preserving_toLp (ι := Fin 3)).comp de.symm
  have he : (fun p : X3 => euclOfTriple p) = (e.trans d).symm.trans L := by
    funext p
    ext i
    fin_cases i <;> rfl
  calc
    (∫ p : X3, f (euclOfTriple p)) = ∫ p : X3, f (((e.trans d).symm.trans L) p) :=
      integral_congr_ae (ae_of_all _ (fun p => congrArg f (congrFun he p)))
    _ = ∫ p : E3, f p := hm.integral_comp' f

private theorem hasCompactSupport_of_zero_off {P : Type} [TopologicalSpace P] [T2Space P]
    {K : Set P} (hK : IsCompact K) (g : P → ℝ) (hg : ∀ p ∉ K, g p = 0) :
    HasCompactSupport g := by
  apply hK.of_isClosed_subset (isClosed_tsupport g)
  refine closure_minimal ?_ hK.isClosed
  intro p hp
  exact by_contra fun hn => hp (hg p hn)

private theorem compact_support_in_original_box (g : X3 → ℝ) {a b : ℝ}
    (hg : ∀ p ∉ Icc a b ×ˢ (Icc a b ×ˢ Icc a b), g p = 0) :
    HasCompactSupport (fun p : E3 => g (tripleOfEucl p)) := by
  let K : Set X3 := Icc a b ×ˢ (Icc a b ×ˢ Icc a b)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  apply hasCompactSupport_of_zero_off (hK.image euclOfTriple.continuous)
  intro p hp
  apply hg
  exact fun hn => hp ⟨_, hn, euclOfTriple_inverse p⟩

private theorem axis_derivative_from_line (g : E3 → ℝ) (hg : ContDiff ℝ ∞ g)
    (p v : E3) {d : ℝ} (hd : HasDerivAt (fun s : ℝ => g (p + s • v)) d 0) :
    fderiv ℝ g p v = d := by
  have hline : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add p)
  have h := ((hg.differentiable (by simp) p).hasFDerivAt).comp_hasDerivAt_of_eq 0 hline
    (by simp : p = p + (0:ℝ) • v)
  exact h.unique hd

private theorem axis_line (p : E3) (s : ℝ) (i : Fin 3) :
    tripleOfEucl (p + s • EuclideanSpace.single i 1) =
      (p 0 + if i = 0 then s else 0, p 1 + if i = 1 then s else 0,
        p 2 + if i = 2 then s else 0) := by
  fin_cases i <;> ext <;> simp [tripleOfEucl, PiLp.proj_apply]

private theorem primitive_along_line (g : ℝ → ℝ) (hg : Continuous g) (a x : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ t in a..(x+s), g t) (g x) 0 := by
  have h : HasDerivAt (fun s : ℝ => x + s) 1 0 := (hasDerivAt_id 0).const_add x
  simpa only [Function.comp_def, mul_one] using
    (primitive_derivative g hg a x).comp_of_eq 0 h (by simp)

run_cmd recordBoundary "ORIGINAL_EUCLIDEAN_HAAR_AND_COORDINATES_END"

set_option linter.unusedTactic false in
theorem zero_integral_smooth_three_density_has_a_compactly_supported_primitive :
let E3 := EuclideanSpace ℝ (Fin 3);
let μ := (volume : Measure E3);
let b := fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : E3);
∀ (f : E3 → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f → (∫ x, f x ∂μ) = 0 →
  ∃ V : Fin 3 → E3 → ℝ,
    (∀ i : Fin 3, ContDiff ℝ ∞ (V i) ∧ HasCompactSupport (V i)) ∧
    ∀ x : E3, ∑ i : Fin 3, fderiv ℝ (V i) x (b i) = f x
:= by
  intro E μ b f hf hSupport hMass
  classical
  obtain ⟨R, hR, hBox⟩ := hSupport.isBounded.subset_ball_lt 2 (0 : E3)
  let lo := -R
  let A : Set ℝ := Ioc lo R
  let B : Set ℝ := Icc lo R
  have hLo : lo ≤ R := by dsimp [lo]; linarith
  have hAB : A ⊆ B := Ioc_subset_Icc_self
  let f₀ : X3 → ℝ := fun p => f (euclOfTriple p)
  have hf₀ : ContDiff ℝ ∞ f₀ := hf.comp euclOfTriple.contDiff
  have hf₀Off (p : X3) (hp : p ∉ A ×ˢ (A ×ˢ A)) : f₀ p = 0 := by
    by_contra hn
    have hz : euclOfTriple p ∈ tsupport f :=
      subset_tsupport f (show euclOfTriple p ∈ Function.support f from hn)
    have hnorm : ‖euclOfTriple p‖ < R := by
      simpa [Metric.mem_ball, dist_zero_right] using hBox hz
    have hi (i : Fin 3) : euclOfTriple p i ∈ A := by
      have hlt := (PiLp.norm_apply_le (euclOfTriple p) i).trans_lt hnorm
      have hAbs := abs_lt.mp (show |euclOfTriple p i| < R by simpa [Real.norm_eq_abs] using hlt)
      exact ⟨hAbs.1, hAbs.2.le⟩
    exact hp ⟨hi 0, hi 1, hi 2⟩
  let m₁ := marginal f₀
  let m₂ := marginal m₁
  have hm₁ : ContDiff ℝ ∞ m₁ := marginal_smooth f₀ hf₀ hLo
    (fun t ht p => hf₀Off (t,p) (fun h => ht h.1))
  have hm₁Off (p : ℝ × ℝ) (hp : p ∉ A ×ˢ A) : m₁ p = 0 := by
    have h (t : ℝ) : f₀ (t,p) = 0 := hf₀Off (t,p) (fun hz => hp hz.2)
    simp [m₁, marginal, h]
  have hm₂ : ContDiff ℝ ∞ m₂ := marginal_smooth m₁ hm₁ hLo
    (fun t ht p => hm₁Off (t,p) (fun hz => ht hz.1))
  have hm₂Off (p : ℝ) (hp : p ∉ A) : m₂ p = 0 := by
    have h (t : ℝ) : m₁ (t,p) = 0 := hm₁Off (t,p) (fun hz => hp hz.2)
    simp [m₂, marginal, h]
  have hf₀Int : Integrable f₀ := hf₀.continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_of_zero_off (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) _
      (fun p hp => hf₀Off p (fun h => hp ⟨hAB h.1,hAB h.2.1,hAB h.2.2⟩)))
  have hm₁Int : Integrable m₁ := hm₁.continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_of_zero_off (isCompact_Icc.prod isCompact_Icc) _
      (fun p hp => hm₁Off p (fun h => hp ⟨hAB h.1,hAB h.2⟩)))
  have hm₂Mass : (∫ t, m₂ t) = 0 := calc
    (∫ t, m₂ t) = ∫ p : ℝ × ℝ, m₁ p := (integral_prod_symm _ hm₁Int).symm
    _ = ∫ p : X3, f₀ p := (integral_prod_symm _ hf₀Int).symm
    _ = ∫ x : E3, f x := euclOfTriple_preserves_integral f
    _ = 0 := hMass
  let ψb : ContDiffBump (0 : ℝ) :=
    ⟨1, 2, zero_lt_one, by norm_num⟩
  let ψ := ψb.normed (volume : Measure ℝ)
  have hψ : ContDiff ℝ ∞ ψ := ψb.contDiff_normed
  have hψMass : (∫ t, ψ t) = 1 := ψb.integral_normed
  have hψInt : Integrable ψ := ψb.integrable_normed
  have hψOff (t : ℝ) (ht : t ∉ A) : ψ t = 0 := by
    by_contra hn
    have hm : t ∈ Function.support ψ := hn
    rw [ψb.support_normed_eq] at hm
    have hAbs : |t| < R := by
      have hlt : |t| < 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hm
      exact hlt.trans hR
    exact ht ⟨(abs_lt.mp hAbs).1, (abs_lt.mp hAbs).2.le⟩

  let g₀ := residual ψ f₀
  let g₁ := residual ψ m₁
  have hg₀ : ContDiff ℝ ∞ g₀ := hf₀.sub ((hψ.comp contDiff_fst).mul (hm₁.comp contDiff_snd))
  have hg₁ : ContDiff ℝ ∞ g₁ := hm₁.sub ((hψ.comp contDiff_fst).mul (hm₂.comp contDiff_snd))
  have hg₀Axis (t : ℝ) (ht : t ∉ A) (p : ℝ × ℝ) : g₀ (t,p) = 0 := by
    change f₀ (t,p) - ψ t * m₁ p = 0
    rw [hf₀Off (t,p) (fun hz => ht hz.1), hψOff t ht, zero_mul, sub_zero]
  have hg₁Axis (t : ℝ) (ht : t ∉ A) (p : ℝ) : g₁ (t,p) = 0 := by
    change m₁ (t,p) - ψ t * m₂ p = 0
    rw [hm₁Off (t,p) (fun hz => ht hz.1), hψOff t ht, zero_mul, sub_zero]
  have hg₀Param (p : ℝ × ℝ) (hp : p ∉ A ×ˢ A) (t : ℝ) : g₀ (t,p) = 0 := by
    change f₀ (t,p) - ψ t * m₁ p = 0
    rw [hf₀Off (t,p) (fun hz => hp hz.2), hm₁Off p hp, mul_zero, sub_zero]
  have hg₁Param (p : ℝ) (hp : p ∉ A) (t : ℝ) : g₁ (t,p) = 0 := by
    change m₁ (t,p) - ψ t * m₂ p = 0
    rw [hm₁Off (t,p) (fun hz => hp hz.2), hm₂Off p hp, mul_zero, sub_zero]
  have hg₀Mass (p : ℝ × ℝ) : (∫ t, g₀ (t,p)) = 0 :=
    residual_zero_integral ψ f₀ hψInt hψMass p
      (box_fiber_integrable _ (hf₀.continuous.comp (continuous_id.prodMk continuous_const))
        (fun t ht => hf₀Off (t,p) (fun hz => ht hz.1)))
  have hg₁Mass (p : ℝ) : (∫ t, g₁ (t,p)) = 0 :=
    residual_zero_integral ψ m₁ hψInt hψMass p
      (box_fiber_integrable _ (hm₁.continuous.comp (continuous_id.prodMk continuous_const))
        (fun t ht => hm₁Off (t,p) (fun hz => ht hz.1)))
  run_tac do liftM (recordBoundary "TWO_ACTUAL_MARGINALS_AND_ZERO_FIBER_MASS")

  let u₀ := integralAxis g₀ lo
  let u₁ : X3 → ℝ := fun p => ψ p.1 * integralAxis g₁ lo p.2
  let u₂ : X3 → ℝ := fun p => ψ p.1 * ψ p.2.1 * ∫ t in lo..p.2.2, m₂ t
  have hu₂Last : ContDiff ℝ ∞ (fun x : ℝ => ∫ t in lo..x, m₂ t) := by
    let g : ℝ × ℝ → ℝ := fun p => m₂ p.1
    have hg : ContDiff ℝ ∞ g := hm₂.comp contDiff_fst
    exact (integralAxis_smooth g hg lo).comp (contDiff_id.prodMk (contDiff_const (c := (0:ℝ))))
  have hu₀ : ContDiff ℝ ∞ u₀ := integralAxis_smooth g₀ hg₀ lo
  have hu₁ : ContDiff ℝ ∞ u₁ :=
    (hψ.comp contDiff_fst).mul ((integralAxis_smooth g₁ hg₁ lo).comp contDiff_snd)
  have hu₂ : ContDiff ℝ ∞ u₂ :=
    ((hψ.comp contDiff_fst).mul (hψ.comp (contDiff_fst.comp contDiff_snd))).mul
      (hu₂Last.comp (contDiff_snd.comp contDiff_snd))
  have hu₀Off (p : X3) (hp : p ∉ B ×ˢ (B ×ˢ B)) : u₀ p = 0 :=
    integralAxis_vanishes g₀ hg₀Axis hg₀Param hg₀Mass p
      (fun h => hp ⟨h.1,hAB h.2.1,hAB h.2.2⟩)
  have hu₁Off (p : X3) (hp : p ∉ B ×ˢ (B ×ˢ B)) : u₁ p = 0 := by
    by_cases hp₁ : p.1 ∈ A
    · have hz : integralAxis g₁ lo p.2 = 0 :=
        integralAxis_vanishes g₁ hg₁Axis hg₁Param hg₁Mass p.2
          (fun h => hp ⟨hAB hp₁,h.1,hAB h.2⟩)
      simp [u₁, hz]
    · simp [u₁, hψOff _ hp₁]
  have hu₂Off (p : X3) (hp : p ∉ B ×ˢ (B ×ˢ B)) : u₂ p = 0 := by
    by_cases hp₁ : p.1 ∈ A
    · by_cases hp₂ : p.2.1 ∈ A
      · have hz := primitive_vanishes_outside hm₂Off hm₂Mass
          (x := p.2.2) (fun h => hp ⟨hAB hp₁,hAB hp₂,h⟩)
        simp [u₂, hz]
      · simp [u₂, hψOff _ hp₂]
    · simp [u₂, hψOff _ hp₁]
  let v₀ : E3 → ℝ := u₀ ∘ tripleOfEucl
  let v₁ : E3 → ℝ := u₁ ∘ tripleOfEucl
  let v₂ : E3 → ℝ := u₂ ∘ tripleOfEucl
  have hv₀ : ContDiff ℝ ∞ v₀ := hu₀.comp tripleOfEucl.contDiff
  have hv₁ : ContDiff ℝ ∞ v₁ := hu₁.comp tripleOfEucl.contDiff
  have hv₂ : ContDiff ℝ ∞ v₂ := hu₂.comp tripleOfEucl.contDiff
  refine ⟨![v₀,v₁,v₂], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨hv₀, compact_support_in_original_box u₀ hu₀Off⟩
    · exact ⟨hv₁, compact_support_in_original_box u₁ hu₁Off⟩
    · exact ⟨hv₂, compact_support_in_original_box u₂ hu₂Off⟩
  · intro p
    have hD₀ : fderiv ℝ v₀ p (b 0) = g₀ (tripleOfEucl p) := by
      apply axis_derivative_from_line v₀ hv₀ p (b 0)
      have he : (fun s : ℝ => v₀ (p + s • b 0)) =
          fun s => ∫ t in lo..(p 0+s), g₀ (t,p 1,p 2) := by
        funext s
        change integralAxis g₀ lo (tripleOfEucl (p + s • EuclideanSpace.single 0 1)) = _
        rw [axis_line]
        simp [integralAxis]
      rw [he]
      exact primitive_along_line _ (hg₀.continuous.comp (continuous_id.prodMk continuous_const))
        lo (p 0)
    have hD₁ : fderiv ℝ v₁ p (b 1) = ψ (p 0) * g₁ (p 1,p 2) := by
      apply axis_derivative_from_line v₁ hv₁ p (b 1)
      have he : (fun s : ℝ => v₁ (p + s • b 1)) =
          fun s => ψ (p 0) * ∫ t in lo..(p 1+s), g₁ (t,p 2) := by
        funext s
        change u₁ (tripleOfEucl (p + s • EuclideanSpace.single 1 1)) = _
        rw [axis_line]
        simp [u₁, integralAxis]
      rw [he]
      exact (primitive_along_line _ (hg₁.continuous.comp
        (continuous_id.prodMk continuous_const)) lo (p 1)).const_mul _
    have hD₂ : fderiv ℝ v₂ p (b 2) = ψ (p 0) * ψ (p 1) * m₂ (p 2) := by
      apply axis_derivative_from_line v₂ hv₂ p (b 2)
      have he : (fun s : ℝ => v₂ (p + s • b 2)) =
          fun s => ψ (p 0) * ψ (p 1) * ∫ t in lo..(p 2+s), m₂ t := by
        funext s
        change u₂ (tripleOfEucl (p + s • EuclideanSpace.single 2 1)) = _
        rw [axis_line]
        simp [u₂]
      rw [he]
      exact (primitive_along_line m₂ hm₂.continuous lo (p 2)).const_mul _
    rw [Fin.sum_univ_three]
    change fderiv ℝ v₀ p (b 0) + fderiv ℝ v₁ p (b 1) + fderiv ℝ v₂ p (b 2) = f p
    rw [hD₀, hD₁, hD₂]
    change (f (euclOfTriple (tripleOfEucl p)) - ψ (p 0) * m₁ (p 1,p 2)) +
      ψ (p 0) * (m₁ (p 1,p 2) - ψ (p 1) * m₂ (p 2)) + ψ (p 0) * ψ (p 1) * m₂ (p 2) = f p
    rw [euclOfTriple_inverse]
    ring

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.ZeroIntegralSmoothThreeDensityHasACompactlySupportedPrimitive
