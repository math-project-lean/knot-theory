import KnotHolonomy.ProofExecution20261113.OriginalFlatBesovDataHasItsActualMollifiedNeumannLift
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalFlatBesovDataHasActualStrongSmoothApproximation

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1072:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_0023bb5f6ee3_B1072_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B1072" then
    IO.FS.withFile "B1072_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"


open Metric Function
open scoped Convolution

private abbrev X := EuclideanSpace ℝ (Fin 3)
private abbrev W := X × X
private abbrev v : Measure X := volume
private abbrev m : Measure W := v.prod v
private abbrev ep (p : ℝ) := ENNReal.ofReal p
private abbrev pw (p a : ℝ) := ENNReal.ofReal (|a|^p)
private abbrev moment {α : Type*} [MeasurableSpace α] (p : ℝ) (μ : Measure α) (f : α → ℝ) :=
  ∫⁻ x, pw p (f x) ∂μ
private abbrev delta (p : ℝ) (h : X → ℝ) (a : W) :=
  (h (a.1+a.2)-h a.1) / ‖a.2‖^((p+2)/p)
private abbrev BN (p : ℝ) (h : X → ℝ) :=
  (∫⁻ x : X, pw p (h x) ∂v) +
    ∫⁻ a : W, ENNReal.ofReal (|h (a.1+a.2)-h a.1|^p / ‖a.2‖^(p+2)) ∂m

private theorem ep_one_le {p : ℝ} (hp : 2 < p) : 1 ≤ ep p := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private theorem pw_measurable (p : ℝ) : Measurable (pw p) := by fun_prop

private theorem delta_measurable (p : ℝ) {h : X → ℝ} (hh : Measurable h) :
    Measurable (delta p h) := by
  exact ((hh.comp (measurable_fst.add measurable_snd)).sub (hh.comp measurable_fst)).div
    (by change Measurable (fun a : W => ‖a.2‖^((p+2)/p)); fun_prop)

private theorem delta_power {p : ℝ} (hp : 0 < p) (h : X → ℝ) (a : W) :
    pw p (delta p h a) = ENNReal.ofReal (|h (a.1+a.2)-h a.1|^p / ‖a.2‖^(p+2)) := by
  unfold delta pw
  rw [abs_div,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg a.2) _),
    Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg a.2) _),
    ← Real.rpow_mul (norm_nonneg a.2),div_mul_cancel₀ _ hp.ne']

private theorem same_moments {p : ℝ} (hp : 0 < p) (h : X → ℝ) :
    BN p h = moment p v h + moment p m (delta p h) := by
  simp only [BN,moment,delta_power hp]

private theorem delta_sub (p : ℝ) (f g : X → ℝ) (a : W) :
    delta p (f-g) a = delta p f a - delta p g a := by
  simp only [delta,Pi.sub_apply,sub_div]
  ring

private theorem norm_moment {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 0 < p) {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ep p) μ ^ p = moment p μ f := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := μ)
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le,← ENNReal.rpow_mul,one_div_mul_cancel hp.ne',ENNReal.rpow_one]
  apply lintegral_congr
  intro x
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (f x)) hp.le

private theorem memLp_of_moment {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 0 < p) {f : α → ℝ} (hf : Measurable f)
    (h : moment p μ f < ⊤) : MemLp f (ep p) μ := by
  change eLpNorm f (ep p) μ < ⊤
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := μ)
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hf.aestronglyMeasurable,ENNReal.toReal_ofReal hp.le]
  have he : (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) = moment p μ f := by
    apply lintegral_congr
    intro x
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (f x)) hp.le
  rw [he]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) h.ne

private theorem mu_jensen {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {p : ℝ} (hp : 2 < p) {f : α → ℝ} (hf : Measurable f) :
    pw p (∫ a, f a ∂μ) ≤ moment p μ f := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  by_cases hfin : moment p μ f = ⊤
  · rw [hfin]
    exact le_top
  have hLp := memLp_of_moment hp0 hf (lt_top_iff_ne_top.mpr hfin)
  have hInt : Integrable f μ := hLp.integrable (ep_one_le hp)
  have hPow : Integrable (fun x => ‖f x‖ ^ p) μ := by
    have he := hLp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    simpa only [ep,ENNReal.toReal_ofReal hp0.le] using he
  have hJ : (∫ x, ‖f x‖ ∂μ) ^ p ≤ ∫ x, ‖f x‖ ^ p ∂μ :=
    (convexOn_rpow hp1).map_integral_le (Real.continuous_rpow_const hp0.le).continuousOn
      isClosed_Ici (Filter.Eventually.of_forall (fun x => norm_nonneg (f x))) hInt.norm hPow
  have hQ : ‖∫ x, f x ∂μ‖ ^ p ≤ ∫ x, ‖f x‖ ^ p ∂μ :=
    (Real.rpow_le_rpow (norm_nonneg _) (norm_integral_le_integral_norm f) hp0.le).trans hJ
  rw [pw,← Real.norm_eq_abs]
  exact (ENNReal.ofReal_le_ofReal hQ).trans_eq
    (by simpa only [moment,pw,Real.norm_eq_abs] using
      (ofReal_integral_eq_lintegral_ofReal hPow (Filter.Eventually.of_forall
        (fun x => Real.rpow_nonneg (norm_nonneg (f x)) p))))

private theorem jensen_then_tonelli {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [SFinite μ] {ν : Measure β} [IsProbabilityMeasure ν]
    {p : ℝ} (hp : 2 < p) {F : α × β → ℝ} (hF : Measurable F) :
    moment p μ (fun x => ∫ y, F (x,y) ∂ν) ≤
      ∫⁻ y, moment p μ (fun x => F (x,y)) ∂ν := by
  have hQ : Measurable (fun a => pw p (F a)) := (pw_measurable p).comp hF
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, pw p (F (x,y)) ∂ν ∂μ :=
      lintegral_mono (fun x => mu_jensen hp (hF.comp (measurable_const.prodMk measurable_id)))
    _ = _ := (lintegral_prod _ hQ.aemeasurable).symm.trans (lintegral_prod_symm _ hQ.aemeasurable)

run_cmd recordBoundary "EXACT_NORMALIZED_DIFFERENCE_MOMENT_AND_PROBABILITY_JENSEN_TONELLI"


private def shift (a : X) : C(X,X) := ⟨fun x => x-a,continuous_id.sub continuous_const⟩
private def shiftPair (a : X) : C(W,W) :=
  ⟨fun x => (x.1-a,x.2),(continuous_fst.sub continuous_const).prodMk continuous_snd⟩

private theorem shift_continuous : Continuous shift := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : X × X => q.2-q.1)
  fun_prop

private theorem shiftPair_continuous : Continuous shiftPair := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : X × W => (q.2.1-q.1,q.2.2))
  fun_prop

private theorem shift_preserving (a : X) : MeasurePreserving (shift a) v v := by
  simpa only [shift,ContinuousMap.coe_mk,sub_eq_add_neg] using measurePreserving_add_right v (-a)

private theorem shiftPair_preserving (a : X) : MeasurePreserving (shiftPair a) m m :=
  (shift_preserving a).prod (MeasurePreserving.id v)

private theorem shift_zero (x : X) : shift 0 x = x := sub_zero x

private theorem shiftPair_zero (x : W) : shiftPair 0 x = x :=
  Prod.ext (sub_zero _) rfl

private theorem moment_shift_invariant {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {t : α → α} (ht : MeasurePreserving t μ μ)
    (p : ℝ) {f : α → ℝ} (hf : Measurable f) :
    moment p μ (fun x => f (t x)) = moment p μ f :=
  ht.lintegral_comp ((pw_measurable p).comp hf)

private theorem moment_diff_tendsto
    {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [R1Space α]
    (μ : Measure α) [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]
    {p : ℝ} (hp : 2 < p) {f : α → ℝ} (hf : MemLp f (ep p) μ)
    (T : X → C(α,α)) (hT : Continuous T)
    (hM : ∀ a, MeasurePreserving (T a) μ μ) (h0 : ∀ x, T 0 x = x) :
    Tendsto (fun a => moment p μ (fun x => f (T a x)-f x)) (𝓝 (0 : X)) (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  let _ : Fact (1 ≤ ep p) := ⟨ep_one_le hp⟩
  let fLp : Lp ℝ (ep p) μ := hf.toLp f
  let F (a : X) : Lp ℝ (ep p) μ := Lp.compMeasurePreserving (T a) (hM a) fLp
  have hCont : Continuous F :=
    continuous_const.compMeasurePreservingLp hT hM ENNReal.ofReal_ne_top
  have hF0 : F 0 = fLp := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving fLp (hM 0)] with x hx
    exact hx.trans (congrArg (fun y => fLp y) (h0 x))
  have hnorm : Tendsto (fun a => ‖F a-fLp‖) (𝓝 (0 : X)) (𝓝 (0 : ℝ)) := by
    have hN : Continuous (fun a : X => ‖F a-fLp‖) := (hCont.sub continuous_const).norm
    have he : ‖F 0 - fLp‖ = 0 := by rw [hF0,sub_self,norm_zero]
    rw [← he]
    exact hN.tendsto 0
  have hReal : Tendsto (fun a => ENNReal.ofReal (‖F a-fLp‖^p)) (𝓝 (0 : X)) (𝓝 0) := by
    let P := fun r : ℝ => ENNReal.ofReal (r^p)
    have hP : Continuous P := ENNReal.continuous_ofReal.comp (Real.continuous_rpow_const hp0.le)
    have he : P 0 = 0 := by simp only [P,Real.zero_rpow hp0.ne',ENNReal.ofReal_zero]
    rw [← he]
    change Tendsto (P ∘ fun a => ‖F a-fLp‖) (𝓝 (0 : X)) (𝓝 (P 0))
    exact (hP.tendsto 0).comp hnorm
  have hRead (a : X) : ((F a - fLp : Lp ℝ (ep p) μ) : α → ℝ) =ᵐ[μ]
      fun x => f (T a x)-f x := by
    have hLeft := (hM a).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp
    filter_upwards [Lp.coeFn_sub (F a) fLp, Lp.coeFn_compMeasurePreserving fLp (hM a),
      hLeft,hf.coeFn_toLp] with x hSub hComp hX hY
    calc
      _ = F a x - fLp x := hSub
      _ = f (T a x) - f x := congrArg₂ (·-·) (hComp.trans hX) hY
  apply hReal.congr
  intro a
  calc
    _ = ‖F a-fLp‖ₑ ^ p := by rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,ofReal_norm]
    _ = moment p μ ((F a-fLp : Lp ℝ (ep p) μ) : α → ℝ) := by
      rw [Lp.enorm_def]
      exact norm_moment hp0 (Lp.aestronglyMeasurable _)
    _ = _ := lintegral_congr_ae ((hRead a).fun_comp (pw p))

run_cmd recordBoundary "ACTUAL_STRONG_HAAR_TRANSLATIONS_IN_THE_SAME_LP_SPACES"


private structure Kernel (η : X → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ η
  nonneg : ∀ z, 0 ≤ η z
  support : tsupport η ⊆ closedBall 0 1
  normalized : (∫ z, η z ∂v) = 1

private theorem Kernel.compact {η : X → ℝ} (hη : Kernel η) : HasCompactSupport η :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hη.support

private abbrev density (η : X → ℝ) : X → ℝ≥0∞ := fun z => ENNReal.ofReal (η z)
private abbrev weight (η : X → ℝ) := v.withDensity (density η)

private theorem density_meas {η : X → ℝ} (hη : Kernel η) : Measurable (density η) :=
  ENNReal.measurable_ofReal.comp hη.smooth.continuous.measurable

private theorem probability {η : X → ℝ} (hη : Kernel η) : IsProbabilityMeasure (weight η) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hI : Integrable η v := hη.smooth.continuous.integrable_of_hasCompactSupport hη.compact
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hη.nonneg),
    hη.normalized,ENNReal.ofReal_one]

private theorem weight_unit_ball {η : X → ℝ} (hη : Kernel η) :
    ∀ᵐ z ∂weight η, ‖z‖ ≤ 1 := by
  apply (ae_withDensity_iff (μ := v) (p := fun z => ‖z‖ ≤ 1) (density_meas hη)).2
  filter_upwards with z hz
  by_contra hz'
  have hn : z ∉ closedBall (0:X) 1 := fun hm => hz' (mem_closedBall_zero_iff.mp hm)
  have he : η z = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hn (hη.support hs))
  exact hz (by rw [density,he,ENNReal.ofReal_zero])

private abbrev average (η : X → ℝ) (ε : ℝ) (h : X → ℝ) (x : X) :=
  ∫ z : X, η z * h (x - ε • z) ∂v

private theorem average_smooth {η : X → ℝ} (hη : Kernel η) {ε : ℝ} (hε : 0 < ε)
    {h : X → ℝ} (hInt : Integrable h v) : ContDiff ℝ ∞ (average η ε h) := by
  let g : X → ℝ := fun z => h (ε • z)
  let cv := η ⋆[ContinuousLinearMap.mul ℝ ℝ,v] g
  have hg : Integrable g v := hInt.comp_smul hε.ne'
  have hc : ContDiff ℝ ∞ cv :=
    hη.compact.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hη.smooth hg.locallyIntegrable
  have hf : ContDiff ℝ ∞ (fun x : X => ε⁻¹ • x)  := by
    simpa only [Pi.smul_apply,id_eq] using (ContDiff.const_smul ε⁻¹ (contDiff_id : ContDiff ℝ ∞ (id : X → X)))
  have he : average η ε h = cv ∘ (fun x : X => ε⁻¹ • x) := by
    funext x
    change (∫ z, η z * h (x-ε•z) ∂v) =
      (η ⋆[ContinuousLinearMap.mul ℝ ℝ,v] g) (ε⁻¹ • x)
    rw [convolution_mul]
    apply integral_congr_ae
    filter_upwards with z
    change η z * h (x-ε•z) = η z * h (ε • (ε⁻¹ • x-z))
    rw [smul_sub,smul_smul,mul_inv_cancel₀ hε.ne',one_smul]
  rw [he]
  exact hc.comp hf

private theorem average_support {η : X → ℝ} (hη : Kernel η) {h : X → ℝ} {ε r₀ r₁ : ℝ}
    (hε : 0 < ε) (hr : r₀+ε ≤ r₁) (hSupp : tsupport h ⊆ closedBall 0 r₀) :
    tsupport (average η ε h) ⊆ closedBall 0 r₁ := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hOut
  apply hx
  change (∫ z, η z * h (x-ε•z) ∂v) = 0
  rw [← integral_zero X]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ closedBall (0:X) 1
  · have hNot : x-ε•z ∉ closedBall (0:X) r₀ := by
      intro hm
      apply hOut
      apply mem_closedBall_zero_iff.mpr
      have hz' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
      have hsz : ‖ε • z‖ ≤ ε := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos hε]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hz' hε.le
      calc
        ‖x‖ = ‖(x-ε•z)+ε•z‖ := by rw [sub_add_cancel]
        _ ≤ ‖x-ε•z‖+‖ε•z‖ := norm_add_le _ _
        _ ≤ r₁ := (add_le_add (mem_closedBall_zero_iff.mp hm) hsz).trans hr
    have he : h (x-ε•z) = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hNot (hSupp hs))
    rw [he,mul_zero]
  · have he : η z = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hz (hη.support hs))
    rw [he,zero_mul]

private theorem weighted_shift_integrable {η : X → ℝ} (hη : Kernel η) {ε : ℝ} (hε : 0 < ε)
    {h : X → ℝ} (hInt : Integrable h v) (x : X) :
    Integrable (fun z => h (shift (ε • z) x)) (weight η) := by
  have hA : Integrable (fun a => h (x+a)) v :=
    (measurePreserving_add_left v x).integrable_comp_of_integrable hInt
  have hS : Integrable (fun z => h (x-ε•z)) v := by
    simpa only [neg_smul,sub_eq_add_neg] using hA.comp_smul (neg_ne_zero.mpr hε.ne')
  have hB : MemLp η ⊤ v := hη.smooth.continuous.memLp_top_of_hasCompactSupport hη.compact v
  have hProd : Integrable (fun z => η z * h (x-ε•z)) v := hS.mul_of_top_right hB
  apply (integrable_withDensity_iff_integrable_smul' (density_meas hη)
    (Eventually.of_forall (fun z => ENNReal.ofReal_lt_top))).2
  simpa only [density,ENNReal.toReal_ofReal (hη.nonneg _),smul_eq_mul,shift,ContinuousMap.coe_mk] using hProd

private theorem average_weighted {η : X → ℝ} (hη : Kernel η) (ε : ℝ)
    (h : X → ℝ) (x : X) :
    average η ε h x = ∫ z, h (shift (ε • z) x) ∂weight η := by
  symm
  rw [weight,integral_withDensity_eq_integral_toReal_smul (density_meas hη)
    (Eventually.of_forall (fun z => ENNReal.ofReal_lt_top))]
  simp only [density,ENNReal.toReal_ofReal (hη.nonneg _),smul_eq_mul,shift,ContinuousMap.coe_mk,average]

private theorem delta_shift_eq (p : ℝ) (h : X → ℝ) (ε : ℝ) (q : W) (z : X) :
    delta p h (shiftPair (ε • z) q) =
      (h (shift (ε • z) (q.1+q.2)) - h (shift (ε • z) q.1)) / ‖q.2‖^((p+2)/p) := by
  have he : q.1 - ε•z + q.2 = q.1 + q.2 - ε•z := by abel
  simp only [delta,shift,shiftPair,ContinuousMap.coe_mk,he]

private theorem weighted_delta_integrable {η : X → ℝ} (hη : Kernel η) {ε : ℝ} (hε : 0 < ε)
    (p : ℝ) {h : X → ℝ} (hInt : Integrable h v) (q : W) :
    Integrable (fun z => delta p h (shiftPair (ε • z) q)) (weight η) := by
  simp only [delta_shift_eq]
  exact ((weighted_shift_integrable hη hε hInt (q.1+q.2)).sub
    (weighted_shift_integrable hη hε hInt q.1)).div_const _

private theorem average_delta {η : X → ℝ} (hη : Kernel η) {ε : ℝ} (hε : 0 < ε)
    (p : ℝ) {h : X → ℝ} (hInt : Integrable h v) (q : W) :
    delta p (average η ε h) q = ∫ z, delta p h (shiftPair (ε • z) q) ∂weight η := by
  rw [delta,average_weighted hη ε h,average_weighted hη ε h]
  rw [← integral_sub (weighted_shift_integrable hη hε hInt (q.1+q.2)) (weighted_shift_integrable hη hε hInt q.1)]
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with z
  exact (delta_shift_eq p h ε q z).symm

private theorem subtract_average {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ) (c : ℝ) :
    (∫ z, f z ∂μ) - c = ∫ z, (f z-c) ∂μ := by
  rw [integral_sub hf (integrable_const c)]
  simp only [integral_const,probReal_univ,one_smul]

run_cmd recordBoundary "SAME_B1042_KERNEL_GIVES_SMOOTH_SUPPORTED_CONVOLUTION_AND_POINTWISE_DIFFERENCE"


private theorem approximate_by_shifts
    {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [R1Space α]
    (μ : Measure α) [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ] [SFinite μ]
    {p : ℝ} (hp : 2 < p) {f : α → ℝ} (hf : Measurable f) (hfLp : MemLp f (ep p) μ)
    (T : X → C(α,α)) (hT : Continuous T)
    (hJoint : Continuous (fun q : α × X => T q.2 q.1))
    (hM : ∀ a, MeasurePreserving (T a) μ μ) (h0 : ∀ x, T 0 x = x)
    {η : X → ℝ} (hη : Kernel η) (ε : ℕ → ℝ) (hεpos : ∀ n, 0 < ε n)
    (hε : Tendsto ε atTop (𝓝 0)) (u : ℕ → α → ℝ)
    (hRead : ∀ n x, u n x = ∫ z, f (T (ε n • z) x) ∂weight η)
    (hInt : ∀ n x, Integrable (fun z => f (T (ε n • z) x)) (weight η)) :
    (∀ n, moment p μ (u n) ≤ moment p μ f) ∧
      Tendsto (fun n => moment p μ (u n-f)) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (weight η) := probability hη
  have hF (n : ℕ) : Measurable (fun q : α × X => f (T (ε n • q.2) q.1)) :=
    hf.comp (hJoint.measurable.comp (by
      have h : Continuous (fun q : α × X => (q.1,ε n • q.2)) := by fun_prop
      exact h.measurable))
  have hInv (a : X) : moment p μ (fun x => f (T a x)) = moment p μ f :=
    moment_shift_invariant (hM a) p hf
  constructor
  · intro n
    have hAvg : u n = fun x => ∫ z, f (T (ε n • z) x) ∂weight η := funext (hRead n)
    rw [hAvg]
    calc
      _ ≤ ∫⁻ z, moment p μ (fun x => f (T (ε n • z) x)) ∂weight η := jensen_then_tonelli hp (hF n)
      _ = _ := by simp only [hInv,lintegral_const,measure_univ,mul_one]
  · have hErr (n : ℕ) : moment p μ (u n-f) ≤
        ∫⁻ z, moment p μ (fun x => f (T (ε n • z) x)-f x) ∂weight η := by
      have hEq : u n-f = fun x => ∫ z, f (T (ε n • z) x)-f x ∂weight η := by
        funext x
        change u n x - f x = _
        exact (congrArg (fun a : ℝ => a-f x) (hRead n x)).trans (subtract_average (hInt n x) (f x))
      rw [hEq]
      exact jensen_then_tonelli hp ((hF n).sub (hf.comp measurable_fst))
    have hStrong := moment_diff_tendsto μ hp hfLp T hT hM h0
    apply ENNReal.tendsto_nhds_zero.2
    intro d hd
    obtain ⟨r,hr,hsmall⟩ := Metric.mem_nhds_iff.mp (ENNReal.tendsto_nhds_zero.1 hStrong d hd)
    filter_upwards [hε.eventually (gt_mem_nhds hr)] with n hn
    apply (hErr n).trans
    calc
      _ ≤ ∫⁻ _ : X, d ∂weight η := by
        apply lintegral_mono_ae
        filter_upwards [weight_unit_ball hη] with z hz
        have hnorm : ‖ε n • z‖ ≤ ε n := by
          rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hεpos n)]
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hz (hεpos n).le
        exact hsmall (mem_ball_zero_iff.mpr (hnorm.trans_lt hn))
      _ = _ := by rw [lintegral_const,measure_univ,mul_one]

private abbrev width (r₀ r₁ : ℝ) (n : ℕ) := (r₁-r₀) / ((n : ℝ)+2)

private theorem width_pos {r₀ r₁ : ℝ} (hr : r₀ < r₁) (n : ℕ) : 0 < width r₀ r₁ n :=
  div_pos (sub_pos.mpr hr) (by positivity)

private theorem width_support {r₀ r₁ : ℝ} (hr : r₀ < r₁) (n : ℕ) : r₀ + width r₀ r₁ n ≤ r₁ := by
  have hlt : width r₀ r₁ n < r₁-r₀ := (div_lt_iff₀ (by positivity)).2 (by
    have hn : (1:ℝ) < (n:ℝ)+2 := by
      have h0 : (0:ℝ) ≤ (n:ℝ) := by positivity
      linarith only [h0]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hn (sub_pos.mpr hr))
  linarith only [hlt]

private theorem width_zero (r₀ r₁ : ℝ) : Tendsto (width r₀ r₁) atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right atTop (2:ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop (r₁-r₀)

private theorem flat_approximation {p : ℝ} (hp : 2 < p) {η : X → ℝ} (hη : Kernel η)
    {r₀ r₁ : ℝ} (hr : r₀ < r₁) {h : X → ℝ} (hh : Measurable h)
    (hSupp : tsupport h ⊆ closedBall 0 r₀) (hBN : BN p h < ⊤) :
    let u := fun n => average η (width r₀ r₁ n) h;
    (∀ n, ContDiff ℝ ∞ (u n) ∧ tsupport (u n) ⊆ closedBall 0 r₁ ∧ BN p (u n) ≤ BN p h) ∧
      Tendsto (fun n => BN p (u n-h)) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hN : moment p v h + moment p m (delta p h) < ⊤ := (same_moments hp0 h) ▸ hBN
  have h₁ : MemLp h (ep p) v := memLp_of_moment hp0 hh (ENNReal.add_lt_top.mp hN).1
  have h₂ : MemLp (delta p h) (ep p) m :=
    memLp_of_moment hp0 (delta_measurable p hh) (ENNReal.add_lt_top.mp hN).2
  have hL1 : Integrable h v := memLp_one_iff_integrable.mp (h₁.mono_exponent_of_measure_support_ne_top
    (s := closedBall 0 r₀) (fun x hx => image_eq_zero_of_notMem_tsupport (fun hs => hx (hSupp hs)))
    (isCompact_closedBall (0:X) r₀).measure_lt_top.ne (ep_one_le hp))
  let ε := width r₀ r₁
  let u := fun n => average η (ε n) h
  have hpε (n : ℕ) : 0 < ε n := width_pos hr n
  have hj₁ : Continuous (fun q : X × X => shift q.2 q.1) := by
    change Continuous (fun q : X × X => q.1-q.2)
    fun_prop
  have hj₂ : Continuous (fun q : W × X => shiftPair q.2 q.1) := by
    change Continuous (fun q : W × X => (q.1.1-q.2,q.1.2))
    fun_prop
  obtain ⟨hC₁,hT₁⟩ := approximate_by_shifts v hp hh h₁ shift shift_continuous hj₁ shift_preserving shift_zero
    hη ε hpε (width_zero r₀ r₁) u (fun n => average_weighted hη (ε n) h)
    (fun n => weighted_shift_integrable hη (hpε n) hL1)
  let _ : m.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure m
  obtain ⟨hC₂,hT₂⟩ := approximate_by_shifts m hp (delta_measurable p hh) h₂ shiftPair shiftPair_continuous hj₂
    shiftPair_preserving shiftPair_zero hη ε hpε (width_zero r₀ r₁) (fun n => delta p (u n))
    (fun n => average_delta hη (hpε n) p hL1) (fun n => weighted_delta_integrable hη (hpε n) p hL1)
  intro u₀
  change (∀ n, ContDiff ℝ ∞ (u n) ∧ tsupport (u n) ⊆ closedBall 0 r₁ ∧ BN p (u n) ≤ BN p h) ∧
    Tendsto (fun n => BN p (u n-h)) atTop (𝓝 0)
  constructor
  · intro n
    refine ⟨average_smooth hη (hpε n) hL1, average_support hη (hpε n) (width_support hr n) hSupp, ?_⟩
    rw [same_moments hp0 (u n),same_moments hp0 h]
    exact add_le_add (hC₁ n) (hC₂ n)
  · have hSum := hT₁.add hT₂
    simp only [add_zero] at hSum
    apply hSum.congr
    intro n
    rw [same_moments hp0 (u n-h)]
    exact congrArg (fun f : W → ℝ => moment p v (u n-h) + moment p m f)
      (funext (fun x => (delta_sub p (u n) h x).symm))

run_cmd recordBoundary "SAME_SUPPORTED_SEQUENCE_CONTRACTS_AND_CONVERGES_IN_BOTH_EXACT_MOMENTS"


set_option linter.unusedTactic false in
theorem the_same_flat_Besov_data_has_supported_smooth_convolutions_converging_in_its_difference_norm :
let E3 := EuclideanSpace ℝ (Fin 3);
  let vol3 := (volume : Measure E3);
  let prodVol := vol3.prod vol3;
  ∀ p : ℝ, 2 < p →
    let BN := fun h : E3 → ℝ =>
      (∫⁻ x : E3, ENNReal.ofReal (|h x| ^ p) ∂vol3) +
      ∫⁻ a : E3 × E3, ENNReal.ofReal
        (|h (a.1 + a.2) - h a.1| ^ p / ‖a.2‖ ^ (p + 2)) ∂prodVol;
    ∃ η : E3 → ℝ, ContDiff ℝ ∞ η ∧ (∀ z, 0 ≤ η z) ∧
      tsupport η ⊆ Metric.closedBall 0 1 ∧ (∫ z, η z ∂vol3) = 1 ∧
      ∀ (r₀ r₁ : ℝ), 0 < r₀ → r₀ < r₁ →
        ∀ h : E3 → ℝ, Measurable h → tsupport h ⊆ Metric.closedBall 0 r₀ → BN h < ⊤ →
          let ε := fun n : ℕ => (r₁ - r₀) / ((n : ℝ) + 2);
          let u := fun (n : ℕ) (x : E3) =>
            ∫ z : E3, η z * h (x - ε n • z) ∂vol3;
          (∀ n, ContDiff ℝ ∞ (u n) ∧ tsupport (u n) ⊆ Metric.closedBall 0 r₁ ∧
            BN (u n) ≤ BN h) ∧
          Tendsto (fun n => BN (u n - h)) atTop (𝓝 0) := by
  intro E3 vol3 prodVol p hp BN₀
  obtain ⟨η,_,_,_,hSmooth,hNonneg,hSupport,hNormalized,_⟩ :=
    OriginalFlatBesovDataHasItsActualMollifiedNeumannLift.same_original_flat_Besov_data_has_its_mollified_bounded_normal_lift p hp
  let hη : Kernel η := ⟨hSmooth,hNonneg,hSupport,hNormalized⟩
  refine ⟨η,hSmooth,hNonneg,hSupport,hNormalized,?_⟩
  intro r₀ r₁ _ hr h hh hSupp hN
  exact flat_approximation hp hη hr hh hSupp hN


run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalFlatBesovDataHasActualStrongSmoothApproximation
