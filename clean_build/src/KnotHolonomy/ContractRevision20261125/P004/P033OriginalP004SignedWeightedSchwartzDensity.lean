import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03ScaledCutoff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff FourierTransform
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier NativeWeakJetFaithfulness

namespace KnotHolonomy.ContractRevision20261125.P004.P033OriginalP004SignedWeightedSchwartzDensity

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000



private abbrev X (d : ℕ) := NativeE d
private abbrev V (r : ℕ) := ComplexCoefficient r
private abbrev vol (d : ℕ) : Measure (X d) := volume
private abbrev Z (d r : ℕ) := Lp (V r) 2 (vol d)
private abbrev CS (d r : ℕ) := SchwartzMap (X d) (V r)
private abbrev RS (d r : ℕ) := SchwartzMap (X d) (NativeE r)

private def rho {d : ℕ} (x : X d) : ℝ := Real.sqrt (1 + ‖x‖^2)
private def weight {d : ℕ} (s : ℤ) (x : X d) : ℝ := (rho x)^s

private theorem rho_pos {d : ℕ} (x : X d) : 0 < rho x :=
  Real.sqrt_pos.2 (by positivity)

private theorem rho_smooth (d : ℕ) : ContDiff ℝ ∞ (fun x : X d => rho x) := by
  have hs : ContDiff ℝ ∞ (fun x : X d => ‖x‖^2) := by
    first | exact contDiff_norm_sq | exact contDiff_norm_sq ℝ | exact contDiff_norm_sq (𝕜 := ℝ) | fun_prop
  have hq : ContDiff ℝ ∞ (fun x : X d => 1 + ‖x‖^2) := contDiff_const.add hs
  refine contDiff_iff_contDiffAt.2 (fun x => ?_)
  have hx : 0 < (1 + ‖x‖^2 : ℝ) := by positivity
  have hS : ContDiffAt ℝ ∞ Real.sqrt (1 + ‖x‖^2) := by
    first
    | exact Real.contDiffAt_sqrt (ne_of_gt hx)
    | exact Real.contDiffAt_sqrt hx
    | exact Real.contDiffAt_sqrt (by positivity)
  exact hS.comp x hq.contDiffAt

private theorem weight_smooth (d : ℕ) (s : ℤ) :
    ContDiff ℝ ∞ (fun x : X d => weight s x) := by
  cases s with
  | ofNat n =>
    change ContDiff ℝ ∞ (fun x : X d => (rho x)^(n : ℤ))
    simpa only [zpow_natCast] using (rho_smooth d).pow n
  | negSucc n =>
    have hp : ContDiff ℝ ∞ (fun x : X d => (rho x)^(n+1)) := (rho_smooth d).pow (n+1)
    refine contDiff_iff_contDiffAt.2 (fun x => ?_)
    have he : (fun x : X d => weight (.negSucc n) x) =
        fun x : X d => ((rho x)^(n+1))⁻¹ := by
      funext x
      unfold weight
      rfl
    rw [he]
    exact hp.contDiffAt.inv (pow_ne_zero _ (ne_of_gt (rho_pos x)))

private theorem weight_even {d : ℕ} (s : ℤ) (x : X d) : weight s (-x) = weight s x := by
  simp only [weight, rho, norm_neg]

private theorem weight_mul_inv {d : ℕ} (s : ℤ) (x : X d) :
    weight s x * weight (-s) x = 1 := by
  unfold weight
  rw [← zpow_add₀ (ne_of_gt (rho_pos x)), add_neg_cancel, zpow_zero]

private def SchL2 {d r : ℕ} (f : CS d r) : Z d r := f.toLp 2 (vol d)

private theorem SchL2_ae {d r : ℕ} (f : CS d r) :
    (fun x : X d => SchL2 f x) =ᵐ[vol d] (fun x : X d => f x) :=
  f.coeFn_toLp 2 (vol d)

private theorem SchL2_add {d r : ℕ} (f g : CS d r) :
    SchL2 (f+g) = SchL2 f + SchL2 g := by
  apply Lp.ext
  filter_upwards [SchL2_ae (f+g), SchL2_ae f, SchL2_ae g, Lp.coeFn_add (SchL2 f) (SchL2 g)]
    with x hfg hf hg hout
  change SchL2 (f+g) x = (SchL2 f + SchL2 g) x
  calc
    _ = f x + g x := hfg
    _ = SchL2 f x + SchL2 g x := (congrArg₂ (fun a b : V r => a+b) hf hg).symm
    _ = _ := hout.symm

private theorem SchL2_smul {d r : ℕ} (c : ℝ) (f : CS d r) :
    SchL2 (c • f) = c • SchL2 f := by
  apply Lp.ext
  filter_upwards [SchL2_ae (c • f), SchL2_ae f, Lp.coeFn_smul c (SchL2 f)]
    with x hcf hf hout
  change SchL2 (c • f) x = (c • SchL2 f) x
  calc
    _ = c • f x := hcf
    _ = c • SchL2 f x := (congrArg (fun a : V r => c • a) hf).symm
    _ = _ := hout.symm

private def JS (d r : ℕ) : CS d r →L[ℝ] CS d r :=
  (conjugateSchwartz d r).comp (reflectionSchwartz d r)

private def JL (d r : ℕ) : Z d r →L[ℝ] Z d r :=
  (coefficientConjugateL2 d r).comp (reflectionL2 d r).toContinuousLinearMap

private theorem JS_apply {d r : ℕ} (f : CS d r) (x : X d) :
    JS d r f x = coefficientConjugate r (f (-x)) := rfl

private theorem coeff_conj_twice (r : ℕ) (v : V r) :
    coefficientConjugate r (coefficientConjugate r v) = v := by
  ext j
  rw [coefficientConjugate_apply, coefficientConjugate_apply, star_star]

private theorem JS_twice {d r : ℕ} (f : CS d r) : JS d r (JS d r f) = f := by
  ext x : 1
  simp only [JS_apply, neg_neg, coeff_conj_twice]

private theorem SchL2_JS {d r : ℕ} (f : CS d r) : SchL2 (JS d r f) = JL d r (SchL2 f) := by
  change (conjugateSchwartz d r (reflectionSchwartz d r f)).toLp 2 (vol d) =
    coefficientConjugateL2 d r (reflectionL2 d r (f.toLp 2 (vol d)))
  rw [reflectionSchwartz_toLp, conjugateSchwartz_toLp]

private theorem JS_mul_even {d r : ℕ} (b : X d → ℝ) (he : ∀ x, b (-x) = b x)
    (f g : CS d r) (hf : JS d r f = f) (hval : ∀ x : X d, g x = b x • f x) :
    JS d r g = g := by
  ext x : 1
  have hx : coefficientConjugate r (f (-x)) = f x :=
    (JS_apply f x).symm.trans (congrArg (fun u : CS d r => u x) hf)
  rw [JS_apply, hval (-x), hval x, he x, map_smul, hx]

private theorem SchL2_of_JS_fixed {d r : ℕ} (f : CS d r) (hf : JS d r f = f) :
    SchL2 f ∈ realSpectrum d r := by
  change JL d r (SchL2 f) = SchL2 f
  rw [← SchL2_JS, hf]

private def projectionSchwartz {d r : ℕ} (f : CS d r) : CS d r :=
  (1 / 2 : ℝ) • (f + JS d r f)

private theorem projectionSchwartz_fixed {d r : ℕ} (f : CS d r) :
    JS d r (projectionSchwartz f) = projectionSchwartz f := by
  unfold projectionSchwartz
  rw [map_smul, map_add, JS_twice, add_comm (JS d r f) f]

private def projectionL2 (d r : ℕ) : Z d r →L[ℝ] Z d r :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ + JL d r)

private theorem SchL2_projection {d r : ℕ} (f : CS d r) :
    SchL2 (projectionSchwartz f) = projectionL2 d r (SchL2 f) := by
  unfold projectionSchwartz
  rw [SchL2_smul, SchL2_add, SchL2_JS]
  rfl

private theorem projectionL2_fixes {d r : ℕ} (z : realSpectrum d r) :
    projectionL2 d r z.val = z.val := by
  have hz : JL d r z.val = z.val := z.property
  change (1/2 : ℝ) • (z.val + JL d r z.val) = z.val
  rw [hz]
  module

private theorem dense_projectedSchwartz {d r : ℕ} (z : realSpectrum d r) (η : ℝ)
    (hη : 0 < η) :
    ∃ q : CS d r, JS d r q = q ∧ ‖SchL2 q - z.val‖ < η := by
  let P := projectionL2 d r
  let δ := η / (1+‖P‖)
  have hp : 0 < 1+‖P‖ := by positivity
  have hδ : 0 < δ := div_pos hη hp
  have hD : DenseRange (fun f : CS d r => SchL2 f) :=
    SchwartzMap.denseRange_toLpCLM
      (E := X d) (F := V r) (p := (2 : ENNReal)) (μ := vol d) (by norm_num)
  obtain ⟨f,hf⟩ := Metric.denseRange_iff.mp hD z.val δ hδ
  have hn : ‖SchL2 f - z.val‖ < δ := by
    first
    | simpa only [dist_eq_norm] using hf
    | rw [← dist_eq_norm, dist_comm]; exact hf
  refine ⟨projectionSchwartz f, projectionSchwartz_fixed f, ?_⟩
  rw [SchL2_projection]
  have hpz : P z.val = z.val := projectionL2_fixes z
  change ‖P (SchL2 f) - z.val‖ < η
  calc
    _ = ‖P (SchL2 f - z.val)‖ := by rw [map_sub, hpz]
    _ ≤ ‖P‖ * ‖SchL2 f - z.val‖ := P.le_opNorm _
    _ ≤ (1+‖P‖) * ‖SchL2 f - z.val‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (1+‖P‖) * δ := mul_lt_mul_of_pos_left hn hp
    _ = η := by
      dsimp only [δ]
      field_simp [ne_of_gt hp]


private theorem compact_smul_right {d r : ℕ} (b : X d → ℝ) (f : X d → V r)
    (hf : HasCompactSupport f) : HasCompactSupport (fun x => b x • f x) := by
  apply hf.mono
  intro x hx
  by_contra hz
  have hz0 : f x = 0 := not_not.mp hz
  exact hx (by simp only [hz0, smul_zero])

private theorem compact_smul_left {d r : ℕ} (b : X d → ℝ) (f : X d → V r)
    (hb : HasCompactSupport b) : HasCompactSupport (fun x => b x • f x) := by
  apply hb.mono
  intro x hx
  by_contra hz
  have hz0 : b x = 0 := not_not.mp hz
  exact hx (by simp only [hz0, zero_smul])

private theorem oldCut_even (d : ℕ) (R : ℝ) (x : X d) :
    scaledCoreCutoff d R (-x) = scaledCoreCutoff d R x := by
  simp only [scaledCoreCutoff, smul_neg, (fixedCoreCutoff d).neg]

private def compactSpectralCut {d r : ℕ} (R : ℝ) (hR : 0 < R) (q : CS d r) : CS d r :=
  (compact_smul_left (scaledCoreCutoff d R) (fun x => q x)
      (scaledCoreCutoff_compact d R hR)).toSchwartzMap
    ((scaledCoreCutoff_contDiff d R).smul (q.smooth (⊤ : ℕ∞)))

private theorem compactSpectralCut_value {d r : ℕ} (R : ℝ) (hR : 0 < R) (q : CS d r) (x : X d) :
    compactSpectralCut R hR q x = scaledCoreCutoff d R x • q x := rfl

private theorem compactSpectralCut_compact {d r : ℕ} (R : ℝ) (hR : 0 < R) (q : CS d r) :
    HasCompactSupport (fun x : X d => compactSpectralCut R hR q x) :=
  compact_smul_left (scaledCoreCutoff d R) (fun x => q x) (scaledCoreCutoff_compact d R hR)

private theorem complexLp_diff_sq {d r : ℕ} (f g : CS d r) :
    ‖SchL2 f - SchL2 g‖^2 = ∫ x : X d, ‖f x-g x‖^2 ∂(vol d) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (SchL2 f) (SchL2 g), SchL2_ae f, SchL2_ae g] with x hx hf hg
  simpa only [hx, Pi.sub_apply, hf, hg, real_inner_self_eq_norm_sq]

private def seqCut {d r : ℕ} (q : CS d r) (k : ℕ) : CS d r :=
  compactSpectralCut ((k : ℝ) + 1) (by positivity) q

private theorem seqCut_L2_error {d r : ℕ} (q : CS d r) :
    Tendsto (fun k : ℕ => ‖SchL2 (seqCut q k) - SchL2 q‖) atTop (𝓝 0) := by
  have hi : Integrable (fun x : X d => ‖q x‖^2) (vol d) :=
    (q.memLp 2 (vol d)).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hm (k : ℕ) :
      AEStronglyMeasurable (fun x : X d => ‖seqCut q k x - q x‖^2) (vol d) :=
    (((seqCut q k).continuous.sub q.continuous).norm.pow 2).aestronglyMeasurable
  have hb (k : ℕ) (x : X d) : ‖‖seqCut q k x - q x‖^2‖ ≤ ‖q x‖^2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    let R : ℝ := (k : ℝ) + 1
    let b := scaledCoreCutoff d R x
    have he : seqCut q k x - q x = (b-1) • q x := by
      change b • q x - q x = (b-1) • q x
      rw [sub_smul, one_smul]
    rw [he,norm_smul,Real.norm_eq_abs,mul_pow]
    have hh : 0 ≤ b ∧ b ≤ 1 := scaledCoreCutoff_bounds d R x
    have hB : |b-1| ≤ 1 := abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg (b-1)) hB) (sq_nonneg ‖q x‖)
  have hzero (x : X d) :
      Tendsto (fun k : ℕ => ‖seqCut q k x - q x‖^2) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    obtain ⟨N,hN⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop N] with k hk
    have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hx : ‖x‖ ≤ (k : ℝ)+1 := by linarith
    simp only [seqCut, compactSpectralCut_value,
      scaledCoreCutoff_one d ((k : ℝ)+1) (by positivity) x hx,
      one_smul, sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  have hj := tendsto_integral_of_dominated_convergence (fun x : X d => ‖q x‖^2)
    hm hi (fun k => Eventually.of_forall (hb k)) (Eventually.of_forall hzero)
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hj
  simpa only [Function.comp_def, ← complexLp_diff_sq, integral_zero,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs

private theorem dense_compact_spectral {d r : ℕ} (z : realSpectrum d r) (η : ℝ)
    (hη : 0 < η) :
    ∃ q : CS d r, HasCompactSupport (fun x : X d => q x) ∧
      JS d r q = q ∧ ‖SchL2 q - z.val‖ < η := by
  obtain ⟨f,hf,hClose⟩ := dense_projectedSchwartz z (η / 2) (by positivity)
  have hTail : ∀ᶠ k : ℕ in atTop, ‖SchL2 (seqCut f k) - SchL2 f‖ < η / 2 :=
    (tendsto_order.1 (seqCut_L2_error f)).2 _ (by positivity)
  obtain ⟨k,hk⟩ := hTail.exists
  let R : ℝ := (k : ℝ)+1
  let q := seqCut f k
  have hq : HasCompactSupport (fun x : X d => q x) :=
    compactSpectralCut_compact R (by positivity) f
  have hfixed : JS d r q = q :=
    JS_mul_even (scaledCoreCutoff d R) (oldCut_even d R) f q hf
      (compactSpectralCut_value R (by positivity) f)
  refine ⟨q,hq,hfixed,?_⟩
  calc
    ‖SchL2 q - z.val‖ ≤ ‖SchL2 q - SchL2 f‖ + ‖SchL2 f - z.val‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < η / 2 + η / 2 := add_lt_add hk hClose
    _ = η := by ring


private def inverseWeightSchwartz {d r : ℕ} (s : ℤ) (q : CS d r)
    (hq : HasCompactSupport (fun x : X d => q x)) : CS d r :=
  (compact_smul_right (fun x : X d => weight (-s) x) (fun x : X d => q x) hq).toSchwartzMap
    ((weight_smooth d (-s)).smul (q.smooth (⊤ : ℕ∞)))

private theorem inverseWeightSchwartz_value {d r : ℕ} (s : ℤ) (q : CS d r)
    (hq : HasCompactSupport (fun x : X d => q x)) (x : X d) :
    inverseWeightSchwartz s q hq x = weight (-s) x • q x := rfl

private theorem inverseWeightSchwartz_compact {d r : ℕ} (s : ℤ) (q : CS d r)
    (hq : HasCompactSupport (fun x : X d => q x)) :
    HasCompactSupport (fun x : X d => inverseWeightSchwartz s q hq x) :=
  compact_smul_right (fun x : X d => weight (-s) x) (fun x : X d => q x) hq

private theorem coeffComplexify_realPart_half {r : ℕ} (v : V r) :
    coefficientComplexify r (coefficientRealPart r v) =
      (1 / 2 : ℝ) • (v + coefficientConjugate r v) := by
  change coefficientComplexify r (coefficientRealPart r v) =
    (1 / 2 : ℝ) • (v + ((2 : ℝ) • coefficientComplexify r (coefficientRealPart r v) - v))
  module

private theorem actual_fourier_real_inverse_of_JS_fixed {d r : ℕ}
    (g : CS d r) (hfixed : JS d r g = g) :
    ∃ f : RS d r, FourierTransform.fourier (complexifySchwartz d r f) = g := by
  let ψ : CS d r := FourierTransform.fourierInv g
  let f : RS d r := SchwartzMap.postcompCLM (coefficientRealPart r) ψ
  have hcomp : complexifySchwartz d r f =
      (1 / 2 : ℝ) • (ψ + conjugateSchwartz d r ψ) := by
    ext x : 1
    change coefficientComplexify r (coefficientRealPart r (ψ x)) =
      (1 / 2 : ℝ) • (ψ x + coefficientConjugate r (ψ x))
    exact coeffComplexify_realPart_half (ψ x)
  have hFψ : FourierTransform.fourier ψ = g := by
    change FourierTransform.fourier (FourierTransform.fourierInv g) = g
    first
    | exact FourierTransform.fourier_fourierInv_eq g
    | exact fourier_fourierInv_eq g
    | exact FourierPair.fourier_fourierInv_eq g
  have hCFψ : FourierTransform.fourier (conjugateSchwartz d r ψ) = g := by
    rw [schwartz_fourier_conjugate_reflection, hFψ]
    exact hfixed
  refine ⟨f, ?_⟩
  rw [hcomp]
  have hlin :
      FourierTransform.fourier ((1 / 2 : ℝ) • (ψ + conjugateSchwartz d r ψ)) =
        (1 / 2 : ℝ) • (FourierTransform.fourier ψ +
          FourierTransform.fourier (conjugateSchwartz d r ψ)) := by
    first
    | rw [FourierTransform.fourier_smul, FourierTransform.fourier_add]
    | rw [fourier_smul, fourier_add]
  rw [hlin, hFψ, hCFψ]
  module


theorem originalP004SignedWeightedRealSchwartz_dense
    (d r : ℕ) (s : ℤ) (z : realSpectrum d r) (η : ℝ) (hη : 0 < η) :
    let μ : Measure (NativeE d) := volume
    let w (ξ : NativeE d) : ℝ := (Real.sqrt (1 + ‖ξ‖^2)) ^ s
    let u (f : SchwartzMap (NativeE d) (NativeE r)) (ξ : NativeE d) : ComplexCoefficient r :=
      w ξ • FourierTransform.fourier (complexifySchwartz d r f) ξ
    ∃ f : SchwartzMap (NativeE d) (NativeE r),
      ∃ hU : MemLp (u f) 2 μ,
        HasCompactSupport
            (fun ξ : NativeE d => FourierTransform.fourier (complexifySchwartz d r f) ξ) ∧
          hU.toLp (u f) ∈ realSpectrum d r ∧
          ‖hU.toLp (u f) - z.val‖ < η := by
  classical
  intro μ w u
  obtain ⟨q,hC,hJ,hClose⟩ := dense_compact_spectral z η hη
  let g := inverseWeightSchwartz s q hC
  have hG : JS d r g = g :=
    JS_mul_even (fun x : X d => weight (-s) x) (weight_even (-s)) q g hJ
      (inverseWeightSchwartz_value s q hC)
  obtain ⟨f,hF⟩ := actual_fourier_real_inverse_of_JS_fixed g hG
  have huq : u f = (fun x : X d => q x) := by
    funext x
    change weight s x • FourierTransform.fourier (complexifySchwartz d r f) x = q x
    rw [hF,show g x = weight (-s) x • q x from inverseWeightSchwartz_value s q hC x,
      smul_smul,weight_mul_inv,one_smul]
  have hU : MemLp (u f) 2 μ := by
    rw [huq]
    exact q.memLp 2 (vol d)
  have hLp : hU.toLp (u f) = SchL2 q := by
    apply Lp.ext
    filter_upwards [hU.coeFn_toLp, SchL2_ae q] with x hx hq
    exact hx.trans ((congrFun huq x).trans hq.symm)
  refine ⟨f,hU,?_,?_⟩
  · rw [hF]
    exact inverseWeightSchwartz_compact s q hC
  · rw [hLp]
    exact ⟨SchL2_of_JS_fixed q hJ,hClose⟩


set_option pp.universes true
set_option pp.fullNames true
#check originalP004SignedWeightedRealSchwartz_dense
#print axioms originalP004SignedWeightedRealSchwartz_dense

end KnotHolonomy.ContractRevision20261125.P004.P033OriginalP004SignedWeightedSchwartzDensity
