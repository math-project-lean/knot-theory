import KnotHolonomy.ProofExecution20261113.OriginalNeumannSolutionHasAllGlobalCartesianWeakJets
import Mathlib.MeasureTheory.Function.ContinuousMapDense

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallWeakJetsHaveTheirActualInteriorDilations

open scoped BigOperators

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B1016:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_ORIGINAL_JET_AND_DENSE_CONTINUOUS_PARENT"

private abbrev X := S4StereographicMetric.E4
private abbrev b := S4StereographicMetric.basis
private abbrev B := Metric.ball (0 : X) 1
private abbrev m : Measure X := volume
private abbrev μ := m.restrict B
private abbrev LpB := Lp ℝ 2 μ
private abbrev Word := List (Fin 4)
private abbrev d (f : X → ℝ) (i : Fin 4) (x : X) := fderiv ℝ f x (b i)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private abbrev Weak (O : Set X) (v : X → ℝ) (g : Fin 4 → X → ℝ) : Prop :=
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
    ∀ j : Fin 4, (∫ x, g j x * φ x ∂(m.restrict O)) = -(∫ x, v x * d φ j x ∂(m.restrict O))

private def rho (n : ℕ) : ℝ := ((n : ℝ)+1)/((n : ℝ)+2)
private abbrev D (r : ℝ) (x : X) := r • x
private abbrev O (r : ℝ) := Metric.ball (0 : X) r⁻¹
private abbrev η (r : ℝ) := m.restrict (O r)
private abbrev volFactor (r : ℝ) := ENNReal.ofReal ((r^4)⁻¹)

private theorem rho_half (n : ℕ) : (1/2 : ℝ) ≤ rho n := by
  rw [rho,le_div_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private theorem rho_pos (n : ℕ) : 0 < rho n := (by norm_num : (0 : ℝ) < 1/2).trans_le (rho_half n)

private theorem rho_lt_one (n : ℕ) : rho n < 1 := by
  rw [rho,div_lt_one (by positivity)]
  linarith

private theorem rho_limit : Tendsto rho atTop (𝓝 1) := by
  have hm : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hm
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have he (n : ℕ) : 1 - ((n : ℝ) + 2)⁻¹ = rho n := by
    unfold rho
    field_simp
    ring
  simpa only [he,sub_zero] using hc.sub hi

private theorem dilation_preimage {r : ℝ} (hr : 0 < r) : D r ⁻¹' B = O r := by
  ext x
  change dist (r • x) 0 < 1 ↔ dist x 0 < r⁻¹
  simp only [dist_zero_right,norm_smul,Real.norm_of_nonneg hr.le]
  rw [mul_comm,← lt_div_iff₀ hr,one_div]

private theorem dilation_embedding {r : ℝ} (hr : 0 < r) : MeasurableEmbedding (D r) :=
  (Homeomorph.smulOfNeZero r hr.ne').measurableEmbedding

private theorem dilation_measure {r : ℝ} (hr : 0 < r) :
    Measure.map (D r) (η r) = volFactor r • μ := by
  have hRank : Module.finrank ℝ X = 4 := finrank_euclideanSpace_fin
  have hMap : Measure.map (D r) m = volFactor r • m := by
    simpa only [hRank,abs_of_pos (inv_pos.mpr (pow_pos hr 4))] using
      (Measure.map_addHaar_smul m hr.ne')
  have hRes := (dilation_embedding hr).restrict_map m B
  rw [dilation_preimage hr,hMap,Measure.restrict_smul] at hRes
  exact hRes.symm

private theorem restriction_le (n : ℕ) : μ ≤ η (rho n) :=
  Measure.restrict_mono (Metric.ball_subset_ball ((one_lt_inv₀ (rho_pos n)).mpr (rho_lt_one n)).le) le_rfl

private theorem transport_ae {r : ℝ} (hr : 0 < r) {f g : X → ℝ} (hfg : f =ᵐ[μ] g) :
    (fun x => f (r • x)) =ᵐ[η r] fun x => g (r • x) := by
  have hAc : Measure.map (D r) (η r) ≪ μ := by
    rw [dilation_measure hr]
    exact Measure.smul_absolutelyContinuous
  exact ae_eq_comp' (dilation_embedding hr).measurable.aemeasurable hfg hAc

private theorem scaling_integral {r : ℝ} (hr : 0 < r) (f : X → ℝ) :
    (∫ x, f (r • x) ∂(η r)) = (r^4)⁻¹ * ∫ x, f x ∂μ := by
  calc
    _ = ∫ x, f x ∂(Measure.map (D r) (η r)) := ((dilation_embedding hr).integral_map f).symm
    _ = _ := by
      rw [dilation_measure hr,integral_smul_measure,smul_eq_mul]
      rw [show (volFactor r).toReal = (r^4)⁻¹ from ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hr.le 4))]

private theorem scaling_mem {r : ℝ} (hr : 0 < r) (k : ℕ) (f : LpB) :
    MemLp (fun x => r^k * f (r • x)) 2 (η r) := by
  have h : MemLp (f : X → ℝ) 2 (Measure.map (D r) (η r)) := by
    rw [dilation_measure hr]
    exact (Lp.memLp f).smul_measure ENNReal.ofReal_ne_top
  exact (h.comp_of_map (dilation_embedding hr).measurable.aemeasurable).const_mul (r^k)

private theorem square_norm_toLp {η : Measure X} {f : X → ℝ} (hf : MemLp f 2 η) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂η := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [Real.inner_apply, hx, pow_two]

private theorem scaled_norm {η ν : Measure X} {ψ : X → X}
    (hψ : MeasurableEmbedding ψ) {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    (hMap : Measure.map ψ η = volFactor r • ν)
    {f : X → ℝ} (hf : MemLp f 2 ν)
    (hScaled : MemLp (fun x => c * f (ψ x)) 2 η) :
    ‖hScaled.toLp (fun x => c * f (ψ x))‖ =
      c * (r ^ 2)⁻¹ * (eLpNorm f 2 ν).toReal := by
  rw [← Lp.norm_toLp f hf]
  have hMapSq :
      (∫ x, f (ψ x) ^ 2 ∂η) = (r ^ 4)⁻¹ * (∫ x, f x ^ 2 ∂ν) := by
    calc
      _ = ∫ x, f x ^ 2 ∂(Measure.map ψ η) := (hψ.integral_map (fun x => f x ^ 2)).symm
      _ = _ := by
        rw [hMap, integral_smul_measure, smul_eq_mul,
          ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hr.le 4))]
  have hScaleSq : (fun x => (c * f (ψ x)) ^ 2) = fun x => c ^ 2 * f (ψ x) ^ 2 := by
    funext x
    ring
  have hInvPow : (r ^ 4)⁻¹ = ((r ^ 2)⁻¹) ^ 2 := by
    calc
      _ = ((r ^ 2) ^ 2)⁻¹ := by rw [← pow_mul]
      _ = _ := (inv_pow _ _).symm
  have hSq : ‖hScaled.toLp (fun x => c * f (ψ x))‖ ^ 2 =
      (c * (r ^ 2)⁻¹ * ‖hf.toLp f‖) ^ 2 := by
    rw [square_norm_toLp hScaled, hScaleSq, integral_const_mul, hMapSq, ← square_norm_toLp hf, hInvPow]
    ring
  have hs : 0 ≤ c * (r ^ 2)⁻¹ * ‖hf.toLp f‖ :=
    mul_nonneg (mul_nonneg hc (inv_nonneg.mpr (sq_nonneg r))) (norm_nonneg _)
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) hs).1 hSq.le)
    ((sq_le_sq₀ hs (norm_nonneg _)).1 hSq.ge)


private def largeLp (n k : ℕ) (f : LpB) : Lp ℝ 2 (η (rho n)) :=
  (scaling_mem (rho_pos n) k f).toLp (fun x => (rho n)^k * f (rho n • x))

private def returnLp (n k : ℕ) (f : LpB) : LpB :=
  ((scaling_mem (rho_pos n) k f).mono_measure (restriction_le n)).toLp
    (fun x => (rho n)^k * f (rho n • x))

private theorem large_read (n k : ℕ) (f : LpB) :
    (fun x => largeLp n k f x) =ᵐ[η (rho n)] (fun x => (rho n)^k * f (rho n • x)) :=
  (scaling_mem (rho_pos n) k f).coeFn_toLp

private theorem return_read (n k : ℕ) (f : LpB) :
    (fun x => returnLp n k f x) =ᵐ[μ] (fun x => (rho n)^k * f (rho n • x)) :=
  ((scaling_mem (rho_pos n) k f).mono_measure (restriction_le n)).coeFn_toLp

private theorem return_large (n k : ℕ) (f : LpB) :
    (fun x => returnLp n k f x) =ᵐ[μ] fun x => largeLp n k f x :=
  (return_read n k f).trans ((restriction_le n).absolutelyContinuous.ae_eq (large_read n k f)).symm

private theorem norm_large (n k : ℕ) (f : LpB) :
    ‖largeLp n k f‖ = (rho n)^k * ((rho n)^2)⁻¹ * ‖f‖ := by
  have h := scaled_norm (dilation_embedding (rho_pos n)) (rho_pos n) (pow_nonneg (rho_pos n).le k)
    (dilation_measure (rho_pos n)) (Lp.memLp f) (scaling_mem (rho_pos n) k f)
  rw [← Lp.norm_def] at h
  exact h

private theorem norm_return_le (n k : ℕ) (f : LpB) : ‖returnLp n k f‖ ≤ 4 * ‖f‖ := by
  have hBound : ‖returnLp n k f‖ ≤ ‖largeLp n k f‖ := by
    unfold returnLp largeLp
    rw [Lp.norm_toLp,Lp.norm_toLp]
    exact ENNReal.toReal_mono (scaling_mem (rho_pos n) k f).eLpNorm_lt_top.ne
      (eLpNorm_mono_measure _ (restriction_le n))
  have hinv : ((rho n)^2)⁻¹ ≤ (4 : ℝ) := by
    rw [← one_div,div_le_iff₀ (pow_pos (rho_pos n) 2)]
    have h : (1/2 : ℝ)^2 ≤ (rho n)^2 := pow_le_pow_left₀ (by norm_num) (rho_half n) 2
    nlinarith
  refine hBound.trans ?_
  rw [norm_large]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact (mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg _))
    (pow_le_one₀ (rho_pos n).le (rho_lt_one n).le)).trans hinv

private theorem return_sub (n k : ℕ) (f g : LpB) :
    returnLp n k (f-g) = returnLp n k f - returnLp n k g := by
  apply Lp.ext
  have hFg := (restriction_le n).absolutelyContinuous.ae_eq (transport_ae (rho_pos n) (Lp.coeFn_sub f g))
  filter_upwards [return_read n k (f-g),return_read n k f,return_read n k g,
    Lp.coeFn_sub (returnLp n k f) (returnLp n k g),hFg] with x h0 h1 h2 h3 h4
  rw [h0,h3]
  change (rho n)^k * (f-g) (rho n • x) = returnLp n k f x - returnLp n k g x
  rw [h4,h1,h2]
  exact mul_sub _ _ _

run_cmd recordBoundary "SAME_RESTRICTED_HAAR_SCALING_AND_L2"

private theorem weak_large (n k : ℕ) (f : LpB) (g : Fin 4 → LpB)
    (hWeak : Weak B f (fun j x => g j x)) :
    Weak (O (rho n)) (largeLp n k f) (fun j x => largeLp n (k+1) (g j) x) := by
  intro φ hφ hc hs j
  let r := rho n
  have hr : 0 < r := rho_pos n
  let H : X ≃ₜ X := Homeomorph.smulOfNeZero r hr.ne'
  let ψ (x : X) := φ (r⁻¹ • x)
  have hInv (x : X) : H.symm x = r⁻¹ • x := by
    apply H.injective
    rw [H.apply_symm_apply]
    change x = r • (r⁻¹ • x)
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have hψe : ψ = φ ∘ H.symm := funext fun x => congrArg φ (hInv x).symm
  have hInvSmooth : ContDiff ℝ ∞ (fun x : X => r⁻¹ • x) := contDiff_id.const_smul _
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp hInvSmooth
  have hψC : HasCompactSupport ψ := hψe.symm ▸ hc.comp_homeomorph H.symm
  have hψS : tsupport ψ ⊆ B := by
    rw [hψe, tsupport_comp_eq_preimage]
    intro y hy
    have hPre : H.symm y ∈ D r ⁻¹' B := by
      rw [dilation_preimage hr]
      exact hs hy
    change H (H.symm y) ∈ B at hPre
    simpa only [Homeomorph.apply_symm_apply] using hPre
  have hBack (x : X) : r⁻¹ • (r • x) = x := by
    rw [smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  have hψD (x : X) : d ψ j (r • x) = r⁻¹ * d φ j x := by
    change fderiv ℝ (fun y => φ (r⁻¹ • y)) (r • x) (b j) = _
    rw [fderiv_comp_smul,smul_apply,smul_eq_mul,hBack]
  have hCoeff : r^(k+1) * r⁻¹ = r^k := by
    rw [pow_succ,mul_assoc,mul_inv_cancel₀ hr.ne',mul_one]
  have hLRep : (∫ x, largeLp n (k+1) (g j) x * φ x ∂(η r)) =
      ∫ x, r^(k+1) * g j (r • x) * φ x ∂(η r) :=
    integral_congr_ae ((large_read n (k+1) (g j)).mul EventuallyEq.rfl)
  have hRRep : (∫ x, largeLp n k f x * d φ j x ∂(η r)) =
      ∫ x, r^k * f (r • x) * d φ j x ∂(η r) :=
    integral_congr_ae ((large_read n k f).mul EventuallyEq.rfl)
  have hL : (∫ x, r^(k+1) * g j (r • x) * φ x ∂(η r)) =
      r^(k+1) * (r^4)⁻¹ * ∫ x, g j x * ψ x ∂μ := by
    calc
      _ = ∫ x, r^(k+1) * (g j (r • x) * ψ (r • x)) ∂(η r) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          change r^(k+1) * g j (r • x) * φ x =
            r^(k+1) * (g j (r • x) * φ (r⁻¹ • (r • x)))
          rw [hBack,mul_assoc]
      _ = _ := by
        rw [integral_const_mul,scaling_integral hr (fun x => g j x * ψ x),mul_assoc]
  have hR : (∫ x, r^k * f (r • x) * d φ j x ∂(η r)) =
      r^(k+1) * (r^4)⁻¹ * ∫ x, f x * d ψ j x ∂μ := by
    calc
      _ = ∫ x, r^(k+1) * (f (r • x) * d ψ j (r • x)) ∂(η r) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          change r^k * f (r • x) * d φ j x = r^(k+1) * (f (r • x) * d ψ j (r • x))
          rw [hψD,← hCoeff]
          ring
      _ = _ := by
        rw [integral_const_mul,scaling_integral hr (fun x => f x * d ψ j x),mul_assoc]
  rw [hLRep,hRRep,hL,hR,hWeak ψ hψ hψC hψS j,mul_neg]

local instance : IsFiniteMeasure μ := ⟨by
  rw [Measure.restrict_apply_univ]
  exact measure_ball_lt_top⟩

private abbrev continuousLp (g : BoundedContinuousFunction X ℝ) : LpB :=
  BoundedContinuousFunction.toLp (E := ℝ) 2 μ ℝ g

private theorem continuous_return (k : ℕ) (g : BoundedContinuousFunction X ℝ) :
    Tendsto (fun n => returnLp n k (continuousLp g)) atTop (𝓝 (continuousLp g)) := by
  let f := continuousLp g
  let err (n : ℕ) (x : X) := (rho n)^k * g (rho n • x) - g x
  have hGL : (fun x => f x) =ᵐ[μ] g := BoundedContinuousFunction.coeFn_toLp 2 μ ℝ g
  have hSq (n : ℕ) : ‖returnLp n k f - f‖^2 = ∫ x, (err n x)^2 ∂μ := by
    let δ := returnLp n k f - f
    have hs := square_norm_toLp (Lp.memLp δ)
    rw [Lp.toLp_coeFn] at hs
    refine hs.trans (integral_congr_ae ?_)
    have hScaled := (restriction_le n).absolutelyContinuous.ae_eq (transport_ae (rho_pos n) hGL)
    filter_upwards [Lp.coeFn_sub (returnLp n k f) f,return_read n k f,hGL,hScaled] with x h0 h1 h2 h3
    change δ x = returnLp n k f x - f x at h0
    rw [h0,h1,h2,h3]
  have hSmall (n : ℕ) (x : X) : ‖err n x‖ ≤ 2 * ‖g‖ := by
    have hρk : (rho n)^k ≤ 1 := pow_le_one₀ (rho_pos n).le (rho_lt_one n).le
    have h0 : 0 ≤ (rho n)^k := pow_nonneg (rho_pos n).le _
    have ht : ‖(rho n)^k * g (rho n • x)‖ ≤ ‖g‖ := by
      rw [norm_mul,Real.norm_of_nonneg h0]
      exact (mul_le_of_le_one_left (norm_nonneg _) hρk).trans (g.norm_coe_le_norm _)
    calc
      _ ≤ ‖(rho n)^k * g (rho n • x)‖ + ‖g x‖ := norm_sub_le _ _
      _ ≤ ‖g‖ + ‖g‖ := add_le_add ht (g.norm_coe_le_norm x)
      _ = _ := (two_mul ‖g‖).symm
  have hCont (n : ℕ) : Continuous (fun x => (err n x)^2) :=
    ((continuous_const.mul (g.continuous.comp (continuous_id.const_smul (rho n)))).sub g.continuous).pow 2
  have hPoint (x : X) : Tendsto (fun n => (err n x)^2) atTop (𝓝 0) := by
    have hx : Tendsto (fun n => rho n • x) atTop (𝓝 x) := by
      simpa only [one_smul] using rho_limit.smul (tendsto_const_nhds (x := x))
    have hG : Tendsto (fun n => g (rho n • x)) atTop (𝓝 (g x)) :=
      g.continuous.continuousAt.tendsto.comp hx
    have h := (((rho_limit.pow k).mul hG).sub (tendsto_const_nhds (x := g x))).pow 2
    simpa only [err,one_pow,one_mul,sub_self,zero_pow (by decide : 2 ≠ 0)] using h
  have hInt0 : Tendsto (fun n => ∫ x, (err n x)^2 ∂μ) atTop (𝓝 0) := by
    have hL := tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ : X => (0 : ℝ))
      (fun _ => (2*‖g‖)^2) (fun n => (hCont n).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun x => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hSmall n x) 2)
      (Eventually.of_forall hPoint)
    simpa only [integral_zero] using hL
  have hNorm0 : Tendsto (fun n => ‖returnLp n k f - f‖) atTop (𝓝 0) := by
    have hsqrt : (fun n => Real.sqrt (∫ x, (err n x)^2 ∂μ)) =
        (fun n => ‖returnLp n k f - f‖) := by
      funext n
      rw [← hSq n,Real.sqrt_sq (norm_nonneg _)]
    have h : Tendsto (fun n => Real.sqrt (∫ x, (err n x)^2 ∂μ)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hInt0
    rw [hsqrt,Real.sqrt_zero] at h
    exact h
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hNorm0

private theorem strong_return (k : ℕ) (f : LpB) :
    Tendsto (fun n => returnLp n k f) atTop (𝓝 f) := by
  have hDense : DenseRange (continuousLp : (BoundedContinuousFunction X ℝ) → LpB) :=
    BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨_,⟨g,rfl⟩,hg⟩ := (Metric.mem_closure_iff.mp (hDense f)) (ε/10) (by positivity)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (continuous_return k g) (ε/2) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  let q := continuousLp g
  have hLip : dist (returnLp n k f) (returnLp n k q) ≤ 4 * dist f q := by
    rw [dist_eq_norm,dist_eq_norm,← return_sub]
    exact norm_return_le n k (f-q)
  calc
    _ ≤ dist (returnLp n k f) (returnLp n k q) + dist (returnLp n k q) f :=
      dist_triangle _ _ _
    _ ≤ 4 * dist f q + (dist (returnLp n k q) q + dist q f) :=
      add_le_add hLip (dist_triangle _ _ _)
    _ < ε := by
      have hg' : dist f q < ε/10 := hg
      have hn' : dist (returnLp n k q) q < ε/2 := hN n hn
      rw [dist_comm q f]
      linarith

theorem original_weak_jet_words_scale_to_larger_balls_and_return_strongly :
let E4 := S4StereographicMetric.E4;
  let b := S4StereographicMetric.basis;
  let d := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ u x (b i);
  let m : Measure E4 := volume;
  let B := Metric.ball (0 : E4) 1;
  let μ := m.restrict B;
  let LpB := Lp ℝ 2 μ;
  let W := fun (Ω : Set E4) (v : E4 → ℝ) (g : Fin 4 → E4 → ℝ) =>
    ∀ φ : E4 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ j : Fin 4, (∫ x : E4, g j x * φ x ∂(m.restrict Ω)) =
        -(∫ x : E4, v x * d φ j x ∂(m.restrict Ω));
  let rho := fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + 2);
  let O := fun n : ℕ => Metric.ball (0 : E4) ((rho n)⁻¹);
  let mO := fun n => m.restrict (O n);
  ∀ (N : ℕ) (Z : List (Fin 4) → LpB),
    (∀ (w : List (Fin 4)), w.length ≤ N →
      W B (Z w) (fun j x => Z (w ++ [j]) x)) →
    ∃ (A : ∀ n, List (Fin 4) → Lp ℝ 2 (mO n))
      (R : ℕ → List (Fin 4) → LpB),
      (∀ (n : ℕ) (w : List (Fin 4)), w.length ≤ N+1 →
        (fun x => A n w x) =ᵐ[mO n] fun x => (rho n)^w.length * Z w (rho n • x)) ∧
      (∀ (n : ℕ) (w : List (Fin 4)), w.length ≤ N+1 →
        (fun x => R n w x) =ᵐ[μ] fun x => A n w x) ∧
      (∀ (n : ℕ) (w : List (Fin 4)), w.length ≤ N →
        W (O n) (A n w) (fun j x => A n (w ++ [j]) x)) ∧
      (∀ (n : ℕ) (w : List (Fin 4)), w.length ≤ N+1 →
        ‖A n w‖ = (rho n)^w.length * ((rho n)^2)⁻¹ * ‖Z w‖) ∧
      ∀ (w : List (Fin 4)), w.length ≤ N+1 →
        Tendsto (fun n => R n w) atTop (𝓝 (Z w)) := by
  intro E4 b₀ d₀ m₀ B₀ μ₀ LpB₀ W₀ rho₀ O₀ mO₀ N Z hWeak
  refine ⟨fun n w => largeLp n w.length (Z w),fun n w => returnLp n w.length (Z w),
    fun n w _ => large_read n w.length (Z w),fun n w _ => return_large n w.length (Z w),
    ?_,fun n w _ => norm_large n w.length (Z w),fun w _ => strong_return w.length (Z w)⟩
  intro n w hw
  change Weak (O (rho n)) (largeLp n w.length (Z w))
    (fun j x => largeLp n (w ++ [j]).length (Z (w ++ [j])) x)
  simp only [List.length_append, List.length_singleton]
  exact weak_large n w.length (Z w) (fun j => Z (w ++ [j])) (hWeak w hw)

run_cmd recordBoundary "SAME_LARGER_BALL_WEAK_JETS_AND_STRONG_RETURN"

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallWeakJetsHaveTheirActualInteriorDilations
