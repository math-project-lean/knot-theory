import KnotHolonomy.ProofExecution20261113.S4RoundL2Projection
import KnotHolonomy.ProofExecution20261113.S4OriginalVolterraKernelConvolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open MeasureTheory Set Filter Function KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped Topology NNReal ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4SameRoundKernelSchurVolterraAction



private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B673:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_6a0aeb9eb312_B673_BOUNDARIES.log" .append (fun out => out.putStrLn message)
  else if (cwd.parent.bind fun path => path.fileName) == some "B673" then
    IO.FS.withFile "B673_RESIDENT_BOUNDARIES.log" .append (fun out => out.putStrLn message)

run_cmd recordBoundary "BEGIN"

private abbrev band : Set ℝ := Ioc 0 1
private abbrev timeMeasure (t : ℝ) : Measure ℝ := (volume : Measure ℝ).restrict (Ioo 0 t)

section General

variable {X : Type*} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F]

private abbrev MatrixOp := F →L[ℂ] F
private abbrev L2 := Lp F 2 μ

private theorem integrable_cont {Z G : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] {ν : Measure Z} [IsFiniteMeasure ν]
    [NormedAddCommGroup G] {g : Z → G} (hg : Continuous g) : Integrable g ν :=
  hg.integrable_of_hasCompactSupport (isClosed_tsupport g).isCompact

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
private theorem meas_apply {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {D : Y → F →L[ℂ] F} {f : Y → F}
    (hD : AEStronglyMeasurable D ν) (hf : AEStronglyMeasurable f ν) :
    AEStronglyMeasurable (fun y => D y (f y)) ν :=
  (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂ hD hf

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
private theorem integrable_apply {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {D : Y → F →L[ℂ] F} {f : Y → F} (hD : AEStronglyMeasurable D ν) (hf : Integrable f ν)
    {M : ℝ} (hM : ∀ᵐ y ∂ν, ‖D y‖ ≤ M) : Integrable (fun y => D y (f y)) ν := by
  apply (hf.norm.const_mul M).mono' (meas_apply hD hf.aestronglyMeasurable)
  filter_upwards [hM] with y hy
  exact ((D y).le_opNorm (f y)).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
private theorem kernel_integrable (K : X × X → F →L[ℂ] F) (hK : Continuous K)
    (x : X) (f : L2 (F := F) μ) : Integrable (fun y => K (x,y) (f y)) μ :=
  integrable_apply (hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    ((Lp.memLp f).integrable (by norm_num))
    (ae_of_all _ fun y => (⟨K,hK⟩ : ContinuousMap (X × X) (F →L[ℂ] F)).norm_coe_le_norm (x,y))

private def kernelColumn (K : X × X → F →L[ℂ] F) (hK : Continuous K)
    (f : L2 (F := F) μ) : ContinuousMap X F where
  toFun x := ∫ y, K (x,y) (f y) ∂μ
  continuous_toFun := by
    let k : ContinuousMap (X × X) (F →L[ℂ] F) := ⟨K,hK⟩
    have hf : Integrable (fun y => f y) μ := (Lp.memLp f).integrable (by norm_num)
    rw [continuous_iff_continuousAt]
    intro x
    refine continuousAt_of_dominated (bound := fun y => ‖k‖ * ‖f y‖)
      (Eventually.of_forall fun z => (kernel_integrable μ K hK z f).aestronglyMeasurable)
      (Eventually.of_forall fun z => ae_of_all _ fun y => ?_) (hf.norm.const_mul _) ?_
    · exact ((K (z,y)).le_opNorm (f y)).trans
        (mul_le_mul_of_nonneg_right (k.norm_coe_le_norm (z,y)) (norm_nonneg _))
    · exact ae_of_all _ fun y =>
        ((hK.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const).continuousAt

private theorem kernelColumn_apply (K : X × X → F →L[ℂ] F) (hK : Continuous K)
    (f : L2 (F := F) μ) (x : X) :
    kernelColumn μ K hK f x = ∫ y, K (x,y) (f y) ∂μ := rfl

private def kernelLinear (K : X × X → F →L[ℂ] F) (hK : Continuous K) :
    L2 (F := F) μ →ₗ[ℂ] L2 (F := F) μ := by
  refine (ContinuousMap.toLp 2 μ ℂ).toLinearMap.comp
    ({ toFun := kernelColumn μ K hK, map_add' := ?_, map_smul' := ?_ } : L2 μ →ₗ[ℂ] ContinuousMap X F)
  · intro f g
    ext x
    change kernelColumn μ K hK (f+g) x = kernelColumn μ K hK f x + kernelColumn μ K hK g x
    simp only [kernelColumn_apply]
    rw [← integral_add (kernel_integrable μ K hK x f) (kernel_integrable μ K hK x g)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with y hy
    simp only [hy, Pi.add_apply, map_add]
  · intro a f
    ext x
    change kernelColumn μ K hK (a • f) x = a • kernelColumn μ K hK f x
    simp only [kernelColumn_apply, ← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul a f] with y hy
    simp only [hy, Pi.smul_apply, map_smul]

omit [MetricSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [IsFiniteMeasure μ] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
private theorem lp_sq_integral (f : L2 (F := F) μ) :
    ‖f‖ ^ 2 = ∫ y, ‖f y‖ ^ 2 ∂μ := by
  have hi : 0 ≤ ∫ y, ‖f y‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hFormula := (Lp.memLp f).eLpNorm_eq_integral_rpow_norm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow] at hFormula
  rw [Lp.norm_def, hFormula, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt hi]

private theorem weighted_sq {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (w g : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (h0 : Integrable w ν)
    (h1 : Integrable (fun y => w y * g y) ν) (h2 : Integrable (fun y => w y * g y ^ 2) ν) :
    (∫ y, w y * g y ∂ν)^2 ≤ (∫ y, w y ∂ν) * (∫ y, w y * g y ^ 2 ∂ν) := by
  let a : ℝ := ∫ y, w y ∂ν
  let b : ℝ := ∫ y, w y * g y ∂ν
  let d : ℝ := ∫ y, w y * g y ^ 2 ∂ν
  have ha : 0 ≤ a := integral_nonneg hw
  change b^2 ≤ a*d
  rcases ha.eq_or_lt with ha0 | ha0
  · have hw0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hw) h0).1 ha0.symm
    have hb0 : b = 0 := by
      have heq : (fun y => w y * g y) =ᵐ[ν] (fun _ => (0 : ℝ)) := by
        filter_upwards [hw0] with y hy
        change w y = 0 at hy
        rw [hy,zero_mul]
      rw [show b = ∫ y, w y * g y ∂ν from rfl, integral_congr_ae heq, integral_zero]
    rw [← ha0,hb0]
    norm_num
  · let k := b/a
    have hp : 0 ≤ ∫ y, w y * (g y - k)^2 ∂ν :=
      integral_nonneg (fun y => mul_nonneg (hw y) (sq_nonneg _))
    have heq : (fun y => w y * (g y-k)^2) =
        (fun y => (w y*g y ^ 2 - (2*k)*(w y*g y)) + k^2*w y) := by
      funext y
      ring
    rw [heq] at hp
    change 0 ≤ ∫ y, ((fun y => w y * g y ^ 2) - (fun y => (2*k)*(w y*g y))) y +
      (fun y => k^2*w y) y ∂ν at hp
    rw [integral_add (h2.sub (h1.const_mul (2*k))) (h0.const_mul (k^2))] at hp
    simp only [Pi.sub_apply] at hp
    rw [integral_sub h2 (h1.const_mul (2*k)), integral_const_mul, integral_const_mul] at hp
    change 0 ≤ d - (2*k)*b + k^2*a at hp
    have hk : k*a = b := div_mul_cancel₀ b ha0.ne'
    have hMul := mul_nonneg ha hp
    have hIdent : a * (d - (2*k)*b + k^2*a) = a*d - b^2 := by
      rw [← hk]
      ring
    rw [hIdent] at hMul
    exact sub_nonneg.mp hMul

private theorem kernel_schur (K : X × X → F →L[ℂ] F) (hK : Continuous K)
    (r c : ℝ) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hrow : ∀ x, (∫ y, ‖K (x,y)‖ ∂μ) ≤ r)
    (hcol : ∀ y, (∫ x, ‖K (x,y)‖ ∂μ) ≤ c)
    (f : L2 (F := F) μ) :
    ‖kernelLinear μ K hK f‖ ≤ Real.sqrt (r*c) * ‖f‖ := by
  let g := kernelColumn μ K hK f
  let k : ContinuousMap (X × X) (F →L[ℂ] F) := ⟨K,hK⟩
  let W (z : X × X) := ‖K z‖
  let u (y : X) := ‖f y‖
  have hu : Integrable u μ := ((Lp.memLp f).integrable (by norm_num)).norm
  have hu2 : Integrable (fun y => u y ^ 2) μ :=
    (Lp.memLp f).integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  have hW : Continuous W := hK.norm
  have hWN (z : X × X) : 0 ≤ W z := norm_nonneg _
  have hWB (z : X × X) : W z ≤ ‖k‖ := k.norm_coe_le_norm z
  have hRow (x : X) : ‖g x‖^2 ≤ r * ∫ y, W (x,y) * u y ^ 2 ∂μ := by
    let w (y : X) := W (x,y)
    have hw : Continuous w := hW.comp (continuous_const.prodMk continuous_id)
    have h1 : Integrable (fun y => w y * u y) μ := by
      apply (hu.const_mul ‖k‖).mono' (hw.aestronglyMeasurable.mul hu.aestronglyMeasurable)
      exact ae_of_all _ fun y => by
        change ‖w y * u y‖ ≤ ‖k‖ * u y
        rw [Real.norm_of_nonneg (mul_nonneg (hWN (x,y)) (norm_nonneg (f y)))]
        exact mul_le_mul_of_nonneg_right (hWB _) (norm_nonneg _)
    have h2 : Integrable (fun y => w y * u y ^ 2) μ := by
      apply (hu2.const_mul ‖k‖).mono' (hw.aestronglyMeasurable.mul hu2.aestronglyMeasurable)
      exact ae_of_all _ fun y => by
        change ‖w y * u y ^ 2‖ ≤ ‖k‖ * u y ^ 2
        rw [Real.norm_of_nonneg (mul_nonneg (hWN (x,y)) (sq_nonneg (u y)))]
        exact mul_le_mul_of_nonneg_right (hWB _) (sq_nonneg _)
    have hNorm : ‖g x‖ ≤ ∫ y, w y*u y ∂μ := by
      change ‖∫ y, K (x,y) (f y) ∂μ‖ ≤ _
      exact (norm_integral_le_integral_norm _).trans
        (integral_mono (kernel_integrable μ K hK x f).norm h1 (fun y => (K (x,y)).le_opNorm (f y)))
    calc
      _ ≤ (∫ y, w y*u y ∂μ)^2 := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
      _ ≤ (∫ y, w y ∂μ) * (∫ y, w y*u y^2 ∂μ) :=
        weighted_sq μ w u (fun y => hWN (x,y)) (integrable_cont hw) h1 h2
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrow x)
        (integral_nonneg fun y => mul_nonneg (hWN _) (sq_nonneg _))
  let G (z : X × X) := W z * u z.2 ^ 2
  have hG : Integrable G (μ.prod μ) := by
    have hSq := hu2.comp_snd μ
    apply (hSq.const_mul ‖k‖).mono' (hW.aestronglyMeasurable.mul hSq.aestronglyMeasurable)
    exact ae_of_all _ fun z => by
      change ‖W z * u z.2 ^ 2‖ ≤ ‖k‖ * u z.2 ^ 2
      rw [Real.norm_of_nonneg (mul_nonneg (hWN z) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hWB z) (sq_nonneg _)
  have hSwap : (∫ x, ∫ y, G (x,y) ∂μ ∂μ) = ∫ y, ∫ x, G (x,y) ∂μ ∂μ :=
    integral_integral_swap hG
  have hGa (y : X) : (∫ x, G (x,y) ∂μ) ≤ c * u y ^ 2 := by
    change (∫ x, W (x,y) * u y ^ 2 ∂μ) ≤ _
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hcol y) (sq_nonneg _)
  have hGCol : Integrable (fun y => ∫ x, G (x,y) ∂μ) μ := hG.integral_prod_right
  have hGFubini : (∫ x, ∫ y, G (x,y) ∂μ ∂μ) ≤ c * ∫ y, u y ^ 2 ∂μ := by
    rw [hSwap, ← integral_const_mul]
    exact integral_mono hGCol (hu2.const_mul c) hGa
  have hA : ‖kernelLinear μ K hK f‖^2 = ∫ x, ‖g x‖^2 ∂μ := by
    change ‖ContinuousMap.toLp 2 μ ℂ g‖^2 = _
    rw [lp_sq_integral]
    exact integral_congr_ae ((ContinuousMap.coeFn_toLp μ g).fun_comp (fun v : F => ‖v‖^2))
  have hEst : ‖kernelLinear μ K hK f‖^2 ≤ r*c*‖f‖^2 := by
    rw [hA, lp_sq_integral μ f, mul_assoc]
    calc
      _ ≤ ∫ x, r * (∫ y, G (x,y) ∂μ) ∂μ :=
        integral_mono (integrable_cont (g.continuous.norm.pow 2)) (hG.integral_prod_left.const_mul r) hRow
      _ = r * (∫ x, ∫ y, G (x,y) ∂μ ∂μ) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hGFubini hr
  have hrc : 0 ≤ r*c := mul_nonneg hr hc
  have hb : 0 ≤ Real.sqrt (r*c) * ‖f‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hSq : ‖kernelLinear μ K hK f‖^2 ≤ (Real.sqrt (r*c) * ‖f‖)^2 := by
    simpa only [mul_pow,Real.sq_sqrt hrc] using hEst
  exact le_of_sq_le_sq hSq hb

private theorem band_slice {M : Type*} [TopologicalSpace M] {V : Type*} [TopologicalSpace V]
    {K : ℝ → V → M}
    (hK : ContinuousOn (fun p : ℝ × V => K p.1 p.2) {p | p.1 ∈ band})
    {t : ℝ} (ht : t ∈ band) : Continuous (K t) :=
  hK.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ht)

private theorem time_uniform {V M : Type*} [MetricSpace V] [CompactSpace V]
    [NormedAddCommGroup M] {K : ℝ → V → M}
    (hK : ContinuousOn (fun p : ℝ × V => K p.1 p.2) {p | p.1 ∈ band})
    {t : ℝ} (ht : t ∈ band) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ s ∈ band, dist s t < δ → ∀ z : V, ‖K s z - K t z‖ < ε := by
  let D : Set (ℝ × V) := Icc (t/2) 1 ×ˢ univ
  have hD : IsCompact D := isCompact_Icc.prod isCompact_univ
  have hSmall : D ⊆ {p : ℝ × V | p.1 ∈ band} := by
    intro p hp
    change p.1 ∈ Icc (t/2) 1 ∧ p.2 ∈ univ at hp
    exact ⟨(half_pos ht.1).trans_le hp.1.1,hp.1.2⟩
  obtain ⟨δ,hδ,hUniform⟩ :=
    (Metric.uniformContinuousOn_iff.mp (hD.uniformContinuousOn_of_continuous (hK.mono hSmall))) ε hε
  refine ⟨min (t/2) δ, lt_min (half_pos ht.1) hδ, ?_⟩
  intro s hs hst z
  have hstHalf : dist s t < t/2 := hst.trans_le (min_le_left _ _)
  have hsLower : t/2 ≤ s := by
    rw [Real.dist_eq] at hstHalf
    linarith [(abs_lt.mp hstHalf).1]
  have hT : (t,z) ∈ D := ⟨⟨by linarith [ht.1],ht.2⟩,mem_univ _⟩
  have hS : (s,z) ∈ D := ⟨⟨hsLower,hs.2⟩,mem_univ _⟩
  have hNear : dist (s,z) (t,z) < δ := by
    rw [Prod.dist_eq,dist_self,max_eq_left (dist_nonneg : 0 ≤ dist s t)]
    exact hst.trans_le (min_le_right _ _)
  simpa only [dist_eq_norm] using hUniform (s,z) hS (t,z) hT hNear

private theorem kernelLinear_sub (K J : X × X → F →L[ℂ] F)
    (hK : Continuous K) (hJ : Continuous J) (f : L2 (F := F) μ) :
    kernelLinear μ (fun w => K w - J w) (hK.sub hJ) f =
      kernelLinear μ K hK f - kernelLinear μ J hJ f := by
  let toL : ContinuousMap X F →L[ℂ] L2 (F := F) μ := ContinuousMap.toLp 2 μ ℂ
  change toL (kernelColumn μ (fun w => K w - J w) (hK.sub hJ) f) =
    toL (kernelColumn μ K hK f) - toL (kernelColumn μ J hJ f)
  rw [← map_sub]
  congr 1
  ext x
  change (∫ y, (K (x,y)-J (x,y)) (f y) ∂μ) =
    (∫ y, K (x,y) (f y) ∂μ) - (∫ y, J (x,y) (f y) ∂μ)
  simp only [sub_apply]
  exact integral_sub (kernel_integrable μ K hK x f) (kernel_integrable μ J hJ x f)

private theorem uniform_kernel_bound (K : X × X → F →L[ℂ] F) (hK : Continuous K)
    {B : ℝ} (hB : 0 ≤ B) (hnorm : ∀ w, ‖K w‖ ≤ B) (f : L2 (F := F) μ) :
    ‖kernelLinear μ K hK f‖ ≤ (B * μ.real univ) * ‖f‖ := by
  let R := B * μ.real univ
  have hR : 0 ≤ R := mul_nonneg hB ENNReal.toReal_nonneg
  have hBound (h : X → ℝ) (hh : Continuous h) (hN : ∀ x, h x ≤ B) :
      (∫ x, h x ∂μ) ≤ R := by
    calc
      _ ≤ ∫ _ : X, B ∂μ := integral_mono (integrable_cont hh) (integrable_const _) hN
      _ = R := by simp [R,integral_const,smul_eq_mul,mul_comm]
  have hRow (x : X) : (∫ y, ‖K (x,y)‖ ∂μ) ≤ R :=
    hBound _ (hK.norm.comp (continuous_const.prodMk continuous_id)) (fun _ => hnorm _)
  have hCol (y : X) : (∫ x, ‖K (x,y)‖ ∂μ) ≤ R :=
    hBound _ (hK.norm.comp (continuous_id.prodMk continuous_const)) (fun _ => hnorm _)
  have h := kernel_schur μ K hK R R hR hR hRow hCol f
  simpa only [← pow_two, Real.sqrt_sq hR] using h

private theorem kernel_family (P : X → F →L[ℂ] F)
    (Q : L2 (F := F) μ →L[ℂ] L2 (F := F) μ)
    (hQ : ∀ f : L2 (F := F) μ, (fun x => Q f x) =ᵐ[μ] (fun x => P x (f x)))
    (K : ℝ → X × X → F →L[ℂ] F) (r c : ℝ) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hK : ContinuousOn (fun p : ℝ × (X × X) => K p.1 p.2) {p | p.1 ∈ band})
    (hProject : ∀ t ∈ band, ∀ x y : X, (P x).comp (K t (x,y)) = K t (x,y) ∧
      (K t (x,y)).comp (P y) = K t (x,y))
    (hrow : ∀ t ∈ band, ∀ x, (∫ y, ‖K t (x,y)‖ ∂μ) ≤ r)
    (hcol : ∀ t ∈ band, ∀ y, (∫ x, ‖K t (x,y)‖ ∂μ) ≤ c) :
    ∃ A : ℝ → L2 (F := F) μ →L[ℂ] L2 (F := F) μ,
      (∀ t ∈ band, ∀ f : L2 (F := F) μ, ∃ g : ContinuousMap X F,
        (∀ x, Integrable (fun y => K t (x,y) (f y)) μ ∧
          g x = ∫ y, K t (x,y) (f y) ∂μ) ∧ ContinuousMap.toLp 2 μ ℂ g = A t f) ∧
      ContinuousOn A band ∧
      ∀ t ∈ band, ‖A t‖ ≤ Real.sqrt (r*c) ∧ (A t).comp Q = A t ∧ Q.comp (A t) = A t := by
  classical
  let A (t : ℝ) : L2 (F := F) μ →L[ℂ] L2 (F := F) μ :=
    if ht : t ∈ band then
      (kernelLinear μ (K t) (band_slice hK ht)).mkContinuous (Real.sqrt (r*c))
        (kernel_schur μ (K t) (band_slice hK ht) r c hr hc (hrow t ht) (hcol t ht))
    else 0
  have hValue (t : ℝ) (ht : t ∈ band) (f : L2 (F := F) μ) :
      A t f = ContinuousMap.toLp 2 μ ℂ (kernelColumn μ (K t) (band_slice hK ht) f) := by
    dsimp only [A]
    rw [dite_eq_left ht]
    rfl
  have hBound (t : ℝ) (ht : t ∈ band) : ‖A t‖ ≤ Real.sqrt (r*c) := by
    refine (A t).opNorm_le_bound (Real.sqrt_nonneg _) (fun f => ?_)
    rw [hValue t ht f]
    exact kernel_schur μ (K t) (band_slice hK ht) r c hr hc (hrow t ht) (hcol t ht) f
  refine ⟨A, ?_, ?_, ?_⟩
  · intro t ht f
    exact ⟨kernelColumn μ (K t) (band_slice hK ht) f,
      fun x => ⟨kernel_integrable μ (K t) (band_slice hK ht) x f, rfl⟩, (hValue t ht f).symm⟩
  · intro t ht
    refine Metric.continuousWithinAt_iff.mpr ?_
    intro ε hε
    let v : ℝ := μ.real univ
    have hv : 0 ≤ v := ENNReal.toReal_nonneg
    let η : ℝ := ε/(2*(1+v))
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨δ,hδ,hUniform⟩ := time_uniform hK ht hη
    refine ⟨δ,hδ,?_⟩
    intro s hs hst
    have hDiff : ‖A s - A t‖ ≤ η*v := by
      refine (A s - A t).opNorm_le_bound (mul_nonneg hη.le hv) (fun f => ?_)
      change ‖A s f - A t f‖ ≤ _
      rw [hValue s hs f,hValue t ht f]
      change ‖kernelLinear μ (K s) (band_slice hK hs) f -
        kernelLinear μ (K t) (band_slice hK ht) f‖ ≤ _
      rw [← kernelLinear_sub]
      exact uniform_kernel_bound μ _ _ hη.le (fun z => (hUniform s hs hst z).le) f
    rw [dist_eq_norm]
    refine hDiff.trans_lt ?_
    have hp : 0 < 2*(1+v) := by positivity
    change ε/(2*(1+v))*v < ε
    rw [div_mul_eq_mul_div,div_lt_iff₀ hp]
    nlinarith [mul_nonneg hε.le hv]
  · intro t ht
    let hKt := band_slice hK ht
    refine ⟨hBound t ht, ?_, ?_⟩
    · apply ContinuousLinearMap.ext
      intro f
      change A t (Q f) = A t f
      rw [hValue t ht (Q f), hValue t ht f]
      congr 1
      ext x
      simp only [kernelColumn_apply]
      apply integral_congr_ae
      filter_upwards [hQ f] with y hy
      rw [hy]
      exact congrArg (fun D : F →L[ℂ] F => D (f y)) (hProject t ht x y).2
    · apply ContinuousLinearMap.ext
      intro f
      change Q (A t f) = A t f
      rw [hValue t ht f]
      let g := kernelColumn μ (K t) hKt f
      let l := ContinuousMap.toLp 2 μ ℂ g
      change Q l = l
      apply Lp.ext
      have hRep : (fun x => l x) =ᵐ[μ] g := ContinuousMap.coeFn_toLp μ g
      filter_upwards [hQ l, hRep] with x hx hy
      change Q l x = l x
      rw [hx,hy]
      change P x (∫ y, K t (x,y) (f y) ∂μ) = ∫ y, K t (x,y) (f y) ∂μ
      rw [← (P x).integral_comp_comm (kernel_integrable μ (K t) hKt x f)]
      apply integral_congr_ae
      exact ae_of_all _ (fun y => congrArg (fun D : F →L[ℂ] F => D (f y)) (hProject t ht x y).1)

run_cmd recordBoundary "SHARP_SCHUR_AND_THE_SAME_TWO_PROJECTED_ENDPOINTS"


private instance finite_timeMeasure (t : ℝ) : IsFiniteMeasure (timeMeasure t) := by
  rw [timeMeasure, isFiniteMeasure_restrict]
  simp [Real.volume_Ioo]

private theorem time_band_facts {s t : ℝ} (ht : t ∈ band) (hs : s ∈ Ioo 0 t) :
    t-s ∈ band ∧ s ∈ band :=
  ⟨⟨sub_pos.mpr hs.2, (sub_le_self _ hs.1.le).trans ht.2⟩,⟨hs.1,hs.2.le.trans ht.2⟩⟩

private def interaction (K R : ℝ → X × X → F →L[ℂ] F) (t : ℝ) (w : X × X) (p : ℝ × X) :
    F →L[ℂ] F :=
  (K (t-p.1) (w.1,p.2)).comp (R p.1 (p.2,w.2))

private def convolution (K R : ℝ → X × X → F →L[ℂ] F) (t : ℝ) (w : X × X) :
    F →L[ℂ] F :=
  ∫ s, ∫ z, interaction K R t w (s,z) ∂μ ∂(timeMeasure t)

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] in
private theorem time_row_integrable
    {K : ℝ → X × X → F →L[ℂ] F}
    (hK : ContinuousOn (fun p : ℝ × (X × X) => K p.1 p.2) {p | p.1 ∈ band})
    {r : ℝ} (hRow : ∀ t ∈ band, ∀ x, (∫ y, ‖K t (x,y)‖ ∂μ) ≤ r)
    {t : ℝ} (ht : t ∈ band) (x : X) :
    Integrable (fun p : ℝ × X => ‖K (t-p.1) (x,p.2)‖) ((timeMeasure t).prod μ) := by
  have hCK : Continuous (fun p : ℝ × X => (t-p.1,(x,p.2))) := by fun_prop
  have hC : ContinuousOn (fun p : ℝ × X => ‖K (t-p.1) (x,p.2)‖) (Ioo (0:ℝ) t ×ˢ univ) :=
    (hK.comp hCK.continuousOn (fun _ hp => (time_band_facts ht hp.1).1)).norm
  have hM := hC.aestronglyMeasurable (μ := (volume : Measure ℝ).prod μ)
    (measurableSet_Ioo.prod (MeasurableSet.univ (α := X)))
  rw [← Measure.prod_restrict, Measure.restrict_univ] at hM
  apply (integrable_prod_iff hM).2
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact integrable_cont ((band_slice hK (time_band_facts ht hs).1).norm.comp
      (continuous_const.prodMk continuous_id))
  · apply (integrable_const r).mono' hM.norm.integral_prod_right'
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    simp only [norm_norm]
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact hRow (t-s) (time_band_facts ht hs).1 x

private theorem triple_integrable
    {K R : ℝ → X × X → F →L[ℂ] F}
    (hK : ContinuousOn (fun p : ℝ × (X × X) => K p.1 p.2) {p | p.1 ∈ band})
    (hR : ContinuousOn (fun p : ℝ × (X × X) => R p.1 p.2) {p | p.1 ∈ band})
    {r q : ℝ} (hr : ∀ t ∈ band, ∀ x, (∫ y, ‖K t (x,y)‖ ∂μ) ≤ r)
    (hq : ∀ t ∈ band, ∀ z, ‖R t z‖ ≤ q)
    {t : ℝ} (ht : t ∈ band) (x : X) (f : L2 (F := F) μ) :
    Integrable (fun a : (ℝ × X) × X => interaction K R t (x,a.2) a.1 (f a.2))
      (((timeMeasure t).prod μ).prod μ) := by
  let ν := (timeMeasure t).prod μ
  let V : Set ((ℝ × X) × X) := (Ioo (0 : ℝ) t ×ˢ univ) ×ˢ univ
  let D (a : (ℝ × X) × X) := interaction K R t (x,a.2) a.1
  have hCK : Continuous (fun a : (ℝ × X) × X => (t-a.1.1,(x,a.1.2))) := by fun_prop
  have hCR : Continuous (fun a : (ℝ × X) × X => (a.1.1,(a.1.2,a.2))) := by fun_prop
  have hD : ContinuousOn D V := by
    change ContinuousOn (fun a : (ℝ × X) × X =>
      (K (t-a.1.1) (x,a.1.2)).comp (R a.1.1 (a.1.2,a.2))) V
    have h1 := hK.comp hCK.continuousOn
      (fun a (ha : a ∈ V) => (time_band_facts ht ha.1.1).1)
    have h2 := hR.comp hCR.continuousOn
      (fun a (ha : a ∈ V) => (time_band_facts ht ha.1.1).2)
    exact h1.clm_comp h2
  have hm := hD.aestronglyMeasurable (μ := ((volume : Measure ℝ).prod μ).prod μ)
    ((measurableSet_Ioo.prod (MeasurableSet.univ (α := X))).prod (MeasurableSet.univ (α := X)))
  rw [← Measure.prod_restrict, ← Measure.prod_restrict, Measure.restrict_univ] at hm
  have hm' : AEStronglyMeasurable D (ν.prod μ) := hm
  have hf : Integrable (fun y => f y) μ := (Lp.memLp f).integrable (by norm_num)
  have hKnorm := time_row_integrable μ hK hr ht x
  have hMajorant : Integrable (fun a : (ℝ × X) × X => (q*‖K (t-a.1.1) (x,a.1.2)‖) * ‖f a.2‖)
      (ν.prod μ) := (hKnorm.const_mul q).mul_prod hf.norm
  apply hMajorant.mono' (meas_apply hm' hf.aestronglyMeasurable.comp_snd)
  have hDom : ∀ᵐ a : (ℝ × X) × X ∂(ν.prod μ), a.1.1 ∈ Ioo 0 t := by
    have h1 : ∀ᵐ p : ℝ × X ∂ν, p.1 ∈ Ioo 0 t := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_fst)).2
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact ae_of_all _ (fun z : X => hs)
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage (measurable_fst.comp measurable_fst))).2
    filter_upwards [h1] with p hp
    exact ae_of_all _ (fun y : X => hp)
  filter_upwards [hDom] with a ha
  exact ((K (t-a.1.1) (x,a.1.2)).le_opNorm _).trans (by
    calc
      _ ≤ ‖K (t-a.1.1) (x,a.1.2)‖ * (‖R a.1.1 (a.1.2,a.2)‖ * ‖f a.2‖) :=
        mul_le_mul_of_nonneg_left ((R a.1.1 (a.1.2,a.2)).le_opNorm _) (norm_nonneg _)
      _ ≤ ‖K (t-a.1.1) (x,a.1.2)‖ * (q * ‖f a.2‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hq _ (time_band_facts ht ha).2 _) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring)

private theorem volterra_fubini_point
    {K R : ℝ → X × X → F →L[ℂ] F}
    (hK : ContinuousOn (fun p : ℝ × (X × X) => K p.1 p.2) {p | p.1 ∈ band})
    (hR : ContinuousOn (fun p : ℝ × (X × X) => R p.1 p.2) {p | p.1 ∈ band})
    {r q : ℝ} (hr : ∀ t ∈ band, ∀ x, (∫ y, ‖K t (x,y)‖ ∂μ) ≤ r)
    (hq : ∀ t ∈ band, ∀ z, ‖R t z‖ ≤ q)
    {t : ℝ} (ht : t ∈ band) (x : X) (f : L2 (F := F) μ)
    (hPair : ∀ y : X, Integrable (interaction K R t (x,y)) ((timeMeasure t).prod μ)) :
    (∫ y, convolution μ K R t (x,y) (f y) ∂μ) =
      ∫ s, ∫ z, K (t-s) (x,z) (∫ y, R s (z,y) (f y) ∂μ) ∂μ ∂(timeMeasure t) := by
  let ν := (timeMeasure t).prod μ
  let T (p : ℝ × X) (y : X) : F := interaction K R t (x,y) p (f y)
  have hT : Integrable (Function.uncurry T) (ν.prod μ) :=
    triple_integrable μ hK hR hr hq ht x f
  calc
    _ = ∫ y, ∫ p, T p y ∂ν ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        have he : convolution μ K R t (x,y) = ∫ p, interaction K R t (x,y) p ∂ν :=
          integral_integral (hPair y)
        change convolution μ K R t (x,y) (f y) = ∫ p, T p y ∂ν
        rw [he]
        exact ContinuousLinearMap.integral_apply (hPair y) (f y)
    _ = ∫ p, ∫ y, T p y ∂μ ∂ν := (integral_integral_swap hT).symm
    _ = ∫ s, ∫ z, ∫ y, T (s,z) y ∂μ ∂μ ∂(timeMeasure t) :=
      integral_prod _ hT.integral_prod_left
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      apply integral_congr_ae
      exact ae_of_all _ fun z =>
        (K (t-s) (x,z)).integral_comp_comm
          (kernel_integrable μ (R s) (band_slice hR (time_band_facts ht hs).2) z f)

run_cmd recordBoundary "TIME_SPACE_PRODUCT_INTEGRABILITY_AND_LITERAL_FUBINI"

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
private theorem volterra_family
    (K R : ℝ → X × X → F →L[ℂ] F)
    (A B C : ℝ → L2 (F := F) μ →L[ℂ] L2 (F := F) μ)
    (r q : ℝ) (hr0 : 0 ≤ r) (hq0 : 0 ≤ q)
    (hK : ContinuousOn (fun p : ℝ × (X × X) => K p.1 p.2) {p | p.1 ∈ band})
    (hR : ContinuousOn (fun p : ℝ × (X × X) => R p.1 p.2) {p | p.1 ∈ band})
    (hReadA : ∀ t ∈ band, ∀ f : L2 (F := F) μ, ∃ g : ContinuousMap X F,
      (∀ x, Integrable (fun y => K t (x,y) (f y)) μ ∧ g x = ∫ y, K t (x,y) (f y) ∂μ) ∧
      ContinuousMap.toLp 2 μ ℂ g = A t f)
    (hReadB : ∀ t ∈ band, ∀ f : L2 (F := F) μ, ∃ g : ContinuousMap X F,
      (∀ x, Integrable (fun y => R t (x,y) (f y)) μ ∧ g x = ∫ y, R t (x,y) (f y) ∂μ) ∧
      ContinuousMap.toLp 2 μ ℂ g = B t f)
    (hReadC : ∀ t ∈ band, ∀ f : L2 (F := F) μ, ∃ g : ContinuousMap X F,
      (∀ x, Integrable (fun y => convolution μ K R t (x,y) (f y)) μ ∧
        g x = ∫ y, convolution μ K R t (x,y) (f y) ∂μ) ∧
      ContinuousMap.toLp 2 μ ℂ g = C t f)
    (hRow : ∀ t ∈ band, ∀ x, (∫ y, ‖K t (x,y)‖ ∂μ) ≤ r)
    (hRight : ∀ t ∈ band, ∀ w, ‖R t w‖ ≤ q)
    (hPair : ∀ t ∈ band, ∀ w, Integrable (interaction K R t w) ((timeMeasure t).prod μ))
    (t : ℝ) (ht : t ∈ band) (f : L2 (F := F) μ) :
    Integrable (fun s => A (t-s) (B s f)) (timeMeasure t) ∧
      C t f = ∫ s, A (t-s) (B s f) ∂(timeMeasure t) := by
  classical
  let I : Set ℝ := Ioo 0 t
  letI : LocallyCompactSpace I := (show IsOpen I from isOpen_Ioo).locallyCompactSpace
  let V : Set (ℝ × X) := {w | w.1 ∈ band}
  let rightOut (s : ℝ) (z : X) : F := ∫ y, R s (z,y) (f y) ∂μ
  have hf : Integrable (fun y => f y) μ := (Lp.memLp f).integrable (by norm_num)
  let N : ℝ := ∫ y, ‖f y‖ ∂μ
  have hN : 0 ≤ N := integral_nonneg (fun _ => norm_nonneg _)
  have hRightCont : ContinuousOn (fun w : ℝ × X => rightOut w.1 w.2) V := by
    apply continuousOn_of_dominated (bound := fun y => q*‖f y‖)
    · intro w hw
      exact (kernel_integrable μ (R w.1) (band_slice hR hw) w.2 f).aestronglyMeasurable
    · intro w hw
      exact ae_of_all _ fun y =>
        ((R w.1 (w.2,y)).le_opNorm (f y)).trans
          (mul_le_mul_of_nonneg_right (hRight w.1 hw _) (norm_nonneg _))
    · exact hf.norm.const_mul q
    · apply ae_of_all
      intro y
      have h := hR.comp
        (show Continuous (fun w : ℝ × X => (w.1,(w.2,y))) from by fun_prop).continuousOn
        (fun w (hw : w ∈ V) => hw)
      exact h.clm_apply continuousOn_const
  have hRightBound (s : ℝ) (hs : s ∈ band) (z : X) : ‖rightOut s z‖ ≤ q*N := by
    have hRInt := kernel_integrable μ (R s) (band_slice hR hs) z f
    change ‖∫ y, R s (z,y) (f y) ∂μ‖ ≤ _
    calc
      _ ≤ ∫ y, ‖R s (z,y) (f y)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, q * ‖f y‖ ∂μ := integral_mono hRInt.norm (hf.norm.const_mul q)
        (fun y => ((R s (z,y)).le_opNorm (f y)).trans
          (mul_le_mul_of_nonneg_right (hRight s hs _) (norm_nonneg _)))
      _ = _ := integral_const_mul _ _
  let col (s : ℝ) (x : X) : F :=
    ∫ z, K (t-s) (x,z) (rightOut s z) ∂μ
  have hKernelCont : Continuous (fun w : (I × X) × X =>
      K (t - (w.1.1 : ℝ)) (w.1.2,w.2)) :=
    hK.comp_continuous (show Continuous (fun w : (I × X) × X =>
      (t - (w.1.1 : ℝ),(w.1.2,w.2))) from by fun_prop)
      (fun w => (time_band_facts ht w.1.1.property).1)
  have hRightPulled : Continuous (fun w : (I × X) × X => rightOut (w.1.1 : ℝ) w.2) :=
    hRightCont.comp_continuous
      (show Continuous (fun w : (I × X) × X => ((w.1.1 : ℝ),w.2)) from by fun_prop)
      (fun w => (time_band_facts ht w.1.1.property).2)
  have hColJoint : Continuous (fun w : I × X => col (w.1 : ℝ) w.2) := by
    simpa only [col, setIntegral_univ] using
      continuous_parametric_integral_of_continuous (μ := μ)
        (hKernelCont.clm_apply hRightPulled) (s := univ) isCompact_univ
  let gCurry : ContinuousMap I (ContinuousMap X F) :=
    (⟨fun w : I × X => col (w.1 : ℝ) w.2, hColJoint⟩ : ContinuousMap (I × X) F).curry
  let G (s : ℝ) : ContinuousMap X F := if hs : s ∈ I then gCurry ⟨s,hs⟩ else 0
  have hGValue (s : ℝ) (hs : s ∈ I) (x : X) : G s x = col s x := by
    dsimp only [G]
    rw [dite_eq_left hs]
    rfl
  have hGCont : ContinuousOn G I := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun s : I => G (s : ℝ))
    have he : (fun s : I => G (s : ℝ)) = gCurry := by
      funext s
      dsimp only [G]
      rw [dite_eq_left s.property]
    rw [he]
    exact gCurry.continuous
  have hColNorm (s : ℝ) (hs : s ∈ I) (x : X) : ‖col s x‖ ≤ r * (q*N) := by
    have hrt : Continuous (rightOut s) :=
      hRightCont.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => (time_band_facts ht hs).2)
    have hkt : Continuous (fun z : X => K (t-s) (x,z)) :=
      (band_slice hK (time_band_facts ht hs).1).comp (continuous_const.prodMk continuous_id)
    have hn : Integrable (fun z : X => K (t-s) (x,z) (rightOut s z)) μ :=
      integrable_cont (hkt.clm_apply hrt)
    have hMaj : Integrable (fun z : X => ‖K (t-s) (x,z)‖ * (q*N)) μ :=
      integrable_cont (hkt.norm.mul continuous_const)
    change ‖∫ z, K (t-s) (x,z) (rightOut s z) ∂μ‖ ≤ _
    calc
      _ ≤ ∫ z, ‖K (t-s) (x,z) (rightOut s z)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ z, ‖K (t-s) (x,z)‖ * (q*N) ∂μ :=
        integral_mono hn.norm hMaj (fun z => ((K (t-s) (x,z)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hRightBound s (time_band_facts ht hs).2 z) (norm_nonneg _)))
      _ = (∫ z, ‖K (t-s) (x,z)‖ ∂μ) * (q*N) := integral_mul_const _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (hRow _ (time_band_facts ht hs).1 x) (mul_nonneg hq0 hN)
  have hGInt : Integrable G (timeMeasure t) := by
    apply (integrable_const (r*(q*N))).mono' (hGCont.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hRN : 0 ≤ r * (q*N) := mul_nonneg hr0 (mul_nonneg hq0 hN)
    exact (ContinuousMap.norm_le _ hRN).2 (fun x => by rw [hGValue s hs x]; exact hColNorm s hs x)
  run_tac do liftM (recordBoundary "ACTUAL_CONTINUOUS_TIME_INTEGRAND_FROM_ONLY_ROW_AND_RIGHT_BOUNDS")
  let toL : ContinuousMap X F →L[ℂ] L2 (F := F) μ := ContinuousMap.toLp 2 μ ℂ
  have hRep (s : ℝ) (hs : s ∈ I) : toL (G s) = A (t-s) (B s f) := by
    obtain ⟨gB,hReadB',hB⟩ := hReadB s (time_band_facts ht hs).2 f
    obtain ⟨gA,hReadA',hA⟩ := hReadA (t-s) (time_band_facts ht hs).1 (B s f)
    have hBF : (fun z : X => B s f z) =ᵐ[μ] (fun z => rightOut s z) := by
      have hAE := ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := (2 : ℝ≥0∞)) μ gB
      rw [hB] at hAE
      exact hAE.trans (ae_of_all _ (fun z => (hReadB' z).2))
    have hEq : G s = gA := by
      apply ContinuousMap.ext
      intro x
      rw [hGValue s hs x, (hReadA' x).2]
      change (∫ z, K (t-s) (x,z) (rightOut s z) ∂μ) =
        ∫ z, K (t-s) (x,z) (B s f z) ∂μ
      apply integral_congr_ae
      filter_upwards [hBF] with z hz
      rw [← hz]
    exact (congrArg toL hEq).trans hA
  have hAE : (fun s => toL (G s)) =ᵐ[timeMeasure t] (fun s => A (t-s) (B s f)) :=
    (ae_restrict_mem measurableSet_Ioo).mono hRep
  obtain ⟨gC,hReadC',hC⟩ := hReadC t ht f
  have hGC : gC = ∫ s, G s ∂(timeMeasure t) := by
    apply ContinuousMap.ext
    intro x
    rw [(hReadC' x).2]
    calc
      _ = ∫ s, col s x ∂(timeMeasure t) :=
        volterra_fubini_point μ hK hR hRow hRight ht x f (fun y => hPair t ht (x,y))
      _ = ∫ s, G s x ∂(timeMeasure t) :=
        integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono (fun s hs => (hGValue s hs x).symm))
      _ = _ := (ContinuousMap.evalCLM ℂ x).integral_comp_comm hGInt
  refine ⟨(toL.integrable_comp hGInt).congr hAE, ?_⟩
  calc
    _ = toL gC := hC.symm
    _ = toL (∫ s, G s ∂(timeMeasure t)) := congrArg toL hGC
    _ = ∫ s, toL (G s) ∂(timeMeasure t) := (toL.integral_comp_comm hGInt).symm
    _ = _ := integral_congr_ae hAE

end General

run_cmd recordBoundary "VOLTERRA_SAME_L2_ACTION_AND_BOCHNER_COMMUTATION"

local instance : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
local instance : BorelSpace S4 := S4RoundVolume.borelSpace
local instance : IsFiniteMeasure S4RoundVolume.roundVolume :=
  S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1

private def exactSchurClaim : Prop :=
    letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
    letI : BorelSpace S4 := S4RoundVolume.borelSpace;
    let μ := S4RoundVolume.roundVolume;
    letI : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1;
    let band := Ioc (0 : ℝ) 1;
    ∀ n : ℕ,
    let F := EuclideanSpace ℂ (Fin n);
    let M := F →L[ℂ] F;
    let L := Lp F 2 μ;
    let Ker := ℝ → S4 × S4 → M;
    let Op := ℝ → L →L[ℂ] L;
    let joint := fun (K : Ker) =>
      ContinuousOn (fun p : ℝ × (S4 × S4) => K p.1 p.2) {p | p.1 ∈ band};
    let read := fun (K : Ker) (A : Op) =>
      ∀ t ∈ band, ∀ f : L,
      ∃ g : ContinuousMap S4 F,
        (∀ x : S4, Integrable (fun y : S4 => K t (x,y) (f y)) μ ∧
          g x = (∫ y : S4, K t (x,y) (f y) ∂μ)) ∧
        ContinuousMap.toLp 2 μ ℂ g = A t f;
    ∀ (P : S4 → M) (hP : Continuous P) (hn : ∀ x : S4, ∀ z : F, ‖P x z‖ ≤ ‖z‖),
    let Q := S4RoundL2Projection.roundL2FieldOperator n P hP hn;
    ∀ (K : Ker) (r c : ℝ), 0 ≤ r → 0 ≤ c → joint K →
      (∀ t ∈ band, ∀ x y : S4, (P x).comp (K t (x,y)) = K t (x,y) ∧
        (K t (x,y)).comp (P y) = K t (x,y)) →
      (∀ t ∈ band, ∀ x : S4, (∫ y : S4, ‖K t (x,y)‖ ∂μ) ≤ r) →
      (∀ t ∈ band, ∀ y : S4, (∫ x : S4, ‖K t (x,y)‖ ∂μ) ≤ c) →
      ∃ A : Op, read K A ∧ ContinuousOn A band ∧
        ∀ t ∈ band, ‖A t‖ ≤ Real.sqrt (r*c) ∧ (A t).comp Q = A t ∧ Q.comp (A t) = A t

theorem round_continuous_kernels_give_exact_schur_actions_on_the_same_projected_l2 :
    exactSchurClaim := by
  unfold exactSchurClaim
  dsimp only
  intro n P hP hn K r c hr hc hK hProject hRow hCol
  exact kernel_family S4RoundVolume.roundVolume P
    (S4RoundL2Projection.roundL2FieldOperator n P hP hn)
    (S4RoundL2Projection.roundL2FieldOperator_value n P hP hn)
    K r c hr hc hK hProject hRow hCol

private def exactVolterraClaim : Prop :=
    letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
    letI : BorelSpace S4 := S4RoundVolume.borelSpace;
    let μ := S4RoundVolume.roundVolume;
    letI : IsFiniteMeasure μ := S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1;
    let band := Ioc (0 : ℝ) 1;
    ∀ n : ℕ,
    let F := EuclideanSpace ℂ (Fin n);
    let M := F →L[ℂ] F;
    let L := Lp F 2 μ;
    let Ker := ℝ → S4 × S4 → M;
    let Op := ℝ → L →L[ℂ] L;
    let joint := fun (K : Ker) =>
      ContinuousOn (fun p : ℝ × (S4 × S4) => K p.1 p.2) {p | p.1 ∈ band};
    let read := fun (K : Ker) (A : Op) =>
      ∀ t ∈ band, ∀ f : L,
      ∃ g : ContinuousMap S4 F,
        (∀ x : S4, Integrable (fun y : S4 => K t (x,y) (f y)) μ ∧
          g x = (∫ y : S4, K t (x,y) (f y) ∂μ)) ∧
        ContinuousMap.toLp 2 μ ℂ g = A t f;
    let mt := fun t : ℝ => (volume : Measure ℝ).restrict (Ioo (0 : ℝ) t);
    let pair := fun (K R : Ker) (t : ℝ) (w : S4 × S4) (p : ℝ × S4) =>
      (K (t-p.1) (w.1,p.2)).comp (R p.1 (p.2,w.2));
    let join := fun (K R : Ker) (t : ℝ) (w : S4 × S4) =>
      ∫ s, ∫ z : S4, pair K R t w (s,z) ∂μ ∂(mt t);
    ∀ (K R : Ker) (A B C : Op) (a b r q : ℝ),
      0 ≤ a → 0 ≤ b → 0 ≤ r → 0 ≤ q → joint K → joint R →
      read K A → read R B → read (join K R) C →
      ContinuousOn A band → ContinuousOn B band →
      (∀ t ∈ band, ‖A t‖ ≤ a ∧ ‖B t‖ ≤ b) →
      (∀ t ∈ band, ∀ x : S4, (∫ y : S4, ‖K t (x,y)‖ ∂μ) ≤ r) →
      (∀ t ∈ band, ∀ w : S4 × S4, ‖R t w‖ ≤ q) →
      (∀ t ∈ band, ∀ w : S4 × S4, Integrable (pair K R t w) ((mt t).prod μ)) →
      ∀ t ∈ band, ∀ f : L,
        Integrable (fun s : ℝ => A (t-s) (B s f)) (mt t) ∧
        C t f = (∫ s, A (t-s) (B s f) ∂(mt t))

theorem round_space_time_volterra_kernel_composition_is_the_same_l2_action_composition :
    exactVolterraClaim := by
  unfold exactVolterraClaim
  dsimp only
  intro n K R A B C a b r q ha hb hr hq hK hR hReadA hReadB hReadC hA hB hAB hRow hRBound hPair t ht f
  exact volterra_family S4RoundVolume.roundVolume K R A B C r q hr hq hK hR
    hReadA hReadB hReadC hRow hRBound hPair t ht f

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameRoundKernelSchurVolterraAction

