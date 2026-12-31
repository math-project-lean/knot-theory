import KnotHolonomy.ProofExecution20261113.OriginalAdjointCoulombNeumannInverseOnItsActualCompleteSpaces

noncomputable section
open Filter Set MeasureTheory Function
open scoped Topology ENNReal NNReal InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3TraceHasItsActualBoundaryMultiplier

universe u

private abbrev E4 := S4StereographicMetric.E4
private abbrev Sphere := ↥(Metric.sphere (0 : E4) 1)
private abbrev σ : Measure Sphere := (volume : Measure E4).toSphere
private abbrev arc (x y : Sphere) : ℝ := Real.arccos (inner ℝ (x : E4) (y : E4))
private abbrev kernel (q : Sphere × Sphere) : ℝ := ((arc q.1 q.2) ^ 2)⁻¹
private abbrev correctionCoeff (c : Sphere → ℝ) (q : Sphere × Sphere) : ℝ :=
  (c q.2 - c q.1) * ((arc q.1 q.2) ^ (5 / 3 : ℝ))⁻¹

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem arc_measurable : Measurable (fun q : Sphere × Sphere => arc q.1 q.2) := by
  have h : Continuous (fun q : Sphere × Sphere => ((q.1 : E4), (q.2 : E4))) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  exact (Real.continuous_arccos.comp (continuous_inner.comp h)).measurable

private theorem kernel_measurable : Measurable kernel := (arc_measurable.pow_const (2 : ℕ)).inv

private theorem kernel_nonneg (q : Sphere × Sphere) : 0 ≤ kernel q :=
  inv_nonneg.mpr (sq_nonneg _)

private theorem correctionCoeff_measurable {c : Sphere → ℝ} (hc : Measurable c) :
    Measurable (correctionCoeff c) :=
  ((hc.comp measurable_snd).sub (hc.comp measurable_fst)).mul
    (arc_measurable.pow_const (5 / 3 : ℝ)).inv

private theorem radial_ratio_cube (d : ℝ) (hd : 0 ≤ d) :
    (d * (d ^ (5 / 3 : ℝ))⁻¹) ^ 3 = (d ^ 2)⁻¹ := by
  by_cases h : d = 0
  · simp [h]
  have hExp : (d ^ (5 / 3 : ℝ)) ^ 3 = d ^ 5 := by
    calc
      _ = (d ^ (5 / 3 : ℝ)) ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
      _ = d ^ ((5 / 3 : ℝ) * 3) := (Real.rpow_mul hd _ _).symm
      _ = d ^ (5 : ℝ) := by congr 1; norm_num
      _ = d ^ 5 := Real.rpow_natCast _ 5
  rw [mul_pow, inv_pow, hExp]
  field_simp [h]

private theorem coefficient_cube_le {L r d : ℝ} (hd : 0 ≤ d)
    (hLip : |r| ≤ L * d) :
    ‖r * (d ^ (5 / 3 : ℝ))⁻¹‖ ^ 3 ≤ L ^ 3 * (d ^ 2)⁻¹ := by
  have hi : 0 ≤ (d ^ (5 / 3 : ℝ))⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg hd _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hi]
  calc
    _ ≤ ((L * d) * (d ^ (5 / 3 : ℝ))⁻¹) ^ 3 :=
      pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hi) (mul_le_mul_of_nonneg_right hLip hi) 3
    _ = _ := by rw [mul_assoc, mul_pow, radial_ratio_cube d hd]

private theorem eLpNorm_three_toReal {X W : Type*} [MeasurableSpace X] [NormedAddCommGroup W]
    {μ : Measure X} {f : X → W} (hf : MemLp f 3 μ) :
    (eLpNorm f 3 μ).toReal = (∫ x, ‖f x‖ ^ 3 ∂μ) ^ (1 / 3 : ℝ) := by
  have hnon : 0 ≤ ∫ x, ‖f x‖ ^ 3 ∂μ := integral_nonneg fun x => pow_nonneg (norm_nonneg (f x)) 3
  have hPow := hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  rw [hPow]
  norm_num [Real.rpow_natCast, one_div, ENNReal.toReal_ofReal (Real.rpow_nonneg hnon _)]

/-- Multiplying the kernel by a nonnegative integrable function of the first variable preserves integrability. -/
private theorem weighted_kernel {f : Sphere → ℝ} (hf : Integrable f σ) (hf₀ : ∀ x, 0 ≤ f x)
    {C : ℝ}
    (hK : ∀ x : Sphere, Integrable (fun y => kernel (x, y)) σ ∧
      (∫ y : Sphere, kernel (x, y) ∂σ) ≤ C) :
    Integrable (fun q : Sphere × Sphere => f q.1 * kernel q) (σ.prod σ) ∧
    (∫ q : Sphere × Sphere, f q.1 * kernel q ∂(σ.prod σ)) ≤ C * (∫ x, f x ∂σ) := by
  let g := fun q : Sphere × Sphere => f q.1 * kernel q
  have hgAE : AEStronglyMeasurable g (σ.prod σ) :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      kernel_measurable.aestronglyMeasurable
  have hg₀ (q : Sphere × Sphere) : 0 ≤ g q := mul_nonneg (hf₀ q.1) (kernel_nonneg _)
  have hBound (x : Sphere) : (∫ y, g (x, y) ∂σ) ≤ C * f x := by
    change (∫ y, f x * kernel (x, y) ∂σ) ≤ _
    rw [integral_const_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hK x).2 (hf₀ x)
  have hg : Integrable g (σ.prod σ) := by
    refine (integrable_prod_iff hgAE).2 ⟨Eventually.of_forall fun x => (hK x).1.const_mul (f x), ?_⟩
    apply (hf.const_mul C).mono' hgAE.norm.integral_prod_right'
    apply Eventually.of_forall
    intro x
    have hnorm (y : Sphere) : ‖g (x, y)‖ = g (x, y) := Real.norm_of_nonneg (hg₀ _)
    simp_rw [hnorm]
    rw [Real.norm_of_nonneg (integral_nonneg fun y => hg₀ (x,y))]
    exact hBound x
  refine ⟨hg, ?_⟩
  change (∫ q, g q ∂(σ.prod σ)) ≤ _
  rw [integral_prod g hg, ← integral_const_mul]
  exact integral_mono_ae hg.integral_prod_left (hf.const_mul C) (Eventually.of_forall hBound)

private theorem correction_mem_norm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (c : Sphere → ℝ) {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) (hc : Measurable c)
    (hLip : ∀ x y : Sphere, |c y - c x| ≤ L * arc x y)
    (hK : ∀ x : Sphere, Integrable (fun y => kernel (x, y)) σ ∧
      (∫ y : Sphere, kernel (x, y) ∂σ) ≤ C)
    (v : Lp W 3 σ) :
    ∃ hf : MemLp (fun q : Sphere × Sphere => correctionCoeff c q • v q.1) 3 (σ.prod σ),
      ‖hf.toLp _‖ ≤ L * C ^ (1 / 3 : ℝ) * ‖v‖ := by
  let f := fun x : Sphere => L ^ 3 * ‖v x‖ ^ 3
  let corr := fun q : Sphere × Sphere => correctionCoeff c q • v q.1
  have hv3 : Integrable (fun x : Sphere => ‖v x‖ ^ 3) σ :=
    (Lp.memLp v).integrable_norm_pow (p := 3) (by norm_num)
  have hf : Integrable f σ := hv3.const_mul (L ^ 3)
  have hf₀ (x : Sphere) : 0 ≤ f x := mul_nonneg (pow_nonneg hL 3) (pow_nonneg (norm_nonneg _) 3)
  obtain ⟨hDomInt, hDomBound⟩ := weighted_kernel hf hf₀ hK
  have hCorrAE : AEStronglyMeasurable corr (σ.prod σ) :=
    (correctionCoeff_measurable hc).aestronglyMeasurable.smul
      ((Lp.aestronglyMeasurable v).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  have hDom (q : Sphere × Sphere) : ‖corr q‖ ^ 3 ≤ f q.1 * kernel q := by
    have h := coefficient_cube_le (Real.arccos_nonneg _) (hLip q.1 q.2)
    change ‖correctionCoeff c q • v q.1‖ ^ 3 ≤ (L ^ 3 * ‖v q.1‖ ^ 3) * kernel q
    rw [norm_smul, mul_pow]
    calc
      _ ≤ (L ^ 3 * kernel q) * ‖v q.1‖ ^ 3 :=
        mul_le_mul_of_nonneg_right h (pow_nonneg (norm_nonneg _) 3)
      _ = _ := by ring
  have hCorrInt : Integrable (fun q => ‖corr q‖ ^ 3) (σ.prod σ) := by
    apply hDomInt.mono' (hCorrAE.norm.pow 3)
    apply Eventually.of_forall
    intro q
    change ‖‖corr q‖ ^ 3‖ ≤ f q.1 * kernel q
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
    exact hDom q
  have hCorr : MemLp corr 3 (σ.prod σ) :=
    (integrable_norm_rpow_iff hCorrAE (by norm_num) (by norm_num)).1 (by
      simpa using hCorrInt)
  have hIntegral : (∫ q, ‖corr q‖ ^ 3 ∂(σ.prod σ)) ≤
      L ^ 3 * C * (∫ x, ‖v x‖ ^ 3 ∂σ) := by
    calc
      _ ≤ ∫ q, f q.1 * kernel q ∂(σ.prod σ) :=
        integral_mono_ae hCorrInt hDomInt (Eventually.of_forall hDom)
      _ ≤ C * (∫ x, f x ∂σ) := hDomBound
      _ = _ := by simp only [f, integral_const_mul]; ring
  refine ⟨hCorr, ?_⟩
  rw [Lp.norm_toLp, eLpNorm_three_toReal hCorr]
  apply le_trans (Real.rpow_le_rpow (integral_nonneg fun _ => pow_nonneg (norm_nonneg _) 3)
    hIntegral (by norm_num : (0 : ℝ) ≤ 1 / 3))
  have hLroot : (L ^ 3) ^ (1 / 3 : ℝ) = L := by
    calc
      _ = (L ^ (3 : ℝ)) ^ (1 / 3 : ℝ) :=
        congrArg (fun a : ℝ => a ^ (1 / 3 : ℝ)) (Real.rpow_natCast L 3).symm
      _ = L := by rw [← Real.rpow_mul hL]; norm_num
  rw [Real.mul_rpow (mul_nonneg (pow_nonneg hL 3) hC)
    (integral_nonneg (fun x : Sphere => pow_nonneg (norm_nonneg (v x)) 3)),
    Real.mul_rpow (pow_nonneg hL 3) hC, hLroot, Lp.norm_def, eLpNorm_three_toReal (Lp.memLp v)]

private theorem bounded_multiplier_mem_norm {X W : Type*} [MeasurableSpace X] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {μ : Measure X} (c : X → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hc : Measurable c) (hBound : ∀ x : X, |c x| ≤ M) (v : Lp W 3 μ) :
    ∃ hf : MemLp (fun x => c x • v x) 3 μ, ‖hf.toLp _‖ ≤ M * ‖v‖ := by
  let f := fun x => c x • v x
  have hfAE : AEStronglyMeasurable f μ := hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable v)
  have hp : ∀ᵐ x ∂μ, ‖f x‖ ≤ M * ‖v x‖ := by
    apply Eventually.of_forall
    intro x
    change ‖c x • v x‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hBound x) (norm_nonneg _)
  have hf : MemLp f 3 μ := (Lp.memLp v).of_le_mul hfAE hp
  refine ⟨hf, ?_⟩
  rw [Lp.norm_toLp, Lp.norm_def]
  calc
    _ ≤ (ENNReal.ofReal M * eLpNorm v 3 μ).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp v).eLpNorm_ne_top)
        (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hfAE hp 3)
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM]

/-- A well-defined linear map of the actual Lp representatives under a quasi-measure-preserving read. -/
private def scaled_read_linear {X Y W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {μ : Measure X} {ν : Measure Y} (p : X → Y) (hp : Measure.QuasiMeasurePreserving p μ ν)
    (c : X → ℝ) (hf : ∀ v : Lp W 3 ν, MemLp (fun x => c x • v (p x)) 3 μ) :
    Lp W 3 ν →ₗ[ℝ] Lp W 3 μ where
  toFun v := (hf v).toLp _
  map_add' v w := by
    apply Lp.ext
    have hL := (hf (v + w)).coeFn_toLp
    have hR := (Lp.coeFn_add ((hf v).toLp _) ((hf w).toLp _)).trans
      (((hf v).coeFn_toLp).add ((hf w).coeFn_toLp))
    have hA := hp.ae_eq_comp (Lp.coeFn_add v w)
    filter_upwards [hL, hR, hA] with x h₁ h₂ h₃
    exact h₁.trans ((congrArg (fun z : W => c x • z) h₃).trans ((smul_add _ _ _).trans h₂.symm))
  map_smul' t v := by
    apply Lp.ext
    have hL := (hf (t • v)).coeFn_toLp
    have hR := (Lp.coeFn_smul t ((hf v).toLp _)).trans
      (((hf v).coeFn_toLp).const_smul t)
    have hS := hp.ae_eq_comp (Lp.coeFn_smul t v)
    filter_upwards [hL, hR, hS] with x h₁ h₂ h₃
    exact h₁.trans ((congrArg (fun z : W => c x • z) h₃).trans ((smul_comm _ _ _).trans h₂.symm))

private theorem gap_distribute {W : Type*} [AddCommGroup W] [Module ℝ W]
    (c₁ c₂ k : ℝ) (w₁ w₂ : W) :
    c₂ • (k • (w₂ - w₁)) + ((c₂ - c₁) * k) • w₁ = k • (c₂ • w₂ - c₁ • w₁) := by
  rw [smul_comm c₂ k, mul_comm (c₂ - c₁) k, mul_smul, ← smul_add]
  congr 1
  rw [smul_sub, sub_smul]
  abel

theorem the_same_unit_ball_p3_trace_has_its_actual_boundary_multiplier :
∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V],
    let E4 := S4StereographicMetric.E4
    let S := ↥(Metric.sphere (0 : E4) 1)
    let σ : Measure S := (volume : Measure E4).toSphere
    letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    let B₀ := Lp V 3 σ
    let B₁ := Lp V 3 (σ.prod σ)
    let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4))
    let gap := fun (h : S → V) (q : S × S) =>
      ((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)
    ∀ (Trace : Submodule ℝ (B₀ × B₁)),
      (Trace : Set (B₀ × B₁)) =
        {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun x : S => a.1 x)} →
      ∀ (c : S → ℝ) (M L C : ℝ),
        0 ≤ M → 0 ≤ L → 0 < C → Measurable c →
        (∀ x : S, |c x| ≤ M) →
        (∀ x y : S, |c y - c x| ≤ L * dS x y) →
        (∀ x : S,
          Integrable (fun y : S => ((dS x y) ^ 2)⁻¹) σ ∧
          (∫ y : S, ((dS x y) ^ 2)⁻¹ ∂σ) ≤ C) →
        ∃ mult : Trace →L[ℝ] Trace,
          ‖mult‖ ≤ 2 * M + L * C ^ (1 / 3 : ℝ) ∧
          ∀ h : Trace,
            ((fun x : S => (mult h).val.1 x) =ᵐ[σ] fun x => c x • h.val.1 x) ∧
            ((fun q : S × S => (mult h).val.2 q) =ᵐ[σ.prod σ] fun q =>
              c q.2 • h.val.2 q +
                ((c q.2 - c q.1) * ((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹) • h.val.1 q.1) := by
  intro V _ _ _ E S measure B₀ B₁ dS gap Trace hTrace c M L C hM hL hC hc hAbs hLip hK
  let K := L * C ^ (1 / 3 : ℝ)
  have hK₀ : 0 ≤ K := mul_nonneg hL (Real.rpow_nonneg hC.le _)
  have hB₀ (v : B₀) := bounded_multiplier_mem_norm c hM hc hAbs v
  have hB₁ (v : B₁) := bounded_multiplier_mem_norm (c ∘ Prod.snd) hM
    (hc.comp measurable_snd) (fun q => hAbs q.2) v
  have hCorr (v : B₀) := correction_mem_norm c hL hC.le hc hLip hK v
  let m₀ (v : B₀) : MemLp (fun x : Sphere => c x • v x) 3 σ := (hB₀ v).choose
  let m₁ (v : B₁) : MemLp (fun q : Sphere × Sphere => c q.2 • v q) 3 (σ.prod σ) := (hB₁ v).choose
  let mCorr (v : B₀) : MemLp (fun q : Sphere × Sphere => correctionCoeff c q • v q.1) 3 (σ.prod σ) :=
    (hCorr v).choose
  let L₀ : B₀ →ₗ[ℝ] B₀ := scaled_read_linear id (MeasurePreserving.id σ).quasiMeasurePreserving c m₀
  let L₁ : B₁ →ₗ[ℝ] B₁ :=
    scaled_read_linear id (MeasurePreserving.id (σ.prod σ)).quasiMeasurePreserving (c ∘ Prod.snd) m₁
  let Lcorr : B₀ →ₗ[ℝ] B₁ :=
    scaled_read_linear Prod.fst Measure.quasiMeasurePreserving_fst (correctionCoeff c) mCorr
  let T : (B₀ × B₁) →ₗ[ℝ] (B₀ × B₁) :=
    (L₀.comp (LinearMap.fst ℝ B₀ B₁)).prod
      (L₁.comp (LinearMap.snd ℝ B₀ B₁) + Lcorr.comp (LinearMap.fst ℝ B₀ B₁))
  have hBulk (h : B₀ × B₁) : (fun x : Sphere => (T h).1 x) =ᵐ[σ] fun x => c x • h.1 x :=
    (m₀ h.1).coeFn_toLp
  have hPair (h : B₀ × B₁) :
      (fun q : Sphere × Sphere => (T h).2 q) =ᵐ[σ.prod σ]
        fun q => c q.2 • h.2 q + correctionCoeff c q • h.1 q.1 :=
    (Lp.coeFn_add (L₁ h.2) (Lcorr h.1)).trans
      (((m₁ h.2).coeFn_toLp).add ((mCorr h.1).coeFn_toLp))
  have hRange (h : Trace) : T h.val ∈ Trace := by
    change T h.val ∈ (Trace : Set (B₀ × B₁))
    rw [hTrace]
    have hh : h.val ∈ (Trace : Set (B₀ × B₁)) := h.property
    rw [hTrace] at hh
    have hFirst := (Measure.quasiMeasurePreserving_fst (μ := σ) (ν := σ)).ae_eq_comp (hBulk h.val)
    have hSecond := (Measure.quasiMeasurePreserving_snd (μ := σ) (ν := σ)).ae_eq_comp (hBulk h.val)
    filter_upwards [hPair h.val, hh, hFirst, hSecond] with q hout hgap h₁ h₂
    change (T h.val).2 q = ((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ •
      ((T h.val).1 q.2 - (T h.val).1 q.1)
    change (T h.val).1 q.1 = c q.1 • h.val.1 q.1 at h₁
    change (T h.val).1 q.2 = c q.2 • h.val.1 q.2 at h₂
    change h.val.2 q = ((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ • (h.val.1 q.2 - h.val.1 q.1) at hgap
    rw [hout, hgap, h₁, h₂]
    exact gap_distribute (c q.1) (c q.2) (((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹)
      (h.val.1 q.1) (h.val.1 q.2)
  let Tgraph : Trace →ₗ[ℝ] Trace := LinearMap.codRestrict Trace (T.comp Trace.subtype) hRange
  have hNorm (h : Trace) : ‖Tgraph h‖ ≤ (2 * M + K) * ‖h‖ := by
    change ‖T h.val‖ ≤ _
    rw [Prod.norm_def]
    change max ‖L₀ h.val.1‖ ‖L₁ h.val.2 + Lcorr h.val.1‖ ≤ _
    refine max_le ?_ ?_
    · calc
        _ ≤ M * ‖h.val.1‖ := (hB₀ h.val.1).choose_spec
        _ ≤ M * ‖h‖ := mul_le_mul_of_nonneg_left (norm_fst_le h.val) hM
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    · calc
        _ ≤ ‖L₁ h.val.2‖ + ‖Lcorr h.val.1‖ := norm_add_le _ _
        _ ≤ M * ‖h.val.2‖ + K * ‖h.val.1‖ :=
          add_le_add (hB₁ h.val.2).choose_spec (hCorr h.val.1).choose_spec
        _ ≤ M * ‖h‖ + K * ‖h‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (norm_snd_le h.val) hM)
            (mul_le_mul_of_nonneg_left (norm_fst_le h.val) hK₀)
        _ = (M + K) * ‖h‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  exact ⟨Tgraph.mkContinuous (2 * M + K) hNorm,
    Tgraph.mkContinuous_norm_le (by positivity) hNorm,
    fun h => ⟨hBulk h.val, hPair h.val⟩⟩

#print axioms the_same_unit_ball_p3_trace_has_its_actual_boundary_multiplier

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3TraceHasItsActualBoundaryMultiplier
