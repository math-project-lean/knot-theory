import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3TraceHasItsActualBoundaryMultiplier
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.NormedSpace
noncomputable section
open Set Filter Function MeasureTheory
open scoped _root_.Topology ENNReal NNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3MetricDataHasItsActualWeightedCompatibility
universe u

private abbrev Sphere := ↥(Metric.sphere (0 : S4StereographicMetric.E4) 1)

private abbrev sphereMeasure : Measure Sphere :=
  (volume : Measure S4StereographicMetric.E4).toSphere

private abbrev arc (x y : Sphere) : ℝ :=
  Real.arccos (inner ℝ (x : S4StereographicMetric.E4) (y : S4StereographicMetric.E4))

private def traceGap {V : Type*} [AddCommGroup V] [Module ℝ V] (h : Sphere → V)
    (q : Sphere × Sphere) : V :=
  ((arc q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

open private bounded_multiplier_mem_norm scaled_read_linear from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3TraceHasItsActualBoundaryMultiplier

private theorem volume_multiplier {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (μ : Measure X) (c : X → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hc : Measurable c) (hBound : ∀ᵐ x ∂μ, |c x| ≤ M) :
    ∃ A : Lp V 3 μ →L[ℝ] Lp V 3 μ, ‖A‖ ≤ M ∧
      ∀ f : Lp V 3 μ, (fun x : X => A f x) =ᵐ[μ] (fun x : X => c x • f x) := by
  let clipped (x : X) := max (-M) (min (c x) M)
  have hClippedMeasurable : Measurable clipped :=
    measurable_const.max (hc.min measurable_const)
  have hClippedBound (x : X) : |clipped x| ≤ M := by
    apply abs_le.mpr
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hClipped : clipped =ᵐ[μ] c := by
    filter_upwards [hBound] with x hx
    change max (-M) (min (c x) M) = c x
    rw [min_eq_left (abs_le.mp hx).2, max_eq_right (abs_le.mp hx).1]
  have selected (f : Lp V 3 μ) :=
    bounded_multiplier_mem_norm clipped hM hClippedMeasurable hClippedBound f
  let memLp (f : Lp V 3 μ) : MemLp (fun x => clipped x • f x) 3 μ := (selected f).choose
  let linear : Lp V 3 μ →ₗ[ℝ] Lp V 3 μ :=
    scaled_read_linear id (MeasurePreserving.id μ).quasiMeasurePreserving clipped memLp
  have hLinear (f : Lp V 3 μ) : ‖linear f‖ ≤ M * ‖f‖ := (selected f).choose_spec
  let operator : Lp V 3 μ →L[ℝ] Lp V 3 μ :=
    { toLinearMap := linear
      cont := AddMonoidHomClass.continuous_of_bound linear M hLinear }
  have hOp : ‖operator‖ ≤ M := ContinuousLinearMap.opNorm_le_bound operator hM hLinear
  refine ⟨operator, hOp, ?_⟩
  intro f
  have hRead : (fun x : X => operator f x) =ᵐ[μ] (fun x => clipped x • f x) :=
    (memLp f).coeFn_toLp
  refine hRead.trans ?_
  filter_upwards [hClipped] with x hx
  rw [hx]

private theorem reciprocal_lipschitz {c : Sphere → ℝ} {m L : ℝ}
    (hm : 0 < m) (hL : 0 ≤ L) (hBelow : ∀ x, m ≤ c x)
    (hLip : ∀ x y, |c y - c x| ≤ L * arc x y) (x y : Sphere) :
    |(c y)⁻¹ - (c x)⁻¹| ≤ (L / m ^ 2) * arc x y := by
  have hx : 0 < c x := hm.trans_le (hBelow x)
  have hy : 0 < c y := hm.trans_le (hBelow y)
  have hSub : (c y)⁻¹ - (c x)⁻¹ = (c x - c y) / (c x * c y) := by
    field_simp [hx.ne', hy.ne']
  have hSquare : m ^ 2 ≤ c x * c y := by
    rw [pow_two]
    exact mul_le_mul (hBelow x) (hBelow y) hm.le hx.le
  have hSquarePos : 0 < m ^ 2 := pow_pos hm 2
  have hNumerator : 0 ≤ L * arc x y := mul_nonneg hL (Real.arccos_nonneg _)
  rw [hSub, abs_div, abs_of_pos (mul_pos hx hy), abs_sub_comm (c x) (c y)]
  calc
    _ ≤ (L * arc x y) / (c x * c y) := div_le_div_of_nonneg_right (hLip x y) (mul_pos hx hy).le
    _ ≤ (L * arc x y) / m ^ 2 := div_le_div_of_nonneg_left hNumerator hSquarePos hSquare
    _ = _ := by ring

private theorem scalar_round_trip {X V : Type*} [MeasurableSpace X]
    [AddCommGroup V] [Module ℝ V] {μ : Measure X} {c d : X → ℝ} {f g h : X → V}
    (hf : f =ᵐ[μ] fun x => d x • g x)
    (hg : g =ᵐ[μ] fun x => c x • h x)
    (hMul : ∀ᵐ x ∂μ, d x * c x = 1) :
    f =ᵐ[μ] h := by
  filter_upwards [hf, hg, hMul] with x hfx hgx hmulx
  rw [hfx, hgx, smul_smul, hmulx, one_smul]

private theorem trace_ext_first {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Trace : Submodule ℝ (Lp V 3 sphereMeasure × Lp V 3 (sphereMeasure.prod sphereMeasure))}
    (hTrace : (Trace : Set (Lp V 3 sphereMeasure × Lp V 3 (sphereMeasure.prod sphereMeasure))) =
      {a : Lp V 3 sphereMeasure × Lp V 3 (sphereMeasure.prod sphereMeasure) | (fun q : Sphere × Sphere => a.2 q) =ᵐ[sphereMeasure.prod sphereMeasure]
        traceGap (fun x : Sphere => a.1 x)})
    (a b : Trace)
    (hFirst : (fun x : Sphere => a.val.1 x) =ᵐ[sphereMeasure] (fun x : Sphere => b.val.1 x)) :
    a = b := by
  have ha : a.val ∈ (Trace : Set _) := a.property
  have hb : b.val ∈ (Trace : Set _) := b.property
  rw [hTrace] at ha hb
  change (fun q : Sphere × Sphere => a.val.2 q) =ᵐ[sphereMeasure.prod sphereMeasure]
      traceGap (fun x : Sphere => a.val.1 x) at ha
  change (fun q : Sphere × Sphere => b.val.2 q) =ᵐ[sphereMeasure.prod sphereMeasure]
      traceGap (fun x : Sphere => b.val.1 x) at hb
  have hp := (Measure.quasiMeasurePreserving_fst (μ := sphereMeasure) (ν := sphereMeasure)).ae_eq_comp hFirst
  have hq := (Measure.quasiMeasurePreserving_snd (μ := sphereMeasure) (ν := sphereMeasure)).ae_eq_comp hFirst
  apply Subtype.ext
  refine Prod.ext (Lp.ext hFirst) (Lp.ext ?_)
  filter_upwards [ha, hb, hp, hq] with q ha' hb' hp' hq'
  change a.val.1 q.1 = b.val.1 q.1 at hp'
  change a.val.1 q.2 = b.val.1 q.2 at hq'
  rw [ha', hb', traceGap, traceGap, hp', hq']

private theorem prod_equiv_bound {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (a : A ≃L[ℝ] A) (b : B ≃L[ℝ] B)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (ha : ‖a.toContinuousLinearMap‖ ≤ M) (hb : ‖b.toContinuousLinearMap‖ ≤ N) :
    ‖(a.prodCongr b).toContinuousLinearMap‖ ≤ M + N := by
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hM hN)
  intro z
  change max ‖a z.1‖ ‖b z.2‖ ≤ (M + N) * ‖z‖
  apply max_le
  · calc
      ‖a z.1‖ ≤ ‖a.toContinuousLinearMap‖ * ‖z.1‖ := a.toContinuousLinearMap.le_opNorm _
      _ ≤ M * ‖z.1‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
      _ ≤ M * ‖z‖ := mul_le_mul_of_nonneg_left (norm_fst_le z) hM
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hN) (norm_nonneg _)
  · calc
      ‖b z.2‖ ≤ ‖b.toContinuousLinearMap‖ * ‖z.2‖ := b.toContinuousLinearMap.le_opNorm _
      _ ≤ N * ‖z.2‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ ≤ N * ‖z‖ := mul_le_mul_of_nonneg_left (norm_snd_le z) hN
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM) (norm_nonneg _)

private theorem integral_weighted_read {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (μ : Measure X) {c : X → ℝ}
    (hc : Measurable c) (hNonneg : ∀ᵐ x ∂μ, 0 ≤ c x) {f g : X → V}
    (hRead : g =ᵐ[μ] fun x => c x • f x) :
    (∫ x, g x ∂μ) = ∫ x, f x ∂(μ.withDensity fun x => ENNReal.ofReal (c x)) := by
  calc
    _ = ∫ x, c x • f x ∂μ := integral_congr_ae hRead
    _ = ∫ x, (ENNReal.ofReal (c x)).toReal • f x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hNonneg] with x hx
      rw [ENNReal.toReal_ofReal hx]
    _ = _ := (integral_withDensity_eq_integral_toReal_smul (μ := μ)
      (f := fun x => ENNReal.ofReal (c x)) (ENNReal.measurable_ofReal.comp hc)
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top) f).symm



theorem the_same_unit_ball_p3_metric_data_has_its_actual_weighted_compatibility :
∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V],
    let E4 := S4StereographicMetric.E4
    let B := Metric.ball (0 : E4) 1
    let S := ↥(Metric.sphere (0 : E4) 1)
    let μ := (volume : Measure E4).restrict B
    let σ : Measure S := (volume : Measure E4).toSphere
    letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    let U := Lp V 3 μ
    let B₀ := Lp V 3 σ
    let B₁ := Lp V 3 (σ.prod σ)
    let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4))
    let gap := fun (h : S → V) (q : S × S) =>
      ((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)
    ∀ (Trace : Submodule ℝ (B₀ × B₁)),
      (Trace : Set (B₀ × B₁)) =
        {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun x : S => a.1 x)} →
      let Data := U × Trace
      ∀ (defect : Data →L[ℝ] V),
        (∀ y : Data, defect y = (∫ x : E4, y.1 x ∂μ) + (∫ x : S, y.2.val.1 x ∂σ)) →
        ∀ (ρ : E4 → ℝ) (β : S → ℝ) (mρ Mρ mβ Mβ Lβ C : ℝ),
          Measurable ρ → Measurable β →
          0 < mρ → 0 < mβ → 0 ≤ Mρ → 0 ≤ Mβ → 0 ≤ Lβ → 0 < C →
          (∀ᵐ x ∂μ, mρ ≤ ρ x ∧ ρ x ≤ Mρ) →
          (∀ θ : S, mβ ≤ β θ ∧ β θ ≤ Mβ) →
          (∀ x y : S, |β y - β x| ≤ Lβ * dS x y) →
          (∀ x : S,
            Integrable (fun y : S => ((dS x y) ^ 2)⁻¹) σ ∧
            (∫ y : S, ((dS x y) ^ 2)⁻¹ ∂σ) ≤ C) →
          let μg := μ.withDensity (fun x => ENNReal.ofReal (ρ x))
          let σg := σ.withDensity (fun x => ENNReal.ofReal (β x))
          let pair := fun (c : S → ℝ) (h : Trace) (q : S × S) =>
            c q.2 • h.val.2 q +
              ((c q.2 - c q.1) * ((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹) • h.val.1 q.1
          ∃ (Mg : Data ≃L[ℝ] Data) (defectg : Data →L[ℝ] V),
            defectg = defect.comp Mg.toContinuousLinearMap ∧
            (∀ y : Data, defectg y = (∫ x : E4, y.1 x ∂μg) + (∫ x : S, y.2.val.1 x ∂σg)) ∧
            (∀ y : Data,
              ((fun x : E4 => (Mg y).1 x) =ᵐ[μ] fun x => ρ x • y.1 x) ∧
              ((fun x : S => (Mg y).2.val.1 x) =ᵐ[σ] fun x => β x • y.2.val.1 x) ∧
              ((fun q : S × S => (Mg y).2.val.2 q) =ᵐ[σ.prod σ] pair β y.2)) ∧
            (∀ y : Data,
              ((fun x : E4 => (Mg.symm y).1 x) =ᵐ[μ] fun x => (ρ x)⁻¹ • y.1 x) ∧
              ((fun x : S => (Mg.symm y).2.val.1 x) =ᵐ[σ] fun x => (β x)⁻¹ • y.2.val.1 x) ∧
              ((fun q : S × S => (Mg.symm y).2.val.2 q) =ᵐ[σ.prod σ]
                pair (fun x : S => (β x)⁻¹) y.2)) ∧
            ‖Mg.toContinuousLinearMap‖ ≤ Mρ + 2 * Mβ + Lβ * C ^ (1 / 3 : ℝ) ∧
            ‖Mg.symm.toContinuousLinearMap‖ ≤
              mρ⁻¹ + 2 * mβ⁻¹ + (Lβ / mβ ^ 2) * C ^ (1 / 3 : ℝ) ∧
            let Ye := LinearMap.ker defect.toLinearMap
            let Yg := LinearMap.ker defectg.toLinearMap
            IsClosed (Yg : Set Data) ∧
            ∃ transport : Yg ≃L[ℝ] Ye,
              (∀ x : Yg, (transport x).val = Mg x.val) ∧
              (∀ y : Ye, (transport.symm y).val = Mg.symm y.val) := by
  intro V _ _ _ E4 B S μ σ U B₀ B₁ dS gap Trace hTrace Data defect hDefect
    ρ β mρ Mρ mβ Mβ Lβ C hρMeas hβMeas hmρ hmβ hMρ hMβ hLβ hC hρRange hβRange hβLip hKernel
    μg σg pair
  have hρPos : ∀ᵐ x ∂μ, 0 < ρ x := hρRange.mono fun x hx => hmρ.trans_le hx.1
  have hρAbs : ∀ᵐ x ∂μ, |ρ x| ≤ Mρ := by
    filter_upwards [hρRange, hρPos] with x hx hpos
    rw [abs_of_pos hpos]
    exact hx.2
  have hρInvAbs : ∀ᵐ x ∂μ, |(ρ x)⁻¹| ≤ mρ⁻¹ := by
    filter_upwards [hρRange, hρPos] with x hx hpos
    rw [abs_of_pos (inv_pos.mpr hpos)]
    exact inv_anti₀ hmρ hx.1
  have hβPos (x : S) : 0 < β x := hmβ.trans_le (hβRange x).1
  have hβAbs (x : S) : |β x| ≤ Mβ := by
    rw [abs_of_pos (hβPos x)]
    exact (hβRange x).2
  have hβInvAbs (x : S) : |(β x)⁻¹| ≤ mβ⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr (hβPos x))]
    exact inv_anti₀ hmβ (hβRange x).1
  have hβInvL : 0 ≤ Lβ / mβ ^ 2 := div_nonneg hLβ (sq_nonneg mβ)
  have hβInvLip : ∀ x y : S, |(β y)⁻¹ - (β x)⁻¹| ≤ (Lβ / mβ ^ 2) * dS x y :=
    reciprocal_lipschitz hmβ hLβ (fun x => (hβRange x).1) hβLip
  obtain ⟨A, hA, hARead⟩ := volume_multiplier (V := V) μ ρ Mρ hMρ hρMeas hρAbs
  obtain ⟨Ai, hAi, hAiRead⟩ :=
    volume_multiplier (V := V) μ (fun x => (ρ x)⁻¹) mρ⁻¹ (inv_nonneg.mpr hmρ.le)
      hρMeas.inv hρInvAbs
  obtain ⟨T, hT, hTRead⟩ :=
    OriginalUnitBallP3TraceHasItsActualBoundaryMultiplier.the_same_unit_ball_p3_trace_has_its_actual_boundary_multiplier
      V Trace hTrace β Mβ Lβ C hMβ hLβ hC hβMeas hβAbs hβLip hKernel
  obtain ⟨Ti, hTi, hTiRead⟩ :=
    OriginalUnitBallP3TraceHasItsActualBoundaryMultiplier.the_same_unit_ball_p3_trace_has_its_actual_boundary_multiplier
      V Trace hTrace (fun x => (β x)⁻¹) mβ⁻¹ (Lβ / mβ ^ 2) C
      (inv_nonneg.mpr hmβ.le) hβInvL hC hβMeas.inv hβInvAbs hβInvLip hKernel
  have hVolLeft : Function.LeftInverse Ai A := by
    intro f
    apply Lp.ext
    exact scalar_round_trip (hAiRead (A f)) (hARead f)
      (hρPos.mono fun x hx => inv_mul_cancel₀ hx.ne')
  have hVolRight : Function.RightInverse Ai A := by
    intro f
    apply Lp.ext
    exact scalar_round_trip (hARead (Ai f)) (hAiRead f)
      (hρPos.mono fun x hx => mul_inv_cancel₀ hx.ne')
  have hTraceLeft : Function.LeftInverse Ti T := by
    intro f
    apply trace_ext_first hTrace
    exact scalar_round_trip (hTiRead (T f)).1 (hTRead f).1
      (Eventually.of_forall fun x => inv_mul_cancel₀ (hβPos x).ne')
  have hTraceRight : Function.RightInverse Ti T := by
    intro f
    apply trace_ext_first hTrace
    exact scalar_round_trip (hTRead (Ti f)).1 (hTiRead f).1
      (Eventually.of_forall fun x => mul_inv_cancel₀ (hβPos x).ne')
  let volumeEquiv : U ≃L[ℝ] U := ContinuousLinearEquiv.equivOfInverse A Ai hVolLeft hVolRight
  let boundaryEquiv : Trace ≃L[ℝ] Trace := ContinuousLinearEquiv.equivOfInverse T Ti hTraceLeft hTraceRight
  let Mg : Data ≃L[ℝ] Data := volumeEquiv.prodCongr boundaryEquiv
  have hNorm : ‖Mg.toContinuousLinearMap‖ ≤ Mρ + 2 * Mβ + Lβ * C ^ (1 / 3 : ℝ) := by
    change ‖(volumeEquiv.prodCongr boundaryEquiv).toContinuousLinearMap‖ ≤ _
    have hB : 0 ≤ 2 * Mβ + Lβ * C ^ (1 / 3 : ℝ) :=
      add_nonneg (mul_nonneg (by norm_num) hMβ) (mul_nonneg hLβ (Real.rpow_nonneg hC.le _))
    rw [add_assoc]
    exact prod_equiv_bound volumeEquiv boundaryEquiv hMρ hB hA hT
  have hInverseNorm : ‖Mg.symm.toContinuousLinearMap‖ ≤
      mρ⁻¹ + 2 * mβ⁻¹ + (Lβ / mβ ^ 2) * C ^ (1 / 3 : ℝ) := by
    change ‖(volumeEquiv.symm.prodCongr boundaryEquiv.symm).toContinuousLinearMap‖ ≤ _
    have hB : 0 ≤ 2 * mβ⁻¹ + (Lβ / mβ ^ 2) * C ^ (1 / 3 : ℝ) :=
      add_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr hmβ.le))
        (mul_nonneg hβInvL (Real.rpow_nonneg hC.le _))
    rw [add_assoc]
    exact prod_equiv_bound volumeEquiv.symm boundaryEquiv.symm (inv_nonneg.mpr hmρ.le) hB hAi hTi
  let defectg : Data →L[ℝ] V := defect.comp Mg.toContinuousLinearMap
  have hWeighted (y : Data) :
      defectg y = (∫ x : E4, y.1 x ∂μg) + (∫ x : S, y.2.val.1 x ∂σg) := by
    change defect (Mg y) = _
    rw [hDefect (Mg y)]
    have h₁ : (∫ x : E4, (Mg y).1 x ∂μ) = ∫ x : E4, y.1 x ∂μg :=
      integral_weighted_read μ hρMeas (hρPos.mono fun x hx => hx.le) (hARead y.1)
    have h₂ : (∫ x : S, (Mg y).2.val.1 x ∂σ) = ∫ x : S, y.2.val.1 x ∂σg :=
      integral_weighted_read σ hβMeas (Eventually.of_forall fun x => (hβPos x).le)
        (hTRead y.2).1
    rw [h₁, h₂]
  let Ye := LinearMap.ker defect.toLinearMap
  let Yg := LinearMap.ker defectg.toLinearMap
  have hClosed : IsClosed (Yg : Set Data) := defectg.isClosed_ker
  let transport : Yg ≃L[ℝ] Ye := Mg.ofSubmodule' Ye
  refine ⟨Mg, defectg, rfl, hWeighted, ?_, ?_, hNorm, hInverseNorm, hClosed,
    transport, fun x => rfl, fun y => rfl⟩
  · intro y
    exact ⟨hARead y.1, (hTRead y.2).1, (hTRead y.2).2⟩
  · intro y
    exact ⟨hAiRead y.1, (hTiRead y.2).1, (hTiRead y.2).2⟩


#print axioms the_same_unit_ball_p3_metric_data_has_its_actual_weighted_compatibility

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3MetricDataHasItsActualWeightedCompatibility
