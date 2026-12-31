import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import KnotHolonomy.ProofExecution20261113.S4FourCoordinateSmoothGraphApproximation
import KnotHolonomy.ProofExecution20261113.OriginalWeakAffineRescalingPreservesItsActualCurvatureMass

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 10500000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallActualWeakJetsHaveSmoothCoreDensity

private def recordBoundary (label : String) : Lean.Elab.Command.CommandElabM Unit := do
  let t ← IO.monoMsNow
  let err ← IO.getStderr
  err.putStrLn s!"B950_BOUNDARY {label} {t}"
  err.flush

run_cmd recordBoundary "SOURCE_BEGIN"

private abbrev X := S4StereographicMetric.E4
private abbrev C := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev B : Set X := Metric.ball (0 : X) 1
private abbrev K : Set X := Metric.closedBall (0 : X) 1
private abbrev μ : Measure X := (volume : Measure X).restrict B
private abbrev F := Lp ℝ 2 μ
private abbrev A := PiLp 2 (fun _ : Fin 5 => F)
private abbrev d {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (f : X → M) (i : Fin 4) (x : X) := fderiv ℝ f x (S4StereographicMetric.basis i)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : IsFiniteMeasure μ :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩

private def Smooth : Set A := {a | ∃ f : X → ℝ, ContDiff ℝ ∞ f ∧
  (a 0 : X → ℝ) =ᵐ[μ] f ∧ ∀ i : Fin 4, (a i.succ : X → ℝ) =ᵐ[μ] d f i}

private def Weak : Set A := {a | ∀ φ : X → ℝ,
  ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
  ∀ i : Fin 4, (∫ x, (a i.succ : F) x * φ x ∂μ) = -(∫ x, (a 0 : F) x * d φ i x ∂μ)}

private abbrev dilation (r : ℝ) (x : X) := r • x

private theorem dilation_continuous (r : ℝ) : Continuous (dilation r) := by
  unfold dilation
  fun_prop

private theorem restrict_closed_unit : (volume : Measure X).restrict K = μ := by
  apply Measure.restrict_congr_set
  change ∀ᵐ x ∂(volume : Measure X), (x ∈ K) = (x ∈ B)
  rw [ae_iff]
  apply measure_mono_null _ (Measure.addHaar_sphere (volume : Measure X) 0 1)
  intro x hx
  by_contra hn
  have hEq : (x ∈ K) = (x ∈ B) := by
    apply propext
    constructor
    · intro hxK
      have hle : dist x (0 : X) ≤ 1 := hxK
      have hne : dist x (0 : X) ≠ 1 := fun h => hn (Metric.mem_sphere.mpr h)
      exact hle.lt_of_ne hne
    · intro hxB
      exact (Metric.ball_subset_closedBall : B ⊆ K) hxB
  exact hx hEq

private theorem zero_off_tsupport {G : Type} [Zero G] {f : X → G}
    {s : Set X} (hs : tsupport f ⊆ s) {x : X} (hx : x ∉ s) : f x = 0 := by
  by_contra hh
  exact hx (hs (subset_closure hh))

private theorem integrable_of_restrict_of_zero {G : Type} [NormedAddCommGroup G]
    {f : X → G} {s : Set X} (hs : MeasurableSet s)
    (hi : Integrable f ((volume : Measure X).restrict s))
    (hz : ∀ x ∉ s, f x = 0) : Integrable f volume := by
  have hIndicator := (integrable_indicator_iff hs).2 hi
  exact hIndicator.congr (Eventually.of_forall fun x => by
    by_cases hx : x ∈ s
    · simp [hx]
    · simp [hx, hz x hx])

private theorem unscale_pairing {r : ℝ} (hr : 0 < r) {Q : Set X} {L R : X → ℝ}
    (hL : Integrable (fun x => r * L x) ((volume : Measure X).restrict Q))
    (hR : Integrable (fun x => r * R x) ((volume : Measure X).restrict Q))
    (hEq : (∫ x in Q, r * L x) = -(∫ x in Q, r * R x)) :
    Integrable L ((volume : Measure X).restrict Q) ∧
      Integrable R ((volume : Measure X).restrict Q) ∧
      (∫ x in Q, L x) = -(∫ x in Q, R x) := by
  have hCancel (t : ℝ) : r⁻¹ * (r * t) = t := by
    rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  rw [integral_const_mul, integral_const_mul, ← mul_neg] at hEq
  refine ⟨?_, ?_, mul_left_cancel₀ hr.ne' hEq⟩
  · simpa only [hCancel] using hL.const_mul r⁻¹
  · simpa only [hCancel] using hR.const_mul r⁻¹

set_option maxHeartbeats 1500000 in
private theorem dilation_data (a : A) (ha : a ∈ Weak)
    (r : ℝ) (hr : 0 < r) :
    let O := dilation r ⁻¹' B;
    let f := (a 0 : X → ℝ) ∘ dilation r;
    let w := fun i : Fin 4 => fun x : X => r * (a i.succ : F) (dilation r x);
    (∀ (Q : Set X), MeasurableSet Q →
      Measure.map (dilation r) ((volume : Measure X).restrict Q) =
        ENNReal.ofReal ((r ^ 4)⁻¹) • (volume : Measure X).restrict (dilation r '' Q)) ∧
    (dilation r '' B = Metric.ball (0 : X) r) ∧
    (∀ (i : Fin 4) (φ : X → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      Integrable (fun x => w i x * φ x) volume ∧
      Integrable (fun x => f x * d φ i x) volume ∧
      (∫ x, w i x * φ x) = -(∫ x, f x * d φ i x)) := by
  intro O f w
  let u : Fin 1 → Fin 4 → X → ℝ := fun _ _ => a 0
  let J : Fin 1 → Fin 4 → Fin 4 → X → ℝ := fun _ i _ => a i.succ
  have hOrig (c : Fin 1) (i j : Fin 4) (φ : X → ℝ)
      (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ B) :
      Integrable (fun x => J c i j x * φ x) ((volume : Measure X).restrict K) ∧
      Integrable (fun x => u c j x * d φ i x) ((volume : Measure X).restrict K) ∧
      (∫ x in K, J c i j x * φ x) = -(∫ x in K, u c j x * d φ i x) := by
    rw [restrict_closed_unit]
    have hDerivative : Continuous (d φ i) :=
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hφLp := (hφ.continuous.memLp_of_hasCompactSupport hc (p := (2 : ℝ≥0∞)) (μ := volume)).restrict B
    have hdLp := (hDerivative.memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ (S4StereographicMetric.basis i)) (p := (2 : ℝ≥0∞)) (μ := volume)).restrict B
    exact ⟨(Lp.memLp (a i.succ)).integrable_mul hφLp,
      (Lp.memLp (a 0)).integrable_mul hdLp, ha φ hφ hc hs i⟩
  obtain ⟨-, -, -, hPair, hBalls, hMap, -⟩ :=
    OriginalWeakAffineRescalingPreservesItsActualCurvatureMass.the_original_weak_derivatives_and_physical_energy_follow_the_same_rescaling
      K B (isCompact_closedBall _ _) Metric.isOpen_ball Metric.ball_subset_closedBall 1
      (fun _ _ _ => 0) 0 u J (fun _ => 0) hOrig 0 r hr
  have hAffine : (fun x : X => (0 : X) + r • x) = dilation r := by
    funext x
    simp [dilation]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hAffine] using hMap
  · simpa only [hAffine, smul_zero, zero_add, mul_one, B, dilation] using (hBalls 0 1).1
  · intro i φ hφ hc hs
    let Q := dilation r ⁻¹' K
    have hQ : MeasurableSet Q := Metric.isClosed_closedBall.measurableSet.preimage
      (dilation_continuous r).measurable
    have hSub : O ⊆ Q := by
      intro x hx
      change dilation r x ∈ K
      exact (Metric.ball_subset_closedBall : B ⊆ K) (show dilation r x ∈ B from hx)
    have hSupport : tsupport φ ⊆ (fun x : X => 0 + r • x) ⁻¹' B := by
      simpa only [hAffine] using hs
    have hS := hPair 0 i 0 φ hφ hc hSupport
    have hL : (fun x => r ^ 2 * (a i.succ : F) (r • x) * φ x) =
          fun x => r * (w i x * φ x) := by
      funext x
      dsimp only [w, dilation]
      ring
    have hR : (fun x => r * (a 0 : F) (r • x) * d φ i x) =
          fun x => r * (f x * d φ i x) := by
      funext x
      dsimp only [f, Function.comp_apply, dilation]
      ring
    change
      Integrable (fun x => r ^ 2 * (a i.succ : F) (0 + r • x) * φ x)
        ((volume : Measure X).restrict ((fun x : X => 0 + r • x) ⁻¹' K)) ∧
      Integrable (fun x => r * (a 0 : F) (0 + r • x) * d φ i x)
        ((volume : Measure X).restrict ((fun x : X => 0 + r • x) ⁻¹' K)) ∧
      (∫ x in ((fun x : X => 0 + r • x) ⁻¹' K), r ^ 2 * (a i.succ : F) (0 + r • x) * φ x) =
        -(∫ x in ((fun x : X => 0 + r • x) ⁻¹' K), r * (a 0 : F) (0 + r • x) * d φ i x)
      at hS
    have hRaw :
        Integrable (fun x => r * (w i x * φ x)) ((volume : Measure X).restrict Q) ∧
        Integrable (fun x => r * (f x * d φ i x)) ((volume : Measure X).restrict Q) ∧
        (∫ x in Q, r * (w i x * φ x)) = -(∫ x in Q, r * (f x * d φ i x)) := by
      simpa only [zero_add, hAffine, hL, hR, Q, dilation] using hS
    obtain ⟨hLi, hRi, hEq⟩ := unscale_pairing hr hRaw.1 hRaw.2.1 hRaw.2.2
    have hzL : ∀ x ∉ Q, w i x * φ x = 0 := fun x hx => by
      rw [zero_off_tsupport (hs.trans hSub) hx, mul_zero]
    have hzR : ∀ x ∉ Q, f x * d φ i x = 0 := fun x hx => by
      have hdz : d φ i x = 0 :=
        zero_off_tsupport (f := d φ i)
          ((tsupport_fderiv_apply_subset ℝ (S4StereographicMetric.basis i)).trans
            (hs.trans hSub)) hx
      rw [hdz, mul_zero]
    refine ⟨integrable_of_restrict_of_zero hQ hLi hzL,
      integrable_of_restrict_of_zero hQ hRi hzR, ?_⟩
    simpa only [setIntegral_eq_integral_of_forall_compl_eq_zero hzL,
      setIntegral_eq_integral_of_forall_compl_eq_zero hzR] using hEq

run_cmd recordBoundary "ACTUAL_DILATION_AND_REAL_WEAK_IDENTITIES_END"


private theorem memLp_pull {G : Type} [NormedAddCommGroup G] {Q : Set X}
    {ψ : X → X} (hψ : Measurable ψ) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    {v : Measure X} (hbound : Measure.map ψ ((volume : Measure X).restrict Q) ≤ c • v)
    {f : X → G} (hf : MemLp f 2 v) :
    MemLp (f ∘ ψ) 2 ((volume : Measure X).restrict Q) :=
  (hf.of_measure_le_smul hc hbound).comp_of_map hψ.aemeasurable

private def pullLp {G : Type} [NormedAddCommGroup G] {η ν : Measure X}
    (ψ : X → X) (hψ : Measurable ψ) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hbound : η.map ψ ≤ c • ν) (f : Lp G 2 ν) : Lp G 2 η :=
  ((Lp.memLp f).of_measure_le_smul hc hbound |>.comp_of_map hψ.aemeasurable).toLp (f ∘ ψ)

private theorem pullLp_rep {G : Type} [NormedAddCommGroup G] {η ν : Measure X}
    {ψ : X → X} (hψ : Measurable ψ) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hbound : η.map ψ ≤ c • ν) (f : Lp G 2 ν) :
    (pullLp ψ hψ hc hbound f : X → G) =ᵐ[η] (f : X → G) ∘ ψ :=
  MemLp.coeFn_toLp _

private theorem pullLp_lipschitz {G : Type} [NormedAddCommGroup G] {η ν : Measure X}
    {ψ : X → X} (hψ : Measurable ψ) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hbound : η.map ψ ≤ c • ν) (L : ℝ≥0)
    (hL : c ^ (1 / (2 : ℝ≥0∞)).toReal = (L : ℝ≥0∞)) :
    LipschitzWith L (pullLp (G := G) ψ hψ hc hbound) := by
  intro f g
  rw [pullLp, pullLp, Lp.edist_toLp_toLp, Lp.edist_def]
  change eLpNorm ((⇑f - ⇑g) ∘ ψ) 2 η ≤ (L : ℝ≥0∞) * eLpNorm (⇑f - ⇑g) 2 ν
  have hM := ((Lp.memLp f).sub (Lp.memLp g)).of_measure_le_smul hc hbound
  rw [← eLpNorm_map_measure hM.aestronglyMeasurable hψ.aemeasurable, ← hL, ← smul_eq_mul]
  exact eLpNorm_le_of_measure_le_smul hbound

private def inward (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private theorem inward_bounds (n : ℕ) : 1 / 2 ≤ inward n ∧ inward n < 1 := by
  have hnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpos : 0 < (n : ℝ) + 2 := by linarith
  have hInv : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
    apply (div_le_iff₀ hpos).2
    linarith
  exact ⟨by unfold inward; linarith, sub_lt_self _ (one_div_pos.mpr hpos)⟩

private theorem inward_pos (n : ℕ) : 0 < inward n :=
  lt_of_lt_of_le (by norm_num) (inward_bounds n).1

private theorem inward_tendsto : Tendsto inward atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp
      (Filter.tendsto_add_atTop_nat 1)).congr ?_
    intro n
    change 1 / (((n + 1 : ℕ) : ℝ) + 1) = 1 / ((n : ℝ) + 2)
    push_cast
    ring
  change Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using tendsto_const_nhds.sub h

private theorem dilation_map_bound (a : A) (ha : a ∈ Weak) (n : ℕ) :
    μ.map (dilation (inward n)) ≤ (16 : ℝ≥0∞) • μ := by
  let r := inward n
  have h := dilation_data a ha r (inward_pos n)
  have hImage : dilation r '' B ⊆ B := by
    rw [h.2.1]
    exact Metric.ball_subset_ball (inward_bounds n).2.le
  have hCoeff : ENNReal.ofReal ((r ^ 4)⁻¹) ≤ 16 := by
    have hPow : (1 / 2 : ℝ) ^ 4 ≤ r ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (inward_bounds n).1 4
    have hInv : (r ^ 4)⁻¹ ≤ 16 := by
      rw [← one_div]
      apply (div_le_iff₀ (by positivity : 0 < r ^ 4)).2
      linarith
    exact (ENNReal.ofReal_le_ofReal hInv).trans (by norm_num)
  change Measure.map (dilation r) ((volume : Measure X).restrict B) ≤ _
  rw [h.1 _ Metric.isOpen_ball.measurableSet]
  intro s
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul' hCoeff (Measure.restrict_mono hImage le_rfl s)

private theorem rpow_sixteen : (16 : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal = (4 : ℝ≥0∞) := by
  have he : (1 / (2 : ℝ≥0∞)).toReal = (2 : ℝ)⁻¹ := by simp
  rw [he, show (16 : ℝ≥0∞) = (4 : ℝ≥0∞) ^ (2 : ℕ) by norm_num,
    ← ENNReal.rpow_natCast_mul]
  norm_num

private def inwardLp (a : A) (ha : a ∈ Weak) (n : ℕ) : F → F :=
  pullLp (dilation (inward n)) (dilation_continuous _).measurable (by norm_num)
    (dilation_map_bound a ha n)

private theorem inwardLp_lipschitz (a : A) (ha : a ∈ Weak) (n : ℕ) :
    LipschitzWith 4 (inwardLp a ha n) :=
  pullLp_lipschitz _ _ _ 4 (by simpa using rpow_sixteen)

private theorem inward_continuous_Lp (a : A) (ha : a ∈ Weak) (g : BoundedContinuousFunction X ℝ) :
    Tendsto (fun n => inwardLp a ha n (BoundedContinuousFunction.toLp 2 μ ℝ g))
      atTop (𝓝 (BoundedContinuousFunction.toLp 2 μ ℝ g)) := by
  let R : ℝ≥0∞ := μ univ ^ ((2 : ℝ≥0∞).toReal⁻¹)
  have hR : R ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ _)
  have hgRepr : (BoundedContinuousFunction.toLp 2 μ ℝ g : X → ℝ) =ᵐ[μ] g :=
    BoundedContinuousFunction.coeFn_toLp (2 : ℝ≥0∞) μ ℝ g
  let v : F := BoundedContinuousFunction.toLp 2 μ ℝ g
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  let η := ε / (R.toReal + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  have hUC : UniformContinuousOn g K :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous g.continuous.continuousOn
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuousOn_iff.mp hUC η hη
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp inward_tendsto δ hδ
  refine ⟨N, fun n hn => ?_⟩
  let r := inward n
  let T : F := inwardLp a ha n v
  have hψ : Measure.QuasiMeasurePreserving (dilation r) μ μ :=
    ⟨(dilation_continuous r).measurable, Measure.absolutelyContinuous_of_le_smul (dilation_map_bound a ha n)⟩
  have hT : (T : X → ℝ) =ᵐ[μ] g ∘ dilation r :=
    (pullLp_rep _ _ _ _).trans (hψ.tendsto_ae.eventually hgRepr)
  have hTG : ((T : X → ℝ) - (v : X → ℝ)) =ᵐ[μ]
      ((g : X → ℝ) ∘ dilation r) - (g : X → ℝ) := hT.sub hgRepr
  have hEnough : ∀ᵐ x ∂μ, ‖(((g : X → ℝ) ∘ dilation r) - g) x‖ ≤ η := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet (μ := (volume : Measure X))] with x hx
    have hxB : x ∈ B := hx
    have hxK : x ∈ K := Metric.ball_subset_closedBall hxB
    have hnorm : ‖x‖ < 1 := by
      simpa only [B, Metric.mem_ball, dist_zero_right] using hxB
    have hD : dilation r x ∈ K := by
      rw [Metric.mem_closedBall, dist_zero_right, dilation, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inward_pos n)]
      have hr := (inward_bounds n).2.le
      nlinarith [norm_nonneg x]
    have hDist : dist (dilation r x) x < δ := by
      have hDistEq : dist (dilation r x) x = |r - 1| * ‖x‖ := by
        rw [dist_eq_norm, dilation, ← show (r - 1) • x = r • x - x by rw [sub_smul, one_smul],
          norm_smul, Real.norm_eq_abs]
      rw [hDistEq]
      have hRdist : |r - 1| < δ := by simpa only [Real.dist_eq] using hN n hn
      calc
        |r - 1| * ‖x‖ ≤ |r - 1| * 1 := mul_le_mul_of_nonneg_left hnorm.le (abs_nonneg _)
        _ < δ := by simpa only [mul_one] using hRdist
    apply le_of_lt
    simpa only [Pi.sub_apply, Function.comp_apply, dist_eq_norm] using
      hδg (dilation r x) hD x hxK hDist
  have hMeas := ((g.continuous.comp (dilation_continuous r)).sub g.continuous)
  have hNorm := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞))
    hMeas.aestronglyMeasurable hEnough
  change dist T v < ε
  rw [Lp.dist_def, eLpNorm_congr_ae hTG]
  have hLe := ENNReal.toReal_mono (ENNReal.mul_ne_top hR ENNReal.ofReal_ne_top) hNorm
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη.le] at hLe
  refine hLe.trans_lt ?_
  change R.toReal * η < ε
  rw [show R.toReal * η = (R.toReal * ε) / (R.toReal + 1) by simp only [η, mul_div_assoc]]
  exact (div_lt_iff₀ (by positivity)).2 (by linarith)

private theorem inward_tendsto_Lp (a : A) (ha : a ∈ Weak) (f : F) :
    Tendsto (fun n => inwardLp a ha n f) atTop (𝓝 f) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  have hDense := BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ (p := (2 : ℝ≥0∞)) (by norm_num)
  obtain ⟨g, hg⟩ := Metric.denseRange_iff.mp hDense f (ε / 12) (by positivity)
  let v : F := BoundedContinuousFunction.toLp 2 μ ℝ g
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (inward_continuous_Lp a ha g) (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hLip : dist (inwardLp a ha n f) (inwardLp a ha n v) ≤ 4 * dist f v :=
    (inwardLp_lipschitz a ha n).dist_le_mul _ _
  have hv : dist v f < ε / 12 := by rwa [dist_comm]
  calc
    dist (inwardLp a ha n f) f ≤
        dist (inwardLp a ha n f) (inwardLp a ha n v) +
          (dist (inwardLp a ha n v) v + dist v f) :=
      (dist_triangle _ _ _).trans (add_le_add_right (dist_triangle _ _ _) _)
    _ < ε := by
      have hg' : dist f v < ε / 12 := hg
      have hMid : dist (inwardLp a ha n v) v < ε / 2 := hN n hn
      linarith

run_cmd recordBoundary "SAME_BALL_STRONG_DILATION_LIMIT_END"


private def coordinate : Fin 2 × Fin 2 := (0, 0)

private def unitC : C := EuclideanSpace.single coordinate 1

private def embed : ℝ →L[ℝ] C := (ContinuousLinearMap.id ℝ ℝ).smulRight unitC

private def readComplex : C →L[ℝ] ℂ :=
  (PiLp.proj 2 (fun _ : Fin 2 × Fin 2 => ℂ) (𝕜 := ℂ) coordinate).restrictScalars ℝ

private def readReal : C →L[ℝ] ℝ := Complex.reCLM.comp readComplex

private def readImag : C →L[ℝ] ℝ := Complex.imCLM.comp readComplex

private theorem embed_pairing (u : ℝ) (v : C) :
    inner ℂ (embed u) v = (u : ℂ) * readComplex v := by
  change inner ℂ (u • unitC) v = _
  rw [← algebraMap_smul ℂ u unitC]
  change inner ℂ ((u : ℂ) • unitC) v = _
  rw [inner_smul_left (𝕜 := ℂ) unitC v (u : ℂ)]
  simp [unitC, EuclideanSpace.inner_single_left, readComplex]

private theorem read_embed (u : ℝ) : readReal (embed u) = u := by
  change Complex.re (readComplex (u • unitC)) = u
  rw [map_smul]
  simp [unitC, readComplex, Algebra.smul_def]

private theorem d_comp_clm {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : X → G} (hf : ContDiff ℝ ∞ f) (L : G →L[ℝ] H) (i : Fin 4) (x : X) :
    d (L ∘ f) i x = L (d f i x) := by
  have hdf : HasFDerivAt f (fderiv ℝ f x) x :=
    (hf.differentiable (by simp) x).hasFDerivAt
  exact congrArg (fun T : X →L[ℝ] H => T (S4StereographicMetric.basis i))
    (L.hasFDerivAt.comp x hdf).fderiv

private theorem split_complex_tests {O : Set X} {f : X → ℝ} {w : Fin 4 → X → ℝ}
    (hReal : ∀ (i : Fin 4) (φ : X → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ O → Integrable (fun x => w i x * φ x) volume ∧
      Integrable (fun x => f x * d φ i x) volume ∧
      (∫ x, w i x * φ x) = -(∫ x, f x * d φ i x)) :
    ∀ (i : Fin 4) (φ : X → C), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      Integrable (fun x => inner ℂ (embed (w i x)) (φ x)) volume ∧
      Integrable (fun x => inner ℂ (embed (f x)) (d φ i x)) volume ∧
      (∫ x, inner ℂ (embed (w i x)) (φ x)) = -(∫ x, inner ℂ (embed (f x)) (d φ i x)) := by
  intro i φ hφ hc hs
  let re := readReal ∘ φ
  let im := readImag ∘ φ
  obtain ⟨hLRe, hRRe, hRe⟩ := hReal i re (readReal.contDiff.comp hφ)
    (hc.comp_left readReal.map_zero) ((tsupport_comp_subset readReal.map_zero φ).trans hs)
  obtain ⟨hLIm, hRIm, hIm⟩ := hReal i im (readImag.contDiff.comp hφ)
    (hc.comp_left readImag.map_zero) ((tsupport_comp_subset readImag.map_zero φ).trans hs)
  have hExpand (u : ℝ) (v : C) :
      inner ℂ (embed u) v = (↑(u * readReal v) : ℂ) + Complex.I * ↑(u * readImag v) := by
    rw [embed_pairing]
    apply Complex.ext <;>
      simp [readReal, readImag, Complex.mul_re, Complex.mul_im]
  have hLeft : (fun x => inner ℂ (embed (w i x)) (φ x)) =
      fun x => (↑(w i x * re x) : ℂ) + Complex.I * ↑(w i x * im x) := by
    funext x
    exact hExpand _ _
  have hRight : (fun x => inner ℂ (embed (f x)) (d φ i x)) =
      fun x => (↑(f x * d re i x) : ℂ) + Complex.I * ↑(f x * d im i x) := by
    funext x
    rw [d_comp_clm hφ readReal, d_comp_clm hφ readImag]
    exact hExpand _ _
  rw [hLeft, hRight]
  have hLReC : Integrable (fun x => (↑(w i x * re x) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hLRe
  have hLImC : Integrable (fun x => Complex.I * ↑(w i x * im x)) volume :=
    (Complex.ofRealCLM.integrable_comp hLIm).const_mul Complex.I
  have hRReC : Integrable (fun x => (↑(f x * d re i x) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hRRe
  have hRImC : Integrable (fun x => Complex.I * ↑(f x * d im i x)) volume :=
    (Complex.ofRealCLM.integrable_comp hRIm).const_mul Complex.I
  refine ⟨hLReC.add hLImC, hRReC.add hRImC, ?_⟩
  rw [integral_add hLReC hLImC, integral_add hRReC hRImC,
    integral_const_mul, integral_const_mul]
  simp only [integral_complex_ofReal, hRe, hIm, Complex.ofReal_neg]
  ring

private def joinJet (f : F) (w : Fin 4 → F) : A := WithLp.toLp 2 (Fin.cases f w)

private theorem joinJet_tendsto {ι : Type} {l : Filter ι} {f : ι → F} {w : Fin 4 → ι → F}
    {a : F} {b : Fin 4 → F}
    (hf : Tendsto f l (𝓝 a)) (hw : ∀ i, Tendsto (w i) l (𝓝 (b i))) :
    Tendsto (fun n => joinJet (f n) (fun i => w i n)) l (𝓝 (joinJet a b)) := by
  apply ((PiLp.continuous_toLp 2 (fun _ : Fin 5 => F)).tendsto _).comp
  apply tendsto_pi_nhds.mpr
  intro i
  cases i using Fin.cases with
  | zero => exact hf
  | succ j => exact hw j

private def restrictedRead (q : Lp C 2 (volume : Measure X)) : F :=
  readReal.compLp (pullLp id measurable_id (c := 1) (by simp)
    (by simpa using (Measure.restrict_le_self (μ := (volume : Measure X)) (s := B))) q)

private theorem restrictedRead_continuous : Continuous restrictedRead := by
  apply (readReal.compLpL (p := (2 : ℝ≥0∞)) (μ := μ)).continuous.comp
  apply (pullLp_lipschitz measurable_id (c := 1) (by simp)
    (by simpa using (Measure.restrict_le_self (μ := (volume : Measure X)) (s := B))) 1
    (by simp)).continuous

private theorem restrictedRead_repr (q : Lp C 2 (volume : Measure X)) :
    (restrictedRead q : X → ℝ) =ᵐ[μ] fun x => readReal (q x) := by
  unfold restrictedRead
  apply (readReal.coeFn_compLp' _).trans
  exact ((pullLp_rep _ _ _ _).mono fun x hx => congrArg readReal hx)

private def scaledJet (a : A) (ha : a ∈ Weak) (n : ℕ) : A :=
  joinJet (inwardLp a ha n (a 0)) (fun i => inward n • inwardLp a ha n (a i.succ))

run_cmd recordBoundary "COMPLEX_TESTS_AND_JET_READ_END"

private theorem scaledJet_mem_core (a : A) (ha : a ∈ Weak) (n : ℕ) :
    scaledJet a ha n ∈ closure Smooth := by
  let r := inward n
  have hr := inward_pos n
  have hrOne := (inward_bounds n).2
  have hInv : 1 < r⁻¹ := by
    rw [← one_div, lt_div_iff₀ hr, one_mul]
    exact hrOne
  let O := dilation r ⁻¹' B
  let f := (a 0 : X → ℝ) ∘ dilation r
  let w := fun i : Fin 4 => fun x : X => r * (a i.succ : F) (dilation r x)
  obtain ⟨hMap, -, hReal⟩ := dilation_data a ha r hr
  have hO : IsOpen O := Metric.isOpen_ball.preimage (dilation_continuous r)
  have hLocalBase (Q : Set X) (hQ : IsCompact Q) (hQO : Q ⊆ O) (j : Fin 5) :
      MemLp ((a j : X → ℝ) ∘ dilation r) 2 ((volume : Measure X).restrict Q) := by
    refine memLp_pull (dilation_continuous r).measurable
      (c := ENNReal.ofReal ((r ^ 4)⁻¹)) (v := μ) ENNReal.ofReal_ne_top ?_ (Lp.memLp (a j))
    rw [hMap Q hQ.measurableSet]
    intro s
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' le_rfl (Measure.restrict_mono (image_subset_iff.mpr hQO) le_rfl s)
  have hLocal (i : Fin 4) (Q : Set X) (hQ : IsCompact Q) (hQO : Q ⊆ O) :
      MemLp (embed ∘ f) 2 ((volume : Measure X).restrict Q) ∧
      MemLp (embed ∘ w i) 2 ((volume : Measure X).restrict Q) := by
    refine ⟨(hLocalBase Q hQ hQO 0).continuousLinearMap_comp embed, ?_⟩
    exact ((hLocalBase Q hQ hQO i.succ).const_mul r).continuousLinearMap_comp embed
  let χ : ContDiffBump (0 : X) :=
    { rIn := (2 + r⁻¹) / 3
      rOut := (1 + 2 * r⁻¹) / 3
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  have hχSupport : tsupport (χ : X → ℝ) ⊆ O := by
    rw [χ.tsupport_eq]
    intro x hx
    have hxNorm : ‖x‖ ≤ χ.rOut := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    have hOut : χ.rOut < r⁻¹ := by change (1 + 2 * r⁻¹) / 3 < _; linarith
    change dilation r x ∈ B
    rw [Metric.mem_ball, dist_zero_right, dilation, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact (mul_lt_mul_of_pos_left (hxNorm.trans_lt hOut) hr).trans_le
      (mul_inv_cancel₀ hr.ne').le
  have hχOne : EqOn (χ : X → ℝ) (fun _ => 1) B := by
    intro x hx
    apply χ.one_of_mem_closedBall
    have hIn : 1 ≤ χ.rIn := by change 1 ≤ (2 + r⁻¹) / 3; linarith
    exact Metric.closedBall_subset_closedBall hIn (Metric.ball_subset_closedBall hx)
  have hχD (x : X) (hx : x ∈ B) (i : Fin 4) : d χ i x = 0 := by
    have hB : B ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hx
    have h : (χ : X → ℝ) =ᶠ[𝓝 x] (Function.const X 1) :=
      Filter.Eventually.mono hB fun y hy => hχOne hy
    change fderiv ℝ (χ : X → ℝ) x (S4StereographicMetric.basis i) = 0
    rw [h.fderiv_eq, fderiv_const]
    rfl
  obtain ⟨hu, hv, approx, value, grad, δ, _, hSmooth, -, hValue, hGrad⟩ :=
    S4FourCoordinateSmoothGraphApproximation.four_coordinate_compact_localized_weak_graph_has_smooth_approximation
      O (embed ∘ f) (fun i => embed ∘ w i) hO hLocal (split_complex_tests hReal)
      χ χ.contDiff χ.hasCompactSupport hχSupport
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hε (k : ℕ) : 0 < ε k := by unfold ε; positivity
  have hεT : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let V := fun k => restrictedRead (value (ε k))
  let W := fun i k => restrictedRead (grad i (ε k))
  have hPull (j : Fin 5) : (inwardLp a ha n (a j) : X → ℝ) =ᵐ[μ] (a j : X → ℝ) ∘ dilation r :=
    pullLp_rep (dilation_continuous r).measurable (by norm_num) (dilation_map_bound a ha n) (a j)
  have hVTarget : restrictedRead (hu.toLp _) = inwardLp a ha n (a 0) := by
    apply Lp.ext
    filter_upwards [restrictedRead_repr (hu.toLp _), hu.coeFn_toLp.filter_mono ae_restrict_le,
      hPull 0,
      ae_restrict_mem Metric.isOpen_ball.measurableSet (μ := (volume : Measure X))] with x hq hu' hp hx
    rw [hq, hu', hχOne hx, one_smul, Function.comp_apply, read_embed]
    exact hp.symm
  have hWTarget (i : Fin 4) :
      restrictedRead ((hv i).toLp _) = inward n • inwardLp a ha n (a i.succ) := by
    apply Lp.ext
    filter_upwards [restrictedRead_repr ((hv i).toLp _), (hv i).coeFn_toLp.filter_mono ae_restrict_le,
      Lp.coeFn_smul (inward n) (inwardLp a ha n (a i.succ)),
      hPull i.succ,
      ae_restrict_mem Metric.isOpen_ball.measurableSet (μ := (volume : Measure X))] with x hq hvi hp hDil hx
    have hD : (fderiv ℝ (χ : X → ℝ) x) (S4StereographicMetric.basis i) = 0 :=
      hχD x hx i
    rw [hq, hvi, hχOne hx, hD, one_smul, zero_smul, add_zero, Function.comp_apply, read_embed,
      hp, Pi.smul_apply, hDil, Function.comp_apply]
    rfl
  have hVT : Tendsto V atTop (𝓝 (inwardLp a ha n (a 0))) := by
    rw [← hVTarget]
    exact (restrictedRead_continuous.tendsto _).comp (hValue.comp hεT)
  have hWT (i : Fin 4) : Tendsto (W i) atTop (𝓝 (inward n • inwardLp a ha n (a i.succ))) := by
    rw [← hWTarget]
    exact (restrictedRead_continuous.tendsto _).comp ((hGrad i).comp hεT)
  have hJet := joinJet_tendsto hVT hWT
  apply isClosed_closure.mem_of_tendsto (show Tendsto _ atTop (𝓝 (scaledJet a ha n)) from hJet)
  apply Eventually.of_forall
  intro k
  apply subset_closure
  obtain ⟨hs, -, -, hValueRep, hGradRep⟩ := hSmooth (ε k) (hε k)
  refine ⟨readReal ∘ approx (ε k), readReal.contDiff.comp hs, ?_, ?_⟩
  · exact (restrictedRead_repr _).trans ((hValueRep.filter_mono ae_restrict_le).mono
      fun x hx => congrArg readReal hx)
  · intro i
    exact (restrictedRead_repr _).trans (((hGradRep i).filter_mono ae_restrict_le).mono
      fun x hx => (congrArg readReal hx).trans (d_comp_clm hs readReal i x).symm)

run_cmd recordBoundary "SCALED_NATIVE_SMOOTH_CORE_END"

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

theorem the_same_unit_ball_distributional_H1_jet_is_in_its_smooth_core_closure :
let E4 := S4StereographicMetric.E4;
  let B := Metric.ball (0 : E4) 1;
  let μ := (volume : Measure E4).restrict B;
  let b := S4StereographicMetric.basis;
  let F := Lp ℝ 2 μ;
  let A := PiLp 2 (fun _ : Fin 5 => F);
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let Smooth : Set A := {a | ∃ f : E4 → ℝ, ContDiff ℝ ∞ f ∧
    ((a 0 : F) : E4 → ℝ) =ᵐ[μ] f ∧
    ∀ i : Fin 4, ((a i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i};
  let Weak : Set A := {a | ∀ φ : E4 → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
    ∀ i : Fin 4, (∫ x : E4, (a i.succ : F) x * φ x ∂μ) =
      -(∫ x : E4, (a 0 : F) x * d φ i x ∂μ)};
  Weak ⊆ closure Smooth
:= by
  intro E4 B₀ μ₀ b F₀ A₀ d₀ S W a ha
  change a ∈ closure Smooth
  have hWeak : a ∈ Weak := ha
  have hValue := inward_tendsto_Lp a hWeak (a 0)
  have hGradient (i : Fin 4) :
      Tendsto (fun n => inward n • inwardLp a hWeak n (a i.succ)) atTop (𝓝 (a i.succ)) := by
    simpa only [one_smul] using inward_tendsto.smul (inward_tendsto_Lp a hWeak (a i.succ))
  have hA : joinJet (a 0) (fun i => a i.succ) = a := by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  have hLimit : Tendsto (scaledJet a hWeak) atTop (𝓝 a) :=
    by
      have h := joinJet_tendsto hValue hGradient
      rw [hA] at h
      exact h
  exact isClosed_closure.mem_of_tendsto hLimit
    (Eventually.of_forall (scaledJet_mem_core a hWeak))

run_cmd recordBoundary "EXACT_ORIGINAL_UNIT_BALL_CORE_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallActualWeakJetsHaveSmoothCoreDensity
