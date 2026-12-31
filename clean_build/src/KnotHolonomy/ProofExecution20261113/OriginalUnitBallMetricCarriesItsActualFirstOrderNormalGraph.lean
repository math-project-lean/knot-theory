import KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricSuppliesItsActualDensityAndConormalBounds
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricPreservesItsActualWeightedLpSlots
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricSuppliesItsActualBracketNoFlux
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3HasItsActualCurvedNeumannInverse

noncomputable section

open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators Matrix InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricCarriesItsActualFirstOrderNormalGraph

universe u

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

open private matrix_action matrix_action_apply matrix_action_bound from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3MetricActsOnItsActualWeakJets

private abbrev E4 := S4StereographicMetric.E4
private abbrev V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
private abbrev ballSet := Metric.ball (0 : E4) 1
private abbrev closedBallSet := Metric.closedBall (0 : E4) 1
private abbrev Sphere := ↥(Metric.sphere (0 : E4) 1)
private abbrev bulk : Measure E4 := (volume : Measure E4).restrict ballSet
private abbrev surf : Measure Sphere := (volume : Measure E4).toSphere
private abbrev basis := S4StereographicMetric.basis
private abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev U (p : ℝ≥0∞) := Lp V p bulk
private abbrev B₀ (p : ℝ≥0∞) := Lp V p surf
private abbrev FirstJets (p : ℝ≥0∞) := U p × (Fin 4 → U p)

private theorem finite_bulk : IsFiniteMeasure bulk := by
  apply isFiniteMeasure_restrict.mpr
  exact ne_of_lt ((measure_mono Metric.ball_subset_closedBall).trans_lt
    ((isCompact_closedBall (0 : E4) 1).measure_lt_top (μ := volume)))

private theorem ae_closed_ball : ∀ᵐ x ∂bulk, x ∈ closedBallSet :=
  (ae_restrict_mem (μ := volume) Metric.isOpen_ball.measurableSet).mono
    fun _ hx => Metric.ball_subset_closedBall hx

private abbrev dtest (i : Fin 4) (ψ : E4 → ℝ) (x : E4) : ℝ :=
  fderiv ℝ ψ x (basis i)

private theorem continuous_dtest {ψ : E4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (i : Fin 4) :
    Continuous (dtest i ψ) :=
  (hψ.continuous_fderiv (by simp)).clm_apply continuous_const

private abbrev represents {p : ℝ≥0∞} (F : E4 → V) (a : FirstJets p) : Prop :=
  (fun x : E4 => a.1 x) =ᵐ[bulk] F ∧
    ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[bulk] fun x => fderiv ℝ F x (basis i)

private abbrev weakFirstSet (p : ℝ≥0∞) : Set (FirstJets p) := {a |
  ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ballSet →
    ∀ i : Fin 4, (∫ x : E4, ψ x • a.2 i x ∂bulk) =
      -(∫ x : E4, dtest i ψ x • a.1 x ∂bulk)}

private abbrev traceAgreement {p : ℝ≥0∞} [Fact (1 ≤ p)] (X : Submodule ℝ (FirstJets p))
    (tr : X →L[ℝ] B₀ p) : Prop :=
  ∀ (a : X) (F : E4 → V), ContDiff ℝ ∞ F → HasCompactSupport F → represents F a.val →
    (fun θ : Sphere => tr a θ) =ᵐ[surf] fun θ => F (θ : E4)

private abbrev traceApproximation {p : ℝ≥0∞} [Fact (1 ≤ p)] (X : Submodule ℝ (FirstJets p)) : Prop :=
  ∀ a : X, ∃ (F : ℕ → E4 → V) (c : ℕ → X),
    (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n) ∧ represents (F n) (c n).val) ∧
    Tendsto c atTop (nhds a)

private def lpScaleLinear {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure Z} {p q : ℝ≥0∞} (w : Z → ℝ)
    (h : ∀ f : Lp E p μ, MemLp (fun x => w x • f x) q μ) :
    Lp E p μ →ₗ[ℝ] Lp E q μ where
  toFun f := (h f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(h (f + g)).coeFn_toLp, Lp.coeFn_add f g,
      (h f).coeFn_toLp, (h g).coeFn_toLp, Lp.coeFn_add ((h f).toLp _) ((h g).toLp _)]
      with x hfg hadd hf hg hout
    refine hfg.trans ?_
    simp only [hadd, hout, Pi.add_apply, hf, hg, smul_add]
  map_smul' r f := by
    apply Lp.ext
    filter_upwards [(h (r • f)).coeFn_toLp, Lp.coeFn_smul r f,
      (h f).coeFn_toLp, Lp.coeFn_smul r ((h f).toLp _)] with x hrf hsmul hf hout
    refine hrf.trans ?_
    change w x • (r • f) x = (r • ((h f).toLp _)) x
    simpa only [hsmul, hout, Pi.smul_apply, hf] using (smul_comm (w x) r (f x))

private theorem weighted_integrable {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {w : E4 → ℝ} (hw : Continuous w) (f : U p) :
    Integrable (fun x => w x • f x) bulk := by
  let _ : IsFiniteMeasure bulk := finite_bulk
  obtain ⟨m, hm⟩ := (isCompact_closedBall (0 : E4) 1).exists_bound_of_continuousOn
    hw.continuousOn
  exact ((Lp.memLp f).integrable (Fact.out : 1 ≤ p)).bdd_smul m
    hw.measurable.aestronglyMeasurable (ae_closed_ball.mono fun x hx => hm x hx)


private theorem bounded_coefficient_mem_norm {p : ℝ≥0∞} [Fact (1 ≤ p)] {Z : Type u} [MeasurableSpace Z]
    {μ : Measure Z} (w : Z → ℝ) {C : ℝ} (hC : 0 ≤ C) (hw : Measurable w)
    (hBound : ∀ᵐ x ∂μ, |w x| ≤ C) (f : Lp V p μ) :
    ∃ hf : MemLp (fun x => w x • f x) p μ, ‖hf.toLp _‖ ≤ C * ‖f‖ := by
  let read := fun x => w x • f x
  have hM : AEStronglyMeasurable read μ :=
    hw.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f)
  have hle : ∀ᵐ x ∂μ, ‖read x‖ ≤ C * ‖f x‖ := by
    filter_upwards [hBound] with x hx
    exact (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hf : MemLp read p μ := (Lp.memLp f).of_le_mul hM hle
  refine ⟨hf, ?_⟩
  rw [Lp.norm_toLp, Lp.norm_def]
  calc
    _ ≤ (ENNReal.ofReal C * eLpNorm f p μ).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_ne_top)
        (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hM hle p)
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]

private theorem multiply_lp_coefficient {p : ℝ≥0∞} [Fact (1 ≤ p)] {Z : Type u} [MeasurableSpace Z]
    {μ : Measure Z} (w : Z → ℝ) {C : ℝ} (hC : 0 ≤ C) (hw : Measurable w)
    (hBound : ∀ᵐ x ∂μ, |w x| ≤ C) :
    ∃ M : Lp V p μ →L[ℝ] Lp V p μ,
      (∀ f, ‖M f‖ ≤ C * ‖f‖) ∧
      ∀ f, (fun x => M f x) =ᵐ[μ] fun x => w x • f x := by
  choose hM hN using bounded_coefficient_mem_norm (p := p) w hC hw hBound
  let mul := lpScaleLinear (p := p) (q := p) w hM
  let M := mul.mkContinuous C hN
  exact ⟨M,hN,fun f => (hM f).coeFn_toLp⟩

private theorem scalar_weak_product {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {w ψ : E4 → ℝ} (hw : ContDiff ℝ ∞ w) (hψ : ContDiff ℝ ∞ ψ)
    (i : Fin 4) (f g value derivative : U p)
    (hp : (fun x : E4 => value x) =ᵐ[bulk] (fun x => w x • f x))
    (hdp : (fun x : E4 => derivative x) =ᵐ[bulk] (fun x => dtest i w x • f x + w x • g x))
    (hWeak : (∫ x : E4, (ψ x * w x) • g x ∂bulk) =
      -(∫ x : E4, dtest i (fun x => ψ x * w x) x • f x ∂bulk)) :
    (∫ x : E4, ψ x • derivative x ∂bulk) = -(∫ x : E4, dtest i ψ x • value x ∂bulk) := by
  have id (x : E4) : dtest i (fun z => ψ z * w z) x = ψ x * dtest i w x + w x * dtest i ψ x := by
    unfold dtest
    rw [fderiv_fun_mul (hψ.differentiable (by simp) x) (hw.differentiable (by simp) x)]
    rfl
  let A : E4 → V := fun x => (ψ x * dtest i w x) • f x
  let B : E4 → V := fun x => (ψ x * w x) • g x
  let C : E4 → V := fun x => (w x * dtest i ψ x) • f x
  have hA : Integrable A bulk := weighted_integrable
    (hψ.continuous.mul (continuous_dtest hw i)) f
  have hB : Integrable B bulk := weighted_integrable
    (hψ.continuous.mul hw.continuous) g
  have hC : Integrable C bulk := weighted_integrable
    (hw.continuous.mul (continuous_dtest hψ i)) f
  have hfLine : (∫ x : E4, dtest i (fun x => ψ x * w x) x • f x ∂bulk) =
      (∫ x : E4, A x ∂bulk) + (∫ x : E4, C x ∂bulk) := by
    rw [← integral_add hA hC]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change dtest i (fun x => ψ x * w x) x • f x = A x + C x
      rw [id, add_smul]
  have hB' : (∫ x : E4, B x ∂bulk) =
      -((∫ x : E4, A x ∂bulk) + (∫ x : E4, C x ∂bulk)) := hWeak.trans (congrArg Neg.neg hfLine)
  calc
    _ = ∫ x : E4, A x + B x ∂bulk := by
      apply integral_congr_ae
      filter_upwards [hdp] with x hx
      rw [hx, smul_add, smul_smul, smul_smul]
    _ = (∫ x : E4, A x ∂bulk) + (∫ x : E4, B x ∂bulk) := integral_add hA hB
    _ = -(∫ x : E4, C x ∂bulk) := by rw [hB']; abel
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hp] with x hx
      rw [hx, smul_smul, mul_comm]



set_option backward.isDefEq.respectTransparency true in
private theorem multiply_scalar_weak_jet {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (X : Submodule ℝ (FirstJets p)) (hX : (X : Set (FirstJets p)) = weakFirstSet p)
    (w : E4 → ℝ) (m₀ m₁ : ℝ) (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁)
    (hw : ContDiff ℝ ∞ w) (hVal : ∀ᵐ x ∂bulk, |w x| ≤ m₀)
    (hDer : ∀ k : Fin 4, ∀ᵐ x ∂bulk, |dtest k w x| ≤ m₁) :
    ∃ L : X →L[ℝ] X, (∀ a : X, ‖L a‖ ≤ (m₀+m₁) * ‖a‖) ∧
      ∀ a : X, ((fun x : E4 => (L a).val.1 x) =ᵐ[bulk] fun x => w x • a.val.1 x) ∧
        ∀ k : Fin 4, (fun x : E4 => (L a).val.2 k x) =ᵐ[bulk]
          fun x => dtest k w x • a.val.1 x + w x • a.val.2 k x := by
  obtain ⟨M,hMNorm,hMValue⟩ := multiply_lp_coefficient (p := p) w hm₀ hw.continuous.measurable hVal
  choose D hDNorm hDValue using fun k : Fin 4 =>
    multiply_lp_coefficient (p := p) (dtest k w) hm₁ (continuous_dtest hw k).measurable (hDer k)
  let fst := ContinuousLinearMap.fst ℝ (U p) (Fin 4 → U p)
  let snd := ContinuousLinearMap.snd ℝ (U p) (Fin 4 → U p)
  let q : FirstJets p →L[ℝ] (Fin 4 → U p) := ContinuousLinearMap.pi fun k =>
    (D k).comp fst + M.comp ((ContinuousLinearMap.proj k).comp snd)
  let P : FirstJets p →L[ℝ] FirstJets p := (M.comp fst).prod q
  have read₀ (a : X) : (fun x : E4 => (P a.val).1 x) =ᵐ[bulk]
      fun x => w x • a.val.1 x := hMValue a.val.1
  have read₁ (a : X) (k : Fin 4) : (fun x : E4 => (P a.val).2 k x) =ᵐ[bulk]
      fun x => dtest k w x • a.val.1 x + w x • a.val.2 k x :=
    (Lp.coeFn_add (D k a.val.1) (M (a.val.2 k))).trans
      ((hDValue k a.val.1).add (hMValue (a.val.2 k)))
  have hP (a : X) : P a.val ∈ X := by
    change P a.val ∈ (X : Set (FirstJets p))
    rw [hX]
    have ha : a.val ∈ (X : Set (FirstJets p)) := a.property
    rw [hX] at ha
    intro ψ hψ hc hs k
    exact scalar_weak_product hw hψ k a.val.1 (a.val.2 k) (P a.val).1 ((P a.val).2 k)
      (read₀ a) (read₁ a k)
      (ha (fun x => ψ x * w x) (hψ.mul hw) hc.mul_right (tsupport_mul_subset_left.trans hs) k)
  let L : X →L[ℝ] X := (P.comp X.subtypeL).codRestrict X hP
  refine ⟨L, ?_, fun a => ⟨read₀ a, read₁ a⟩⟩
  intro a
  have n₀ : ‖a.val.1‖ ≤ ‖a‖ := le_max_left _ _
  have n₁ (k : Fin 4) : ‖a.val.2 k‖ ≤ ‖a‖ :=
    (norm_le_pi_norm a.val.2 k).trans (le_max_right _ _)
  change max ‖M a.val.1‖ ‖fun k : Fin 4 => D k a.val.1 + M (a.val.2 k)‖ ≤ _
  apply max_le
  · exact (hMNorm _).trans ((mul_le_mul_of_nonneg_left n₀ hm₀).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hm₁) (norm_nonneg _)))
  · refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (m₀+m₁) * ‖a‖)).2 fun k => ?_
    calc
      _ ≤ ‖D k a.val.1‖ + ‖M (a.val.2 k)‖ := norm_add_le (D k a.val.1) (M (a.val.2 k))
      _ ≤ m₁ * ‖a‖ + m₀ * ‖a‖ :=
        add_le_add ((hDNorm k _).trans (mul_le_mul_of_nonneg_left n₀ hm₁))
          ((hMNorm _).trans (mul_le_mul_of_nonneg_left (n₁ k) hm₀))
      _ = _ := by ring

private abbrev first_read {p : ℝ≥0∞} [Fact (1 ≤ p)] (X : Submodule ℝ (FirstJets p)) : X →L[ℝ] U p :=
  (ContinuousLinearMap.fst ℝ (U p) (Fin 4 → U p)).comp X.subtypeL

private abbrev deriv_read {p : ℝ≥0∞} [Fact (1 ≤ p)] (X : Submodule ℝ (FirstJets p)) (k : Fin 4) : X →L[ℝ] U p :=
  (ContinuousLinearMap.proj k).comp ((ContinuousLinearMap.snd ℝ (U p) (Fin 4 → U p)).comp X.subtypeL)

set_option backward.isDefEq.respectTransparency true in
private theorem trace_of_scalar_product {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (X : Submodule ℝ (FirstJets p)) (tr : X →L[ℝ] B₀ p)
    (hSound : traceAgreement X tr) (hApprox : traceApproximation X)
    (w : E4 → ℝ) (hw : ContDiff ℝ ∞ w) (L : X →L[ℝ] X)
    (hMul : ∀ a : X, ((fun x : E4 => (L a).val.1 x) =ᵐ[bulk] fun x => w x • a.val.1 x) ∧
      ∀ k : Fin 4, (fun x : E4 => (L a).val.2 k x) =ᵐ[bulk]
        fun x => dtest k w x • a.val.1 x + w x • a.val.2 k x) :
    ∀ a : X, (fun q : Sphere => tr (L a) q) =ᵐ[surf]
      fun q => w (q : E4) • tr a q := by
  let wS : Sphere → ℝ := fun q => w (q : E4)
  have hs : Continuous wS := hw.continuous.comp continuous_subtype_val
  let _ : CompactSpace Sphere := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E4) 1)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hs.continuousOn
  have hSBound : ∀ᵐ q ∂surf, |wS q| ≤ max C 0 := ae_of_all _ fun q =>
    (hC q (mem_univ q)).trans (le_max_left _ _)
  obtain ⟨Mb,_,hMb⟩ := multiply_lp_coefficient (p := p) wS (le_max_right C 0) hs.measurable hSBound
  intro a
  obtain ⟨F,c,hc,hcLim⟩ := hApprox a
  have hData (n : ℕ) : represents (fun x => w x • F n x) (L (c n)).val := by
    obtain ⟨hF,hCompact,hRep⟩ := hc n
    obtain ⟨hm₀,hm₁⟩ := hMul (c n)
    refine ⟨?_,?_⟩
    · filter_upwards [hm₀,hRep.1] with x hx hy
      rw [hx,hy]
    · intro k
      filter_upwards [hm₁ k,hRep.1,hRep.2 k] with x hx hy hz
      rw [hx,hy,hz,fderiv_fun_smul (hw.differentiable (by simp) x)
        (hF.differentiable (by simp) x)]
      change _ = w x • fderiv ℝ (F n) x (basis k) + dtest k w x • F n x
      exact add_comm _ _
  have hTest (n : ℕ) : tr (L (c n)) = Mb (tr (c n)) := by
    obtain ⟨hF,hCompact,hRep⟩ := hc n
    apply Lp.ext
    let product : E4 → V := fun x => w x • F n x
    have hProductSmooth : ContDiff ℝ ∞ product := hw.smul hF
    have hProductCompact : HasCompactSupport product :=
      HasCompactSupport.smul_left (f := w) (f' := F n) hCompact
    have hLeft : (fun q : Sphere => tr (L (c n)) q) =ᵐ[surf] fun q => product (q : E4) :=
      hSound (L (c n)) product hProductSmooth hProductCompact (hData n)
    have hRight : (fun q : Sphere => tr (c n) q) =ᵐ[surf] fun q => F n (q : E4) :=
      hSound (c n) (F n) hF hCompact hRep
    filter_upwards [hLeft,hRight,hMb (tr (c n))] with q h₀ h₁ h₂
    change tr (L (c n)) q = wS q • F n (q : E4) at h₀
    change tr (c n) q = F n (q : E4) at h₁
    change Mb (tr (c n)) q = wS q • tr (c n) q at h₂
    rw [h₀,h₂,h₁]
  have hLeft := ((tr.comp L).continuous.tendsto a).comp hcLim
  have hRight := ((Mb.comp tr).continuous.tendsto a).comp hcLim
  have hEqual : tr (L a) = Mb (tr a) :=
    tendsto_nhds_unique hLeft (hRight.congr' (Eventually.of_forall fun n => (hTest n).symm))
  change (fun q : Sphere => tr (L a) q) =ᵐ[surf] fun q => wS q • tr a q
  rw [hEqual]
  exact hMb (tr a)



private theorem sum_lp_reads {p : ℝ≥0∞} [Fact (1 ≤ p)] {Z : Type u} [MeasurableSpace Z] {μ : Measure Z}
    (f : Fin 4 → Lp V p μ) (read : Fin 4 → Z → V)
    (h : ∀ j, (fun x => f j x) =ᵐ[μ] read j) :
    (fun x => (∑ j : Fin 4, f j) x) =ᵐ[μ] fun x => ∑ j : Fin 4, read j x := by
  refine (Lp.coeFn_fun_finsetSum Finset.univ f).trans ?_
  have H : ∀ᵐ x ∂μ, ∀ j, f j x = read j x := ae_all_iff.2 h
  filter_upwards [H] with x hx
  exact Finset.sum_congr rfl fun j _ => hx j


private abbrev nativeGroup {p : ℝ≥0∞} [Fact (1 ≤ p)] (X : Submodule ℝ (FirstJets p)) :
    NormedAddCommGroup X := inferInstance

private abbrev nativeSpace {p : ℝ≥0∞} [Fact (1 ≤ p)] (X : Submodule ℝ (FirstJets p)) :
    NormedSpace ℝ X := inferInstance

private abbrev nativeMatrixAction {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (X : Submodule ℝ (FirstJets p)) (L : Fin 4 → Fin 4 → X →L[ℝ] X) :
    (Fin 4 → X) →L[ℝ] (Fin 4 → X) :=
  @matrix_action (↥X) (nativeGroup X) (nativeSpace X) L

private theorem native_matrix_read {p : ℝ≥0∞} [Fact (1 ≤ p)] {Z : Type}
    [MeasurableSpace Z] {μ : Measure Z}
    (X : Submodule ℝ (FirstJets p)) (L : Fin 4 → Fin 4 → X →L[ℝ] X)
    (a : Fin 4 → X) (i : Fin 4)
    (readCLM : X →L[ℝ] Lp V p μ) (read : Fin 4 → Z → V)
    (hRead : ∀ j, (fun x => readCLM (L i j (a j)) x) =ᵐ[μ] read j) :
    (fun x => readCLM (nativeMatrixAction X L a i) x) =ᵐ[μ]
      fun x => ∑ j : Fin 4, read j x := by
  rw [show nativeMatrixAction X L a i = ∑ j : Fin 4, L i j (a j) from
    @matrix_action_apply (↥X) (nativeGroup X) (nativeSpace X) L a i, map_sum]
  exact sum_lp_reads _ _ hRead

private abbrev coefficientDerivative {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Submodule ℝ (FirstJets p)} (G : E4 → M4) (a : Fin 4 → X)
    (i k : Fin 4) (x : E4) : V :=
  ∑ j : Fin 4, (dtest k (fun y => G y i j) x • (a j).val.1 x +
    G x i j • (a j).val.2 k x)

private abbrev coefficientRows {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Submodule ℝ (FirstJets p)} (tr : X →L[ℝ] B₀ p)
    (G : E4 → M4) (P : (Fin 4 → X) →L[ℝ] (Fin 4 → X)) : Prop :=
  ∀ a : Fin 4 → X, ∀ i : Fin 4,
    ((fun x : E4 => (P a i).val.1 x) =ᵐ[bulk]
      fun x => ∑ j : Fin 4, G x i j • (a j).val.1 x) ∧
    (∀ k : Fin 4, (fun x : E4 => (P a i).val.2 k x) =ᵐ[bulk]
      coefficientDerivative G a i k) ∧
    ((fun θ : Sphere => tr (P a i) θ) =ᵐ[surf]
      fun θ => ∑ j : Fin 4, G (θ : E4) i j • tr (a j) θ)

set_option backward.isDefEq.respectTransparency true in
private theorem matrix_multiply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (X : Submodule ℝ (FirstJets p)) (tr : X →L[ℝ] B₀ p)
    (hX : (X : Set (FirstJets p)) = weakFirstSet p)
    (hSound : traceAgreement X tr) (hApprox : traceApproximation X)
    (G : E4 → M4) (m₀ m₁ : ℝ) (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁)
    (hSmooth : ∀ i j, ContDiff ℝ ∞ (fun x => G x i j))
    (hCoeff : ∀ x ∈ closedBallSet, ∀ i j, |G x i j| ≤ m₀)
    (hDeriv : ∀ x ∈ closedBallSet, ∀ i j k, |dtest k (fun y => G y i j) x| ≤ m₁) :
    ∃ P : (Fin 4 → X) →L[ℝ] (Fin 4 → X),
      (∀ a : Fin 4 → X, ‖P a‖ ≤ 4 * (m₀ + m₁) * ‖a‖) ∧
      coefficientRows tr G P := by
  choose L hLNorm hLData using fun i j : Fin 4 =>
    multiply_scalar_weak_jet X hX (fun x => G x i j) m₀ m₁ hm₀ hm₁ (hSmooth i j)
      (ae_closed_ball.mono fun x hx => hCoeff x hx i j)
      (fun k => ae_closed_ball.mono fun x hx => hDeriv x hx i j k)
  let P := nativeMatrixAction X L
  refine ⟨P, ?_, ?_⟩
  · intro a
    refine (pi_norm_le_iff_of_nonneg (by positivity :
      0 ≤ 4 * (m₀ + m₁) * ‖a‖)).2 fun i => ?_
    rw [show P a i = ∑ j : Fin 4, L i j (a j) from
      @matrix_action_apply (↥X) (nativeGroup X) (nativeSpace X) L a i]
    calc
      _ ≤ ∑ j : Fin 4, ‖L i j (a j)‖ := norm_sum_le Finset.univ (fun j => L i j (a j))
      _ ≤ ∑ _ : Fin 4, (m₀ + m₁) * ‖a‖ := Finset.sum_le_sum fun j _ =>
        (hLNorm i j (a j)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm a j)
          (add_nonneg hm₀ hm₁))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  intro a i
  refine ⟨?_, ?_, ?_⟩
  · exact native_matrix_read X L a i (first_read X) _
      (fun j => (hLData i j (a j)).1)
  · intro k
    exact native_matrix_read X L a i (deriv_read X k) _
      (fun j => (hLData i j (a j)).2 k)
  · exact native_matrix_read X L a i tr _
      (fun j => trace_of_scalar_product X tr hSound hApprox (fun x => G x i j)
        (hSmooth i j) (L i j) (hLData i j) (a j))

private theorem ae_zero_iff_positive_scale {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {a b : Z → V} {f : Z → ℝ} (hPos : ∀ᵐ x ∂μ, 0 < f x)
    (hRow : a =ᵐ[μ] fun x => f x • b x) : (a =ᵐ[μ] 0 ↔ b =ᵐ[μ] 0) := by
  constructor
  · intro hZero
    filter_upwards [hPos, hRow, hZero] with x hx hRow hZero
    apply (smul_eq_zero.mp (hRow.symm.trans hZero)).resolve_left hx.ne'
  · intro hZero
    filter_upwards [hRow, hZero] with x hx hZero
    rw [hx, hZero, Pi.zero_apply, smul_zero]

set_option backward.isDefEq.respectTransparency true in
private theorem signed_normal_rows {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Submodule ℝ (FirstJets p)} (tr : X →L[ℝ] B₀ p)
    (G : E4 → M4) (P : (Fin 4 → X) →L[ℝ] (Fin 4 → X))
    (ρ : E4 → ℝ) (β : Sphere → ℝ) (n : Sphere → Fin 4 → ℝ)
    (hρ : ∀ x ∈ closedBallSet, 0 < ρ x) (hβ : ∀ θ, 0 < β θ)
    (hConormal : ∀ (θ : Sphere) (j : Fin 4),
      ∑ i : Fin 4, (θ : E4) i * G (θ : E4) i j = β θ * n θ j)
    (hRows : coefficientRows tr G P) (a : Fin 4 → X) :
    let δg := fun x : E4 => -(ρ x)⁻¹ • (∑ i : Fin 4, coefficientDerivative G a i i x)
    let an := fun θ : Sphere => ∑ j : Fin 4, n θ j • tr (a j) θ
    let δe := fun x : E4 => -(∑ i : Fin 4, (P a i).val.2 i x)
    let en := fun θ : Sphere => ∑ i : Fin 4, (θ : E4) i • tr (P a i) θ
    (δe =ᵐ[bulk] fun x => ρ x • δg x) ∧ (en =ᵐ[surf] fun θ => β θ • an θ) ∧
    (δe =ᵐ[bulk] 0 ↔ δg =ᵐ[bulk] 0) ∧ (en =ᵐ[surf] 0 ↔ an =ᵐ[surf] 0) := by
  intro δg an δe en
  have hρae : ∀ᵐ x ∂bulk, 0 < ρ x := ae_closed_ball.mono hρ
  have hDiag := ae_all_iff.mpr fun i : Fin 4 => (hRows a i).2.1 i
  have hδ : δe =ᵐ[bulk] fun x => ρ x • δg x := by
    filter_upwards [hρae, hDiag] with x hx hDiag
    change -(∑ i : Fin 4, (P a i).val.2 i x) =
      ρ x • (-(ρ x)⁻¹ • (∑ i : Fin 4, coefficientDerivative G a i i x))
    rw [smul_smul, mul_neg, mul_inv_cancel₀ hx.ne', neg_one_smul]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => hDiag i)
  have hTrace := ae_all_iff.mpr fun i : Fin 4 => (hRows a i).2.2
  have hBoundary : en =ᵐ[surf] fun θ => β θ • an θ := by
    filter_upwards [hTrace] with θ hTrace
    let x : E4 := θ
    let f : Fin 4 → V := fun j => tr (a j) θ
    change (∑ i : Fin 4, x i • tr (P a i) θ) = β θ • (∑ j : Fin 4, n θ j • f j)
    calc
      _ = ∑ i : Fin 4, x i • (∑ j : Fin 4, G x i j • f j) :=
        Finset.sum_congr rfl fun i _ => congrArg (fun v : V => x i • v) (hTrace i)
      _ = ∑ i : Fin 4, ∑ j : Fin 4, (x i * G x i j) • f j := by
        simp only [Finset.smul_sum, smul_smul]
      _ = ∑ j : Fin 4, ∑ i : Fin 4, (x i * G x i j) • f j := Finset.sum_comm
      _ = ∑ j : Fin 4, (∑ i : Fin 4, x i * G x i j) • f j := by
        simp only [Finset.sum_smul]
      _ = ∑ j : Fin 4, (β θ * n θ j) • f j :=
        Finset.sum_congr rfl fun j _ => congrArg (fun r : ℝ => r • f j) (hConormal θ j)
      _ = _ := by simp only [Finset.smul_sum, smul_smul]
  exact ⟨hδ, hBoundary, ae_zero_iff_positive_scale hρae hδ,
    ae_zero_iff_positive_scale (ae_of_all _ hβ) hBoundary⟩


private theorem identity_matrix_read (i : Fin 4) (f : Fin 4 → V) :
    (∑ j : Fin 4, (1 : M4) i j • f j) = f i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Matrix.one_apply_ne hj.symm]
  · simp

set_option backward.isDefEq.respectTransparency true in
private theorem metric_difference {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {X : Submodule ℝ (FirstJets p)} (tr : X →L[ℝ] B₀ p)
    (hX : (X : Set (FirstJets p)) = weakFirstSet p)
    (hSound : traceAgreement X tr) (hApprox : traceApproximation X)
    (hInjective : ∀ a b : X, a.val.1 = b.val.1 → a = b)
    (G : E4 → M4) (hSmooth : ∀ i j, ContDiff ℝ ∞ (fun x => G x i j))
    (P : (Fin 4 → X) →L[ℝ] (Fin 4 → X)) (hRows : coefficientRows tr G P)
    (η₀ η₁ : ℝ) (hη₀ : 0 ≤ η₀) (hη₁ : 0 ≤ η₁)
    (hValue : ∀ x ∈ closedBallSet, ∀ i j, |(G x - 1) i j| ≤ η₀)
    (hDeriv : ∀ x ∈ closedBallSet, ∀ i j k, |dtest k (fun y => G y i j) x| ≤ η₁)
    (a : Fin 4 → X) :
    ‖P a - a‖ ≤ 4 * (η₀ + η₁) * ‖a‖ ∧
      ∀ i j : Fin 4,
        ‖((P a j).val.2 i - (P a i).val.2 j) - ((a j).val.2 i - (a i).val.2 j)‖ ≤
          2 * 4 * (η₀ + η₁) * ‖a‖ := by
  let Gdiff := fun x => G x - (1 : M4)
  have hSmoothDiff (i j : Fin 4) : ContDiff ℝ ∞ (fun x => Gdiff x i j) := by
    change ContDiff ℝ ∞ (fun x => G x i j - (1 : M4) i j)
    exact (hSmooth i j).sub contDiff_const
  have hDerivDiff (x : E4) (hx : x ∈ closedBallSet) (i j k : Fin 4) :
      |dtest k (fun y => Gdiff y i j) x| ≤ η₁ := by
    change |fderiv ℝ (fun y => G y i j - (1 : M4) i j) x (basis k)| ≤ η₁
    rw [fderiv_sub_const]
    exact hDeriv x hx i j k
  obtain ⟨Q, hQ, hQRows⟩ :=
    matrix_multiply X tr hX hSound hApprox Gdiff η₀ η₁ hη₀ hη₁ hSmoothDiff hValue hDerivDiff
  have hDiff : P a - a = Q a := by
    funext i
    apply hInjective
    change (P a i).val.1 - (a i).val.1 = (Q a i).val.1
    apply Lp.ext
    refine (Lp.coeFn_sub _ _).trans ?_
    filter_upwards [(hRows a i).1, (hQRows a i).1] with x hP hQ
    simp only [Pi.sub_apply, hP, hQ]
    change (∑ j : Fin 4, G x i j • (a j).val.1 x) - (a i).val.1 x =
      ∑ j : Fin 4, (G x - 1) i j • (a j).val.1 x
    simp only [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, identity_matrix_read]
  have hBound : ‖P a - a‖ ≤ 4 * (η₀ + η₁) * ‖a‖ := by rw [hDiff]; exact hQ a
  refine ⟨hBound, ?_⟩
  intro i j
  let b := P a - a
  have hAnti :
      ((P a j).val.2 i - (P a i).val.2 j) - ((a j).val.2 i - (a i).val.2 j) =
        (b j).val.2 i - (b i).val.2 j := by
    change _ = ((P a j).val.2 i - (a j).val.2 i) - ((P a i).val.2 j - (a i).val.2 j)
    abel
  have hSlot (i j : Fin 4) : ‖(b j).val.2 i‖ ≤ ‖b‖ :=
    (norm_le_pi_norm (b j).val.2 i).trans ((le_max_right _ _).trans (norm_le_pi_norm b j))
  rw [hAnti]
  calc
    _ ≤ ‖(b j).val.2 i‖ + ‖(b i).val.2 j‖ := norm_sub_le ((b j).val.2 i) ((b i).val.2 j)
    _ ≤ ‖b‖ + ‖b‖ := add_le_add (hSlot i j) (hSlot j i)
    _ ≤ 4 * (η₀ + η₁) * ‖a‖ + 4 * (η₀ + η₁) * ‖a‖ := add_le_add hBound hBound
    _ = _ := by ring


private abbrev ScalarU := Lp ℝ 2 bulk
private abbrev ScalarB := Lp ℝ 2 surf
private abbrev ScalarJets := PiLp 2 (fun _ : Fin 5 => ScalarU)

private abbrev scalarWeakSet : Set ScalarJets := {a |
  ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ballSet →
    ∀ i : Fin 4, (∫ x : E4, (a i.succ : ScalarU) x * ψ x ∂bulk) =
      -(∫ x : E4, (a 0 : ScalarU) x * dtest i ψ x ∂bulk)}

private abbrev SphereTrace3 := B₀ 3 × Lp V 3 (surf.prod surf)

private abbrev sphereGap (h : Sphere → V) (q : Sphere × Sphere) : V :=
  (Real.arccos (inner ℝ (q.1 : E4) (q.2 : E4)) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)

private theorem actual_flat_trace_data :
    (∃ (H : Submodule ℝ ScalarJets) (tr : H →L[ℝ] ScalarB),
      (H : Set ScalarJets) = scalarWeakSet ∧ IsClosed (H : Set ScalarJets) ∧
      (∀ a b : H, a.val 0 = b.val 0 → a = b) ∧
      ∀ (a : H) (f : E4 → ℝ), ContDiff ℝ ∞ f →
        ((fun x : E4 => (a.val 0 : ScalarU) x) =ᵐ[bulk] f) →
        (∀ i : Fin 4, (fun x : E4 => (a.val i.succ : ScalarU) x) =ᵐ[bulk] dtest i f) →
        (fun θ : Sphere => tr a θ) =ᵐ[surf] fun θ => f (θ : E4)) ∧
    ∃ Trace : Submodule ℝ SphereTrace3,
      (Trace : Set SphereTrace3) =
        {a | (fun q : Sphere × Sphere => a.2 q) =ᵐ[surf.prod surf]
          sphereGap (fun θ : Sphere => a.1 θ)} ∧ CompleteSpace Trace := by
  have h := OriginalUnitBallP3HasItsActualCurvedNeumannInverse.the_same_unit_ball_p3_has_its_actual_curved_neumann_inverse
  have hH := h.2
  let H := hH.choose
  have hTrace := hH.choose_spec.choose_spec.choose_spec
  let tr := hTrace.choose
  have hScalar := hTrace.choose_spec
  refine ⟨⟨H, tr, hScalar.1, hScalar.2.2.1, hScalar.2.2.2.1, hScalar.2.2.2.2.2.2.2.2.1⟩, ?_⟩
  have hCompatible := hScalar.2.2.2.2.2.2.2.2.2
  have hInverse := hCompatible.choose_spec.2.2
  have hEstimates := hInverse.choose_spec.2.2
  have hLift := hEstimates.choose_spec.2.2.2
  have hTrace3 := hLift.choose_spec.2.2
  let trace3 := hTrace3.choose
  have hTrace3Fields := hTrace3.choose_spec.choose_spec
  have hExpo : ((3 : ℝ) + 2) / 3 = 5 / 3 := by norm_num
  have hSet : (trace3 : Set SphereTrace3) = {a |
      (fun q : Sphere × Sphere => a.2 q) =ᵐ[surf.prod surf]
        fun q => (Real.arccos (inner ℝ (q.1 : E4) (q.2 : E4)) ^
          (((3 : ℝ) + 2) / 3))⁻¹ • (a.1 q.2 - a.1 q.1)} := hTrace3Fields.1
  rw [hExpo] at hSet
  exact ⟨trace3, hSet, hTrace3Fields.2.2.2.2.1⟩

private abbrev ModelIndex := Fin (Module.finrank ℝ V)
private abbrev modelBasis : OrthonormalBasis ModelIndex ℝ V := stdOrthonormalBasis ℝ V

private abbrev modelRead (k : ModelIndex) : V →L[ℝ] ℝ :=
  (PiLp.proj 2 _ k).comp modelBasis.repr.toContinuousLinearMap

private abbrev modelWrite (k : ModelIndex) : ℝ →L[ℝ] V :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (modelBasis k)

private theorem model_read_ext {v w : V} (h : ∀ k : ModelIndex, modelRead k v = modelRead k w) :
    v = w := by
  apply modelBasis.repr.injective
  ext k
  exact h k

private theorem include_at_two {p : ℝ≥0∞} [Fact (1 ≤ p)] (h₂ : 2 ≤ p)
    (hExp : 0 ≤ 1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal) :
    ∃ J : U p →L[ℝ] U 2, ∀ f, (fun x : E4 => J f x) =ᵐ[bulk] f := by
  let _ : IsFiniteMeasure bulk := finite_bulk
  let hMem (f : U p) : MemLp (fun x : E4 => (1 : ℝ) • f x) 2 bulk := by
    simpa only [one_smul] using (Lp.memLp f).mono_exponent h₂
  let embed := lpScaleLinear (fun _ : E4 => (1 : ℝ)) hMem
  let c := bulk univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal)
  have hC : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hExp (measure_ne_top bulk univ)
  have hBound (f : U p) : ‖embed f‖ ≤ c.toReal * ‖f‖ := by
    change ‖(hMem f).toLp _‖ ≤ _
    rw [Lp.norm_toLp, Lp.norm_def, mul_comm c.toReal, ← ENNReal.toReal_mul]
    simp only [one_smul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.memLp f).eLpNorm_ne_top hC)
      (eLpNorm_le_eLpNorm_mul_rpow_measure_univ h₂ (Lp.aestronglyMeasurable f))
  refine ⟨embed.mkContinuous c.toReal hBound, fun f => ?_⟩
  change (fun x : E4 => (hMem f).toLp _ x) =ᵐ[bulk] f
  exact (hMem f).coeFn_toLp.trans (ae_of_all _ fun x => one_smul ℝ (f x))

private def scalarJet {p : ℝ≥0∞} [Fact (1 ≤ p)] (J : U p →L[ℝ] U 2)
    (k : ModelIndex) : FirstJets p →L[ℝ] ScalarJets :=
  let read := ((modelRead k).compLpL 2 bulk).comp J
  let f := read.comp (ContinuousLinearMap.fst ℝ (U p) (Fin 4 → U p))
  let g := fun i : Fin 4 => read.comp ((ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.snd ℝ (U p) (Fin 4 → U p)))
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 => ScalarU)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (Fin.cases f g))

private theorem scalar_jet_value {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (J : U p →L[ℝ] U 2) (k : ModelIndex) (a : FirstJets p) :
    (scalarJet J k a 0 : ScalarU) = (modelRead k).compLp (J a.1) := rfl

private theorem scalar_jet_derivative {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (J : U p →L[ℝ] U 2) (k : ModelIndex) (a : FirstJets p) (i : Fin 4) :
    (scalarJet J k a i.succ : ScalarU) = (modelRead k).compLp (J (a.2 i)) := rfl

private theorem scalar_jet_read {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (J : U p →L[ℝ] U 2) (hJ : ∀ f, (fun x : E4 => J f x) =ᵐ[bulk] f)
    (k : ModelIndex) (a : FirstJets p) :
    ((fun x : E4 => (scalarJet J k a 0 : ScalarU) x) =ᵐ[bulk]
      fun x => modelRead k (a.1 x)) ∧
    (∀ i : Fin 4, (fun x : E4 => (scalarJet J k a i.succ : ScalarU) x) =ᵐ[bulk]
      fun x => modelRead k (a.2 i x)) := by
  have read (f : U p) : (fun x : E4 => (modelRead k).compLp (J f) x) =ᵐ[bulk]
      fun x => modelRead k (f x) :=
    ((modelRead k).coeFn_compLp' (J f)).trans ((hJ f).fun_comp (modelRead k))
  exact ⟨by rw [scalar_jet_value]; exact read a.1,
    fun i => by rw [scalar_jet_derivative]; exact read (a.2 i)⟩

private theorem weighted_scalar_integral {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (k : ModelIndex) (w : E4 → ℝ) (hw : Continuous w) (f : U p) (g : ScalarU)
    (h : (fun x : E4 => g x) =ᵐ[bulk] fun x => modelRead k (f x)) :
    (∫ x : E4, g x * w x ∂bulk) = modelRead k (∫ x : E4, w x • f x ∂bulk) := by
  rw [← (modelRead k).integral_comp_comm (weighted_integrable hw f)]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx, map_smul, smul_eq_mul, mul_comm]

set_option backward.isDefEq.respectTransparency true in
private theorem scalar_jet_weak_iff {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (J : U p →L[ℝ] U 2) (hJ : ∀ f, (fun x : E4 => J f x) =ᵐ[bulk] f) (a : FirstJets p) :
    a ∈ weakFirstSet p ↔ ∀ k, scalarJet J k a ∈ scalarWeakSet := by
  constructor
  · intro ha k ψ hψ hc hs i
    have hRead := scalar_jet_read J hJ k a
    rw [weighted_scalar_integral k ψ hψ.continuous (a.2 i) _ (hRead.2 i),
      weighted_scalar_integral k _ (continuous_dtest hψ i) a.1 _ hRead.1,
      ha ψ hψ hc hs i, map_neg]
  · intro hScalar ψ hψ hc hs i
    apply model_read_ext
    intro k
    have hRead := scalar_jet_read J hJ k a
    have hWeak := hScalar k ψ hψ hc hs i
    rw [weighted_scalar_integral k ψ hψ.continuous (a.2 i) _ (hRead.2 i),
      weighted_scalar_integral k _ (continuous_dtest hψ i) a.1 _ hRead.1] at hWeak
    simpa only [map_neg] using hWeak

private theorem first_jet_carrier {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (H : Submodule ℝ ScalarJets) (hH : (H : Set ScalarJets) = scalarWeakSet)
    (hClosedH : IsClosed (H : Set ScalarJets))
    (hInjH : ∀ a b : H, a.val 0 = b.val 0 → a = b)
    (J : U p →L[ℝ] U 2) (hJ : ∀ f, (fun x : E4 => J f x) =ᵐ[bulk] f) :
    ∃ X : Submodule ℝ (FirstJets p), (X : Set (FirstJets p)) = weakFirstSet p ∧
      IsClosed (X : Set (FirstJets p)) ∧ CompleteSpace X ∧
      (∀ a b : X, a.val.1 = b.val.1 → a = b) ∧
      (∀ a : X, ∀ k, scalarJet J k a.val ∈ H) := by
  let X : Submodule ℝ (FirstJets p) := ⨅ k : ModelIndex, H.comap (scalarJet J k).toLinearMap
  have hMember (a : FirstJets p) : a ∈ X ↔ ∀ k, scalarJet J k a ∈ H := by
    simp only [X, Submodule.mem_iInf, Submodule.mem_comap, ContinuousLinearMap.coe_coe]
  have hX : (X : Set (FirstJets p)) = weakFirstSet p := by
    ext a
    change a ∈ X ↔ a ∈ weakFirstSet p
    rw [hMember, scalar_jet_weak_iff J hJ]
    apply forall_congr'
    intro k
    change scalarJet J k a ∈ (H : Set ScalarJets) ↔ _
    rw [hH]
  have hClosed : IsClosed (X : Set (FirstJets p)) := by
    have hEq : (X : Set (FirstJets p)) =
        ⋂ k : ModelIndex, (scalarJet J k) ⁻¹' (H : Set ScalarJets) := by
      ext a
      change a ∈ X ↔ _
      rw [hMember, Set.mem_iInter]
      rfl
    rw [hEq]
    exact isClosed_iInter fun k => hClosedH.preimage (scalarJet J k).continuous
  let _ : CompleteSpace X := hClosed.isComplete.completeSpace_coe
  refine ⟨X, hX, hClosed, inferInstance, ?_, fun a => (hMember a.val).mp a.property⟩
  intro a b hab
  apply Subtype.ext
  apply Prod.ext hab
  funext i
  apply Lp.ext
  have hAll (k : ModelIndex) : ∀ᵐ x ∂bulk,
      modelRead k (a.val.2 i x) = modelRead k (b.val.2 i x) := by
    let aₖ : H := ⟨scalarJet J k a.val, (hMember a.val).mp a.property k⟩
    let bₖ : H := ⟨scalarJet J k b.val, (hMember b.val).mp b.property k⟩
    have hSame : aₖ = bₖ := hInjH _ _ (by
      change (scalarJet J k a.val 0 : ScalarU) = (scalarJet J k b.val 0 : ScalarU)
      rw [scalar_jet_value, scalar_jet_value, hab])
    have hDeriv : (scalarJet J k a.val i.succ : ScalarU) =
        (scalarJet J k b.val i.succ : ScalarU) := congrArg (fun v : H => v.val i.succ) hSame
    exact ((scalar_jet_read J hJ k a.val).2 i).symm.trans
      (hDeriv ▸ (scalar_jet_read J hJ k b.val).2 i)
  filter_upwards [ae_all_iff.mpr hAll] with x hx
  exact model_read_ext hx


open private derivative_ibp from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3WeakJetsHaveTheirActualTraceExtension

private theorem scalar_trace_from_coordinates
    (H : Submodule ℝ ScalarJets) (ts : H →L[ℝ] ScalarB)
    (hTrace : ∀ (a : H) (f : E4 → ℝ), ContDiff ℝ ∞ f →
      ((fun x : E4 => (a.val 0 : ScalarU) x) =ᵐ[bulk] f) →
      (∀ i : Fin 4, (fun x : E4 => (a.val i.succ : ScalarU) x) =ᵐ[bulk] dtest i f) →
      (fun θ : Sphere => ts a θ) =ᵐ[surf] fun θ => f (θ : E4))
    (J : U 2 →L[ℝ] U 2) (hJ : ∀ f, (fun x : E4 => J f x) =ᵐ[bulk] f)
    (X : Submodule ℝ (FirstJets 2)) (hCoords : ∀ a : X, ∀ k, scalarJet J k a.val ∈ H) :
    ∃ tr : X →L[ℝ] B₀ 2, traceAgreement X tr := by
  let project (k : ModelIndex) : X →L[ℝ] H :=
    ((scalarJet J k).comp X.subtypeL).codRestrict H (fun a => hCoords a k)
  let term (k : ModelIndex) : X →L[ℝ] B₀ 2 :=
    ((modelWrite k).compLpL 2 surf).comp (ts.comp (project k))
  let tr : X →L[ℝ] B₀ 2 := ∑ k : ModelIndex, term k
  refine ⟨tr, ?_⟩
  intro a F hF hFc hRep
  have hTerm (k : ModelIndex) : (fun θ : Sphere => term k a θ) =ᵐ[surf]
      fun θ => modelRead k (F (θ : E4)) • modelBasis k := by
    let f := fun x : E4 => modelRead k (F x)
    have hs : ContDiff ℝ ∞ f := (modelRead k).contDiff.comp hF
    have hRead := scalar_jet_read J hJ k a.val
    have hVal : (fun x : E4 => ((project k a).val 0 : ScalarU) x) =ᵐ[bulk] f :=
      hRead.1.trans (hRep.1.fun_comp (modelRead k))
    have hDeriv (i : Fin 4) :
        (fun x : E4 => ((project k a).val i.succ : ScalarU) x) =ᵐ[bulk] dtest i f := by
      refine (hRead.2 i).trans ((hRep.2 i).fun_comp (modelRead k)) |>.trans ?_
      exact ae_of_all _ fun x => by
        have h := ((modelRead k).hasFDerivAt (x := F x)).comp x
          (hF.differentiable (by simp) x).hasFDerivAt
        exact (congrArg (fun D : E4 →L[ℝ] ℝ => D (basis i)) h.fderiv).symm
    have hRes := hTrace (project k a) f hs hVal hDeriv
    exact ((modelWrite k).coeFn_compLp' (ts (project k a))).trans
      (hRes.fun_comp (modelWrite k))
  change (fun θ : Sphere => (∑ k : ModelIndex, term k) a θ) =ᵐ[surf] _
  rw [_root_.sum_apply]
  refine (Lp.coeFn_fun_finsetSum Finset.univ (fun k => term k a)).trans ?_
  filter_upwards [ae_all_iff.mpr hTerm] with θ hθ
  calc
    _ = ∑ k : ModelIndex, modelRead k (F (θ : E4)) • modelBasis k :=
      Finset.sum_congr rfl fun k _ => hθ k
    _ = _ := modelBasis.sum_repr _

private theorem compact_smooth_weak_jet (F : E4 → V) (hF : ContDiff ℝ ∞ F)
    (hc : HasCompactSupport F) :
    ∃ a : FirstJets 2, a ∈ weakFirstSet 2 ∧ represents F a := by
  have hFmem : MemLp F 2 bulk := hF.continuous.memLp_of_hasCompactSupport hc
  let slope (i : Fin 4) (x : E4) := fderiv ℝ F x (basis i)
  have hDeriv (i : Fin 4) : MemLp (slope i) 2 bulk :=
    ((hF.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) (basis i))
  let a : FirstJets 2 := (hFmem.toLp F, fun i => (hDeriv i).toLp (slope i))
  have hReads : represents F a := ⟨hFmem.coeFn_toLp, fun i => (hDeriv i).coeFn_toLp⟩
  refine ⟨a, ?_, hReads⟩
  intro ψ hψ hcψ hsψ i
  calc
    _ = ∫ x : E4, ψ x • slope i x ∂bulk :=
      integral_congr_ae ((hReads.2 i).mono fun x hx => congrArg (fun v : V => ψ x • v) hx)
    _ = -(∫ x : E4, dtest i ψ x • F x ∂bulk) := derivative_ibp F hF ψ hψ hcψ hsψ i
    _ = _ := congrArg Neg.neg (integral_congr_ae
      (hReads.1.symm.mono fun x hx => congrArg (fun v : V => dtest i ψ x • v) hx))

private abbrev VectorDensity (p : ℝ≥0∞) : Prop :=
  ∀ (u : U p) (g : Fin 4 → U p), (u, g) ∈ weakFirstSet p →
    ∃ F : ℕ → E4 → V, (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n)) ∧
      Tendsto (fun n => eLpNorm (fun x => F n x - u x) p bulk) atTop (nhds 0) ∧
      ∀ i : Fin 4, Tendsto (fun n =>
        eLpNorm (fun x => fderiv ℝ (F n) x (basis i) - g i x) p bulk) atTop (nhds 0)

private theorem two_smooth_density (X : Submodule ℝ (FirstJets 2))
    (hX : (X : Set (FirstJets 2)) = weakFirstSet 2) : traceApproximation X := by
  have hDensity :=
    OriginalCompactAdjointSobolevCoulombProduct.original_unit_ball_weak_adjoint_first_jets_have_smooth_density_and_critical_bound
      2 (by norm_num) (by norm_num)
  have hTwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have densityOfReal : VectorDensity (ENNReal.ofReal (2 : ℝ)) := by
    intro u g hWeak
    exact (hDensity.choose_spec.2 u g hWeak).2.2
  have density : VectorDensity 2 := by rw [← hTwo]; exact densityOfReal
  intro a
  have ha : a.val ∈ weakFirstSet 2 := by rw [← hX]; exact a.property
  obtain ⟨F, hF, hVal, hDeriv⟩ := density a.val.1 a.val.2 ha
  choose A hA using fun n : ℕ => compact_smooth_weak_jet (F n) (hF n).1 (hF n).2
  let c (n : ℕ) : X := ⟨A n, by
    change A n ∈ (X : Set (FirstJets 2))
    rw [hX]
    exact (hA n).1⟩
  refine ⟨F, c, fun n => ⟨(hF n).1, (hF n).2, (hA n).2⟩, ?_⟩
  have hValue : Tendsto (fun n => (c n).val.1) atTop (nhds a.val.1) := by
    apply tendsto_iff_edist_tendsto_0.mpr
    have hdist (n : ℕ) : edist ((c n).val.1) a.val.1 =
        eLpNorm (fun x => F n x - a.val.1 x) 2 bulk := by
      rw [Lp.edist_def]
      exact eLpNorm_congr_ae (((hA n).2.1).sub EventuallyEq.rfl)
    simpa only [hdist] using hVal
  have hDirection (i : Fin 4) : Tendsto (fun n => (c n).val.2 i) atTop (nhds (a.val.2 i)) := by
    apply tendsto_iff_edist_tendsto_0.mpr
    have hdist (n : ℕ) : edist ((c n).val.2 i) (a.val.2 i) =
        eLpNorm (fun x => fderiv ℝ (F n) x (basis i) - a.val.2 i x) 2 bulk := by
      rw [Lp.edist_def]
      exact eLpNorm_congr_ae (((hA n).2.2 i).sub EventuallyEq.rfl)
    simpa only [hdist] using hDeriv i
  exact tendsto_subtype_rng.mpr (hValue.prodMk_nhds (tendsto_pi_nhds.mpr hDirection))

private theorem three_trace_and_density
    (Trace : Submodule ℝ SphereTrace3)
    (hT : (Trace : Set SphereTrace3) =
      {a | (fun q : Sphere × Sphere => a.2 q) =ᵐ[surf.prod surf]
        sphereGap (fun θ : Sphere => a.1 θ)})
    (hComplete : CompleteSpace Trace) (X : Submodule ℝ (FirstJets 3))
    (hX : (X : Set (FirstJets 3)) = weakFirstSet 3) :
    ∃ tr : X →L[ℝ] B₀ 3, traceAgreement X tr ∧ traceApproximation X := by
  have hNative :=
    OriginalUnitBallP3WeakJetsHaveTheirActualTraceExtension.the_same_unit_ball_p3_weak_jets_have_their_actual_trace_extension
      Trace hT hComplete
  let Y := hNative.choose
  have hY := hNative.choose_spec.1
  have hEq : X = Y := SetLike.coe_injective (hX.trans hY.symm)
  subst X
  have hTraceMaps := hNative.choose_spec.2
  let tr := hTraceMaps.choose
  have hTr := hTraceMaps.choose_spec.choose_spec
  refine ⟨((ContinuousLinearMap.fst ℝ (B₀ 3) (Lp V 3 (surf.prod surf))).comp
    Trace.subtypeL).comp tr, ?_, ?_⟩
  · intro a F hF hc hRep
    exact (hTr.2.2.2.1 F a hF hc hRep).1
  · intro a
    obtain ⟨F, v, hv, hLim, _⟩ := hTr.2.2.2.2.1 a
    exact ⟨F, v, hv, hLim⟩

theorem the_actual_unit_ball_has_both_adjoint_first_jet_trace_carriers :
(
  let E4 := S4StereographicMetric.E4
  let V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
  let B := Metric.ball (0 : E4) 1
  let S := ↥(Metric.sphere (0 : E4) 1)
  let μ := (volume : Measure E4).restrict B
  let σ : Measure S := (volume : Measure E4).toSphere
  let b := S4StereographicMetric.basis
  ∀ p : ℝ≥0∞, ∀ [Fact (1 ≤ p)], (p = 2 ∨ p = 3) →
    let U := Lp V p μ
    let B₀ := Lp V p σ
    let Jets := U × (Fin 4 → U)
    let weak := fun (a : Jets) =>
      ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
        ∀ i : Fin 4, (∫ x : E4, ψ x • a.2 i x ∂μ) =
          -(∫ x : E4, fderiv ℝ ψ x (b i) • a.1 x ∂μ)
    let agrees := fun (a : Jets) (F : E4 → V) =>
      (fun x : E4 => a.1 x) =ᵐ[μ] F ∧
      ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[μ] fun x => fderiv ℝ F x (b i)
    ∃ (X : Submodule ℝ Jets) (tr : X →L[ℝ] B₀),
      (X : Set Jets) = {a | weak a} ∧ IsClosed (X : Set Jets) ∧ CompleteSpace X ∧
      (∀ a b : X, a.val.1 = b.val.1 → a = b) ∧
      (∀ (a : X) (F : E4 → V), ContDiff ℝ ∞ F → HasCompactSupport F → agrees a.val F →
        (fun θ : S => tr a θ) =ᵐ[σ] fun θ => F (θ : E4)) ∧
      (∀ a : X, ∃ (F : ℕ → E4 → V) (v : ℕ → X),
        (∀ m, ContDiff ℝ ∞ (F m) ∧ HasCompactSupport (F m) ∧ agrees (v m).val (F m)) ∧
        Tendsto v atTop (nhds a))
) := by
  dsimp only
  intro p hp hpCases
  obtain ⟨⟨H, trH, hH, hHClosed, hHInj, hTrace⟩, Trace, hT, hTComplete⟩ := actual_flat_trace_data
  have hp2 : 2 ≤ p := by rcases hpCases with rfl | rfl <;> norm_num
  have hExp : 0 ≤ 1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal := by
    rcases hpCases with rfl | rfl <;> norm_num
  obtain ⟨J, hJ⟩ := include_at_two hp2 hExp
  obtain ⟨X, hX, hClosed, hComplete, hInj, hCoords⟩ :=
    first_jet_carrier H hH hHClosed hHInj J hJ
  have hTraces : ∃ tr : X →L[ℝ] B₀ p, traceAgreement X tr ∧ traceApproximation X := by
    rcases hpCases with rfl | rfl
    · obtain ⟨tr, ht⟩ := scalar_trace_from_coordinates H trH hTrace J hJ X hCoords
      exact ⟨tr, ht, two_smooth_density X hX⟩
    · exact three_trace_and_density Trace hT hTComplete X hX
  exact ⟨X, hTraces.choose, hX, hClosed, hComplete, hInj, hTraces.choose_spec.1, hTraces.choose_spec.2⟩

theorem the_same_metric_carries_its_actual_first_order_normal_graph :
(
  let E4 := S4StereographicMetric.E4
  let V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
  let B := Metric.ball (0 : E4) 1
  let C := Metric.closedBall (0 : E4) 1
  let S := ↥(Metric.sphere (0 : E4) 1)
  let μ := (volume : Measure E4).restrict B
  let σ : Measure S := (volume : Measure E4).toSphere
  let b := S4StereographicMetric.basis
  let D := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i)
  ∀ p : ℝ≥0∞, ∀ [Fact (1 ≤ p)], (p = 2 ∨ p = 3) →
    let U := Lp V p μ
    let B₀ := Lp V p σ
    let Jets := U × (Fin 4 → U)
    let weak := fun (a : Jets) =>
      ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
        ∀ i : Fin 4,
          (∫ x : E4, ψ x • a.2 i x ∂μ) = -(∫ x : E4, D ψ i x • a.1 x ∂μ)
    let agrees := fun (a : Jets) (F : E4 → V) =>
      (fun x : E4 => a.1 x) =ᵐ[μ] F ∧
      ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[μ] fun x => fderiv ℝ F x (b i)
    ∀ (X : Submodule ℝ Jets) (tr : X →L[ℝ] B₀),
      (X : Set Jets) = {a | weak a} →
      (∀ (a : X) (F : E4 → V), ContDiff ℝ ∞ F → HasCompactSupport F → agrees a.val F →
        (fun θ : S => tr a θ) =ᵐ[σ] fun θ => F (θ : E4)) →
      (∀ a : X, ∃ (F : ℕ → E4 → V) (v : ℕ → X),
        (∀ m, ContDiff ℝ ∞ (F m) ∧ HasCompactSupport (F m) ∧ agrees (v m).val (F m)) ∧
        Tendsto v atTop (nhds a)) →
      ∃ A : ℝ, 0 < A ∧
        ∀ g : E4 → Matrix (Fin 4) (Fin 4) ℝ,
          (∀ i j, ContDiff ℝ ∞ (fun x => g x i j)) → (∀ x ∈ C, (g x).PosDef) →
          ∃ (ρ : E4 → ℝ) (β : S → ℝ) (G : E4 → Matrix (Fin 4) (Fin 4) ℝ) (n : S → Fin 4 → ℝ)
            (P : (Fin 4 → X) →L[ℝ] (Fin 4 → X)),
            ContDiff ℝ ∞ ρ ∧ Measurable β ∧ (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) ∧
            (∀ x ∈ C, 0 < ρ x ∧ ρ x = Real.sqrt (g x).det ∧ G x = ρ x • (g x)⁻¹) ∧
            (∀ θ : S,
              let x : E4 := θ
              let u := fun i : Fin 4 => x i
              let t := Real.sqrt (dotProduct u (((g x)⁻¹).mulVec u))
              0 < β θ ∧ β θ = ρ x * t ∧ n θ = t⁻¹ • ((g x)⁻¹).mulVec u ∧
              ∀ j : Fin 4, ∑ i : Fin 4, u i * G x i j = β θ * n θ j) ∧
            (∀ a : Fin 4 → X, ∀ i : Fin 4,
              ((fun x : E4 => (P a i).val.1 x) =ᵐ[μ] fun x => ∑ j : Fin 4, G x i j • (a j).val.1 x) ∧
              (∀ k : Fin 4, (fun x : E4 => (P a i).val.2 k x) =ᵐ[μ] fun x =>
                ∑ j : Fin 4, (D (fun y => G y i j) k x • (a j).val.1 x + G x i j • (a j).val.2 k x)) ∧
              ((fun θ : S => tr (P a i) θ) =ᵐ[σ] fun θ =>
                ∑ j : Fin 4, G (θ : E4) i j • tr (a j) θ)) ∧
            (∀ a : Fin 4 → X,
              let δg := fun x : E4 => -(ρ x)⁻¹ •
                (∑ i : Fin 4, ∑ j : Fin 4,
                  (D (fun y => G y i j) i x • (a j).val.1 x + G x i j • (a j).val.2 i x))
              let an := fun θ : S => ∑ j : Fin 4, n θ j • tr (a j) θ
              let δe := fun x : E4 => -(∑ i : Fin 4, (P a i).val.2 i x)
              let en := fun θ : S => ∑ i : Fin 4, (θ : E4) i • tr (P a i) θ
              (δe =ᵐ[μ] fun x => ρ x • δg x) ∧ (en =ᵐ[σ] fun θ => β θ • an θ) ∧
              (δe =ᵐ[μ] 0 ↔ δg =ᵐ[μ] 0) ∧ (en =ᵐ[σ] 0 ↔ an =ᵐ[σ] 0)) ∧
            ∀ (η₀ η₁ : ℝ), 0 ≤ η₀ → 0 ≤ η₁ →
              (∀ x ∈ C, ∀ i j : Fin 4, |(G x - 1) i j| ≤ η₀) →
              (∀ x ∈ C, ∀ i j k : Fin 4, |D (fun y => G y i j) k x| ≤ η₁) →
              ∀ a : Fin 4 → X,
                ‖P a - a‖ ≤ A * (η₀ + η₁) * ‖a‖ ∧
                ∀ i j : Fin 4,
                  ‖((P a j).val.2 i - (P a i).val.2 j) - ((a j).val.2 i - (a i).val.2 j)‖ ≤
                    2 * A * (η₀ + η₁) * ‖a‖
) := by
  dsimp only
  intro p hp pCases X tr hX hSound hApprox
  have hInjective : ∀ a b : X, a.val.1 = b.val.1 → a = b := by
    have carrier := the_actual_unit_ball_has_both_adjoint_first_jet_trace_carriers p pCases
    let Y := carrier.choose
    have hY := carrier.choose_spec.choose_spec.1
    have hSame : X = Y := SetLike.coe_injective (hX.trans hY.symm)
    rw [hSame]
    exact carrier.choose_spec.choose_spec.2.2.2.1
  refine ⟨4, by norm_num, ?_⟩
  intro g hg hPos
  have hMetric :=
    OriginalUnitBallMetricSuppliesItsActualDensityAndConormalBounds.the_same_unit_ball_metric_supplies_its_actual_density_and_conormal_bounds
      g hg hPos
  obtain ⟨ρ, β, G, n, mρ, _, mβ, _, _, _, m₀, m₁, hρ, hβ, hG, hPosBounds,
    hBulk, hConormal, _, _, hCoeff, hD⟩ := hMetric
  have hρpos (x : E4) (hx : x ∈ closedBallSet) : 0 < ρ x :=
    hPosBounds.1.trans_le (hBulk x hx).2.2.1
  have hβpos (θ : Sphere) : 0 < β θ :=
    hPosBounds.2.2.1.trans_le (hConormal θ).2.2.1
  have hConormalEq (θ : Sphere) (j : Fin 4) :
      ∑ i : Fin 4, (θ : E4) i * G (θ : E4) i j = β θ * n θ j :=
    (hConormal θ).2.2.2.2.2.2.2 j
  obtain ⟨P, _, hRows⟩ := matrix_multiply X tr hX hSound hApprox G m₀ m₁
    hPosBounds.2.2.2.2.2.2.1 hPosBounds.2.2.2.2.2.2.2 hG hCoeff hD
  refine ⟨ρ, β, G, n, P, hρ, hβ, hG, ?_, ?_, hRows, ?_, ?_⟩
  · intro x hx
    exact ⟨hρpos x hx, (hBulk x hx).1, (hBulk x hx).2.1⟩
  · intro θ
    have h := hConormal θ
    exact ⟨hβpos θ, h.1, h.2.1, hConormalEq θ⟩
  · exact signed_normal_rows tr G P ρ β n hρpos hβpos hConormalEq hRows
  · exact metric_difference tr hX hSound hApprox hInjective G hG P hRows

#print axioms the_actual_unit_ball_has_both_adjoint_first_jet_trace_carriers
#print axioms the_same_metric_carries_its_actual_first_order_normal_graph

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallMetricCarriesItsActualFirstOrderNormalGraph
