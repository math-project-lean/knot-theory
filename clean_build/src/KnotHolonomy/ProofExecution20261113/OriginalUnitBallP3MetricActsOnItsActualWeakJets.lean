import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3TraceHasItsActualBoundaryMultiplier
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Normed.Operator.NormedSpace

noncomputable section
open MeasureTheory Set Filter Function Metric WithLp
open scoped ContDiff ENNReal NNReal Topology BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3MetricActsOnItsActualWeakJets

universe u

open private scaled_read_linear from KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3TraceHasItsActualBoundaryMultiplier

private abbrev E4 := S4StereographicMetric.E4
private abbrev V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
private abbrev Sphere := ↥(sphere (0 : E4) 1)
private abbrev surf : Measure Sphere := (volume : Measure E4).toSphere
private abbrev ballSet : Set E4 := ball (0 : E4) 1
private abbrev bulk : Measure E4 := (volume : Measure E4).restrict ballSet
private abbrev basis := S4StereographicMetric.basis
private abbrev pstar : ℝ≥0∞ := ENNReal.ofReal (3 / 2)

private theorem finite_bulk : IsFiniteMeasure bulk := by
  apply isFiniteMeasure_restrict.mpr
  exact ne_of_lt ((measure_mono ball_subset_closedBall).trans_lt
    ((isCompact_closedBall (0 : E4) 1).measure_lt_top (μ := volume)))

private theorem bounded_continuous_memLp {Z : Type u} [TopologicalSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    {s : Set Z} (hs : IsCompact s) (ha : ∀ᵐ x ∂μ, x ∈ s)
    {w : Z → ℝ} (hw : Continuous w) : MemLp w pstar μ := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hw.continuousOn
  exact (memLp_top_of_bound hw.measurable.aestronglyMeasurable C
    (ha.mono fun x hx => hC x hx)).mono_exponent le_top

private theorem bulk_memLp {w : E4 → ℝ} (hw : Continuous w) : MemLp w pstar bulk := by
  let _ : IsFiniteMeasure bulk := finite_bulk
  exact bounded_continuous_memLp (isCompact_closedBall (0 : E4) 1)
    ((ae_restrict_mem (μ := volume) isOpen_ball.measurableSet).mono
      fun _ hx => ball_subset_closedBall hx) hw

local instance : ENNReal.HolderConjugate pstar 3 where
  inv_add_inv_eq_inv := by
    have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := (ENNReal.ofReal_ofNat 3).symm
    change (ENNReal.ofReal (3 / 2 : ℝ))⁻¹ + (3 : ℝ≥0∞)⁻¹ = (1 : ℝ≥0∞)⁻¹
    rw [h3, ← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (3 / 2 : ℝ)),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (3 : ℝ)),
      ← ENNReal.ofReal_add (by norm_num : 0 ≤ (3 / 2 : ℝ)⁻¹) (by norm_num : 0 ≤ (3 : ℝ)⁻¹)]
    norm_num

private theorem weighted_integrable {Z : Type u} [MeasurableSpace Z]
    {μ : Measure Z} {w : Z → ℝ} (hw : MemLp w pstar μ) (f : Lp V 3 μ) :
    Integrable (fun x => w x • f x) μ := by
  have h := (ContinuousLinearMap.lsmul ℝ ℝ :
    ℝ →L[ℝ] V →L[ℝ] V).memLp_of_bilin 1 hw (Lp.memLp f)
  exact memLp_one_iff_integrable.mp h

private abbrev U := Lp V 3 bulk
private abbrev B₀ := Lp V 3 surf
private abbrev B₁ := Lp V 3 (surf.prod surf)
private abbrev FirstJets := U × (Fin 4 → U)

private abbrev dtest (i : Fin 4) (ψ : E4 → ℝ) (x : E4) : ℝ :=
  fderiv ℝ ψ x (basis i)

private theorem continuous_dtest {ψ : E4 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (i : Fin 4) :
    Continuous (dtest i ψ) :=
  (hψ.continuous_fderiv (by simp)).clm_apply continuous_const

private abbrev represents (F : E4 → V) (a : FirstJets) : Prop :=
  (fun x : E4 => a.1 x) =ᵐ[bulk] F ∧
    ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[bulk] fun x => fderiv ℝ F x (basis i)

private abbrev weakFirstSet : Set FirstJets := {a |
  ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ballSet →
    ∀ i : Fin 4, (∫ x : E4, ψ x • a.2 i x ∂bulk) =
      -(∫ x : E4, dtest i ψ x • a.1 x ∂bulk)}

private abbrev TraceAmbient := B₀ × B₁

private abbrev traceGap (h : Sphere → V) (q : Sphere × Sphere) : V :=
  (Real.arccos (inner ℝ (q.1 : E4) (q.2 : E4)) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)

private abbrev traceGraph : Set TraceAmbient :=
  {a | (fun q : Sphere × Sphere => a.2 q) =ᵐ[surf.prod surf] traceGap (fun q : Sphere => a.1 q)}


private abbrev actualTraceAgreement (Trace : Submodule ℝ TraceAmbient) (X : Submodule ℝ FirstJets)
    (tr : X →L[ℝ] Trace) : Prop :=
  ∀ (F : E4 → V) (a : X), ContDiff ℝ ∞ F → HasCompactSupport F → represents F a.val →
    (fun x : Sphere => (tr a).val.1 x) =ᵐ[surf] (fun x => F (x : E4))

private abbrev actualTraceApproximation (X : Submodule ℝ FirstJets) : Prop :=
  ∀ a : X, ∃ (F : ℕ → E4 → V) (c : ℕ → X),
    (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n) ∧ represents (F n) (c n).val) ∧
    Tendsto c atTop (nhds a)



private theorem bounded_coefficient_mem_norm {Z : Type u} [MeasurableSpace Z]
    {μ : Measure Z} (w : Z → ℝ) {C : ℝ} (hC : 0 ≤ C) (hw : Measurable w)
    (hBound : ∀ᵐ x ∂μ, |w x| ≤ C) (f : Lp V 3 μ) :
    ∃ hf : MemLp (fun x => w x • f x) 3 μ, ‖hf.toLp _‖ ≤ C * ‖f‖ := by
  let read := fun x => w x • f x
  have hM : AEStronglyMeasurable read μ :=
    hw.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f)
  have hle : ∀ᵐ x ∂μ, ‖read x‖ ≤ C * ‖f x‖ := by
    filter_upwards [hBound] with x hx
    exact (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hf : MemLp read 3 μ := (Lp.memLp f).of_le_mul hM hle
  refine ⟨hf, ?_⟩
  rw [Lp.norm_toLp, Lp.norm_def]
  calc
    _ ≤ (ENNReal.ofReal C * eLpNorm f 3 μ).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_ne_top)
        (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hM hle 3)
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]

private theorem multiply_lp_coefficient {Z : Type u} [MeasurableSpace Z]
    {μ : Measure Z} (w : Z → ℝ) {C : ℝ} (hC : 0 ≤ C) (hw : Measurable w)
    (hBound : ∀ᵐ x ∂μ, |w x| ≤ C) :
    ∃ M : Lp V 3 μ →L[ℝ] Lp V 3 μ,
      (∀ f, ‖M f‖ ≤ C * ‖f‖) ∧
      ∀ f, (fun x => M f x) =ᵐ[μ] fun x => w x • f x := by
  choose hM hN using bounded_coefficient_mem_norm w hC hw hBound
  let mul := scaled_read_linear (id : Z → Z) (Measure.QuasiMeasurePreserving.id μ) w hM
  let M := mul.mkContinuous C hN
  exact ⟨M,hN,fun f => (hM f).coeFn_toLp⟩

private theorem scalar_weak_product
    {w ψ : E4 → ℝ} (hw : ContDiff ℝ ∞ w) (hψ : ContDiff ℝ ∞ ψ)
    (i : Fin 4) (f g p dp : U)
    (hp : (fun x : E4 => p x) =ᵐ[bulk] (fun x => w x • f x))
    (hdp : (fun x : E4 => dp x) =ᵐ[bulk] (fun x => dtest i w x • f x + w x • g x))
    (hWeak : (∫ x : E4, (ψ x * w x) • g x ∂bulk) =
      -(∫ x : E4, dtest i (fun x => ψ x * w x) x • f x ∂bulk)) :
    (∫ x : E4, ψ x • dp x ∂bulk) = -(∫ x : E4, dtest i ψ x • p x ∂bulk) := by
  have id (x : E4) : dtest i (fun z => ψ z * w z) x = ψ x * dtest i w x + w x * dtest i ψ x := by
    unfold dtest
    rw [fderiv_fun_mul (hψ.differentiable (by simp) x) (hw.differentiable (by simp) x)]
    rfl
  let A : E4 → V := fun x => (ψ x * dtest i w x) • f x
  let B : E4 → V := fun x => (ψ x * w x) • g x
  let C : E4 → V := fun x => (w x * dtest i ψ x) • f x
  have hA : Integrable A bulk := weighted_integrable
    (bulk_memLp (hψ.continuous.mul (continuous_dtest hw i))) f
  have hB : Integrable B bulk := weighted_integrable
    (bulk_memLp (hψ.continuous.mul hw.continuous)) g
  have hC : Integrable C bulk := weighted_integrable
    (bulk_memLp (hw.continuous.mul (continuous_dtest hψ i))) f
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
private theorem multiply_scalar_weak_jet
    (X : Submodule ℝ FirstJets) (hX : (X : Set FirstJets) = weakFirstSet)
    (w : E4 → ℝ) (m₀ m₁ : ℝ) (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁)
    (hw : ContDiff ℝ ∞ w) (hVal : ∀ᵐ x ∂bulk, |w x| ≤ m₀)
    (hDer : ∀ k : Fin 4, ∀ᵐ x ∂bulk, |dtest k w x| ≤ m₁) :
    ∃ L : X →L[ℝ] X, (∀ a : X, ‖L a‖ ≤ (m₀+m₁) * ‖a‖) ∧
      ∀ a : X, ((fun x : E4 => (L a).val.1 x) =ᵐ[bulk] fun x => w x • a.val.1 x) ∧
        ∀ k : Fin 4, (fun x : E4 => (L a).val.2 k x) =ᵐ[bulk]
          fun x => dtest k w x • a.val.1 x + w x • a.val.2 k x := by
  obtain ⟨M,hMNorm,hMValue⟩ := multiply_lp_coefficient w hm₀ hw.continuous.measurable hVal
  choose D hDNorm hDValue using fun k : Fin 4 =>
    multiply_lp_coefficient (dtest k w) hm₁ (continuous_dtest hw k).measurable (hDer k)
  let fst := ContinuousLinearMap.fst ℝ U (Fin 4 → U)
  let snd := ContinuousLinearMap.snd ℝ U (Fin 4 → U)
  let q : FirstJets →L[ℝ] (Fin 4 → U) := ContinuousLinearMap.pi fun k =>
    (D k).comp fst + M.comp ((ContinuousLinearMap.proj k).comp snd)
  let P : FirstJets →L[ℝ] FirstJets := (M.comp fst).prod q
  have read₀ (a : X) : (fun x : E4 => (P a.val).1 x) =ᵐ[bulk]
      fun x => w x • a.val.1 x := hMValue a.val.1
  have read₁ (a : X) (k : Fin 4) : (fun x : E4 => (P a.val).2 k x) =ᵐ[bulk]
      fun x => dtest k w x • a.val.1 x + w x • a.val.2 k x :=
    (Lp.coeFn_add (D k a.val.1) (M (a.val.2 k))).trans
      ((hDValue k a.val.1).add (hMValue (a.val.2 k)))
  have hP (a : X) : P a.val ∈ X := by
    change P a.val ∈ (X : Set FirstJets)
    rw [hX]
    have ha : a.val ∈ (X : Set FirstJets) := a.property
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

private abbrev first_read (X : Submodule ℝ FirstJets) : X →L[ℝ] U :=
  (ContinuousLinearMap.fst ℝ U (Fin 4 → U)).comp X.subtypeL

private abbrev deriv_read (X : Submodule ℝ FirstJets) (k : Fin 4) : X →L[ℝ] U :=
  (ContinuousLinearMap.proj k).comp ((ContinuousLinearMap.snd ℝ U (Fin 4 → U)).comp X.subtypeL)

private abbrev trace_read (Trace : Submodule ℝ TraceAmbient) (X : Submodule ℝ FirstJets)
    (tr : X →L[ℝ] Trace) : X →L[ℝ] B₀ :=
  ((ContinuousLinearMap.fst ℝ B₀ B₁).comp Trace.subtypeL).comp tr

set_option backward.isDefEq.respectTransparency true in
private theorem trace_of_scalar_product
    (Trace : Submodule ℝ TraceAmbient) (X : Submodule ℝ FirstJets) (tr : X →L[ℝ] Trace)
    (hSound : actualTraceAgreement Trace X tr) (hApprox : actualTraceApproximation X)
    (w : E4 → ℝ) (hw : ContDiff ℝ ∞ w) (L : X →L[ℝ] X)
    (hMul : ∀ a : X, ((fun x : E4 => (L a).val.1 x) =ᵐ[bulk] fun x => w x • a.val.1 x) ∧
      ∀ k : Fin 4, (fun x : E4 => (L a).val.2 k x) =ᵐ[bulk]
        fun x => dtest k w x • a.val.1 x + w x • a.val.2 k x) :
    ∀ a : X, (fun q : Sphere => (tr (L a)).val.1 q) =ᵐ[surf]
      fun q => w (q : E4) • (tr a).val.1 q := by
  let wS : Sphere → ℝ := fun q => w (q : E4)
  have hs : Continuous wS := hw.continuous.comp continuous_subtype_val
  let _ : CompactSpace Sphere := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E4) 1)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hs.continuousOn
  have hSBound : ∀ᵐ q ∂surf, |wS q| ≤ max C 0 := ae_of_all _ fun q =>
    (hC q (mem_univ q)).trans (le_max_left _ _)
  obtain ⟨Mb,_,hMb⟩ := multiply_lp_coefficient wS (le_max_right C 0) hs.measurable hSBound
  let τ := trace_read Trace X tr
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
  have hTest (n : ℕ) : τ (L (c n)) = Mb (τ (c n)) := by
    obtain ⟨hF,hCompact,hRep⟩ := hc n
    apply Lp.ext
    let product : E4 → V := fun x => w x • F n x
    have hProductSmooth : ContDiff ℝ ∞ product := hw.smul hF
    have hProductCompact : HasCompactSupport product :=
      HasCompactSupport.smul_left (f := w) (f' := F n) hCompact
    have hLeft : (fun q : Sphere => τ (L (c n)) q) =ᵐ[surf] fun q => product (q : E4) :=
      hSound product (L (c n)) hProductSmooth hProductCompact (hData n)
    have hRight : (fun q : Sphere => τ (c n) q) =ᵐ[surf] fun q => F n (q : E4) :=
      hSound (F n) (c n) hF hCompact hRep
    filter_upwards [hLeft,hRight,hMb (τ (c n))] with q h₀ h₁ h₂
    change τ (L (c n)) q = wS q • F n (q : E4) at h₀
    change τ (c n) q = F n (q : E4) at h₁
    change Mb (τ (c n)) q = wS q • τ (c n) q at h₂
    change τ (L (c n)) q = Mb (τ (c n)) q
    rw [h₀,h₂,h₁]
  have hLeft := ((τ.comp L).continuous.tendsto a).comp hcLim
  have hRight := ((Mb.comp τ).continuous.tendsto a).comp hcLim
  have hEqual : τ (L a) = Mb (τ a) :=
    tendsto_nhds_unique hLeft (hRight.congr' (Eventually.of_forall fun n => (hTest n).symm))
  change (fun q : Sphere => τ (L a) q) =ᵐ[surf] fun q => wS q • τ a q
  rw [hEqual]
  exact hMb (τ a)



private theorem sum_lp_reads {Z : Type u} [MeasurableSpace Z] {μ : Measure Z}
    (f : Fin 4 → Lp V 3 μ) (read : Fin 4 → Z → V)
    (h : ∀ j, (fun x => f j x) =ᵐ[μ] read j) :
    (fun x => (∑ j : Fin 4, f j) x) =ᵐ[μ] fun x => ∑ j : Fin 4, read j x := by
  refine (Lp.coeFn_fun_finsetSum Finset.univ f).trans ?_
  have H : ∀ᵐ x ∂μ, ∀ j, f j x = read j x := ae_all_iff.2 h
  filter_upwards [H] with x hx
  exact Finset.sum_congr rfl fun j _ => hx j



private def matrix_action {A : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (L : Fin 4 → Fin 4 → A →L[ℝ] A) : (Fin 4 → A) →L[ℝ] (Fin 4 → A) :=
  ContinuousLinearMap.pi fun i => ∑ j : Fin 4, (L i j).comp (ContinuousLinearMap.proj j)

private theorem matrix_action_apply {A : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (L : Fin 4 → Fin 4 → A →L[ℝ] A) (a : Fin 4 → A) (i : Fin 4) :
    matrix_action L a i = ∑ j : Fin 4, L i j (a j) := by
  change (∑ j : Fin 4, (L i j).comp (ContinuousLinearMap.proj j)) a = _
  rw [sum_apply]
  rfl

private theorem matrix_action_bound {A : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (L : Fin 4 → Fin 4 → A →L[ℝ] A) (C : ℝ) (hC : 0 ≤ C)
    (hNorm : ∀ i j (z : A), ‖L i j z‖ ≤ C * ‖z‖) :
    ‖matrix_action L‖ ≤ 4 * C := by
  have h4 : 0 ≤ 4*C := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ h4
  intro a
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg h4 (norm_nonneg _))).2 fun i => ?_
  rw [matrix_action_apply]
  calc
    _ ≤ ∑ j : Fin 4, ‖L i j (a j)‖ := norm_sum_le Finset.univ (fun j => L i j (a j))
    _ ≤ ∑ _ : Fin 4, C * ‖a‖ := Finset.sum_le_sum fun j _ =>
      (hNorm i j (a j)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm a j) hC)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private theorem matrix_action_read {A Z : Type u}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [MeasurableSpace Z] {μ : Measure Z}
    (L : Fin 4 → Fin 4 → A →L[ℝ] A) (a : Fin 4 → A) (i : Fin 4)
    (readCLM : A →L[ℝ] Lp V 3 μ) (read : Fin 4 → Z → V)
    (hRead : ∀ j, (fun x => readCLM (L i j (a j)) x) =ᵐ[μ] read j) :
    (fun x => readCLM (matrix_action L a i) x) =ᵐ[μ]
      fun x => ∑ j : Fin 4, read j x := by
  rw [matrix_action_apply,map_sum]
  exact sum_lp_reads _ _ hRead



private abbrev nativeGroup (X : Submodule ℝ FirstJets) : NormedAddCommGroup X := inferInstance
private abbrev nativeSpace (X : Submodule ℝ FirstJets) : NormedSpace ℝ X := inferInstance

private abbrev nativeMatrixAction (X : Submodule ℝ FirstJets)
    (L : Fin 4 → Fin 4 → X →L[ℝ] X) : (Fin 4 → X) →L[ℝ] (Fin 4 → X) :=
  @matrix_action (↥X) (nativeGroup X) (nativeSpace X) L


private theorem native_matrix_bound (X : Submodule ℝ FirstJets)
    (L : Fin 4 → Fin 4 → X →L[ℝ] X) (C : ℝ) (hC : 0 ≤ C)
    (hNorm : ∀ i j (z : X), ‖L i j z‖ ≤ C * ‖z‖) :
    ‖nativeMatrixAction X L‖ ≤ 4 * C :=
  @matrix_action_bound (↥X) (nativeGroup X) (nativeSpace X) L C hC hNorm

private theorem native_matrix_read {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    (X : Submodule ℝ FirstJets) (L : Fin 4 → Fin 4 → X →L[ℝ] X) (a : Fin 4 → X) (i : Fin 4)
    (readCLM : X →L[ℝ] Lp V 3 μ) (read : Fin 4 → Z → V)
    (hRead : ∀ j, (fun x => readCLM (L i j (a j)) x) =ᵐ[μ] read j) :
    (fun x => readCLM (nativeMatrixAction X L a i) x) =ᵐ[μ]
      fun x => ∑ j : Fin 4, read j x :=
  @matrix_action_read (↥X) Z (nativeGroup X) (nativeSpace X) _ μ L a i readCLM read hRead

private abbrev ScalarProductExists
    (Trace : Submodule ℝ TraceAmbient) (X : Submodule ℝ FirstJets) (tr : X →L[ℝ] Trace)
    (w : E4 → ℝ) (m₀ m₁ : ℝ) : Prop :=
  ∃ L : X →L[ℝ] X, (∀ a : X, ‖L a‖ ≤ (m₀+m₁) * ‖a‖) ∧
    (∀ a : X, ((fun x : E4 => (L a).val.1 x) =ᵐ[bulk] fun x => w x • a.val.1 x) ∧
      ∀ k : Fin 4, (fun x : E4 => (L a).val.2 k x) =ᵐ[bulk]
        fun x => dtest k w x • a.val.1 x + w x • a.val.2 k x) ∧
    (∀ a : X, (fun q : Sphere => (tr (L a)).val.1 q) =ᵐ[surf]
      fun q => w (q : E4) • (tr a).val.1 q)

set_option backward.isDefEq.respectTransparency true in
private theorem scalar_product_with_trace
    (Trace : Submodule ℝ TraceAmbient) (X : Submodule ℝ FirstJets) (tr : X →L[ℝ] Trace)
    (hX : (X : Set FirstJets) = weakFirstSet)
    (hSound : actualTraceAgreement Trace X tr) (hApprox : actualTraceApproximation X)
    (w : E4 → ℝ) (m₀ m₁ : ℝ) (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁)
    (hw : ContDiff ℝ ∞ w) (hVal : ∀ᵐ x ∂bulk, |w x| ≤ m₀)
    (hDer : ∀ k : Fin 4, ∀ᵐ x ∂bulk, |dtest k w x| ≤ m₁) :
    ScalarProductExists Trace X tr w m₀ m₁ := by
  obtain ⟨L,hN,hRead⟩ := multiply_scalar_weak_jet X hX w m₀ m₁ hm₀ hm₁ hw hVal hDer
  exact ⟨L,hN,hRead,trace_of_scalar_product Trace X tr hSound hApprox w hw L hRead⟩

private abbrev MatrixProductExists
    (Trace : Submodule ℝ TraceAmbient) (X : Submodule ℝ FirstJets) (tr : X →L[ℝ] Trace)
    (G : E4 → Matrix (Fin 4) (Fin 4) ℝ) (m₀ m₁ : ℝ) : Prop :=
  ∃ multiply : (Fin 4 → X) →L[ℝ] (Fin 4 → X),
          ‖multiply‖ ≤ 4 * (m₀ + m₁) ∧
          ∀ a : Fin 4 → X, ∀ i : Fin 4,
            ((fun x : E4 => (multiply a i).val.1 x) =ᵐ[bulk]
              fun x => ∑ j : Fin 4, G x i j • (a j).val.1 x) ∧
            (∀ k : Fin 4, (fun x : E4 => (multiply a i).val.2 k x) =ᵐ[bulk]
              fun x => ∑ j : Fin 4, ((fderiv ℝ (fun y : E4 => G y i j) x (basis k)) • (a j).val.1 x +
                G x i j • (a j).val.2 k x)) ∧
            ((fun θ : Sphere => (tr (multiply a i)).val.1 θ) =ᵐ[surf]
              fun θ => ∑ j : Fin 4, G (θ : E4) i j • (tr (a j)).val.1 θ)

set_option backward.isDefEq.respectTransparency true in
private theorem assemble_metric_rows
    (Trace : Submodule ℝ TraceAmbient) (X : Submodule ℝ FirstJets) (tr : X →L[ℝ] Trace)
    (G : E4 → Matrix (Fin 4) (Fin 4) ℝ) (m₀ m₁ : ℝ) (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁)
    (hScalar : ∀ i j : Fin 4, ScalarProductExists Trace X tr (fun x => G x i j) m₀ m₁) :
    MatrixProductExists Trace X tr G m₀ m₁ := by
  let L (i j : Fin 4) : X →L[ℝ] X := Classical.choose (hScalar i j)
  have hEach (i j : Fin 4) := Classical.choose_spec (hScalar i j)
  have hC : 0 ≤ m₀+m₁ := add_nonneg hm₀ hm₁
  let action : (Fin 4 → X) →L[ℝ] (Fin 4 → X) := nativeMatrixAction X L
  have hLNorm (i j : Fin 4) (a : X) : ‖L i j a‖ ≤ (m₀+m₁) * ‖a‖ := (hEach i j).1 a
  have hActionNorm := native_matrix_bound X L (m₀+m₁) hC hLNorm
  refine ⟨action,hActionNorm,?_⟩
  intro a i
  refine ⟨?_,?_,?_⟩
  · exact native_matrix_read (Z := E4) X L a i (first_read X) _
      (fun j => ((hEach i j).2.1 (a j)).1)
  · intro k
    exact native_matrix_read (Z := E4) X L a i (deriv_read X k) _
      (fun j => ((hEach i j).2.1 (a j)).2 k)
  · exact native_matrix_read (Z := Sphere) X L a i (trace_read Trace X tr) _
      (fun j => (hEach i j).2.2 (a j))


private abbrev ActualMetricJetMultiplication : Prop :=
  ∀ (Trace : Submodule ℝ TraceAmbient),
    (Trace : Set TraceAmbient) = traceGraph →
    ∀ (X : Submodule ℝ FirstJets) (tr : X →L[ℝ] Trace),
      (X : Set FirstJets) = weakFirstSet →
      actualTraceAgreement Trace X tr → actualTraceApproximation X →
      ∀ (G : E4 → Matrix (Fin 4) (Fin 4) ℝ)
        (m₀ m₁ : ℝ),
        0 ≤ m₀ → 0 ≤ m₁ →
        (∀ i j, ContDiff ℝ ∞ (fun x : E4 => G x i j)) →
        (∀ i j, ∀ᵐ x ∂bulk, |G x i j| ≤ m₀) →
        (∀ i j k, ∀ᵐ x ∂bulk, |fderiv ℝ (fun x : E4 => G x i j) x (basis k)| ≤ m₁) →
        ∃ multiply : (Fin 4 → X) →L[ℝ] (Fin 4 → X),
          ‖multiply‖ ≤ 4 * (m₀ + m₁) ∧
          ∀ a : Fin 4 → X, ∀ i : Fin 4,
            ((fun x : E4 => (multiply a i).val.1 x) =ᵐ[bulk]
              fun x => ∑ j : Fin 4, G x i j • (a j).val.1 x) ∧
            (∀ k : Fin 4, (fun x : E4 => (multiply a i).val.2 k x) =ᵐ[bulk]
              fun x => ∑ j : Fin 4, ((fderiv ℝ (fun y : E4 => G y i j) x (basis k)) • (a j).val.1 x +
                G x i j • (a j).val.2 k x)) ∧
            ((fun θ : Sphere => (tr (multiply a i)).val.1 θ) =ᵐ[surf]
              fun θ => ∑ j : Fin 4, G (θ : E4) i j • (tr (a j)).val.1 θ)

set_option backward.isDefEq.respectTransparency true in
private theorem multiplyMetricRows : ActualMetricJetMultiplication := by
  intro Trace hTrace X tr hX hSound hApprox G m₀ m₁ hm₀ hm₁ hG hBound hDer
  exact assemble_metric_rows Trace X tr G m₀ m₁ hm₀ hm₁ fun i j =>
    scalar_product_with_trace Trace X tr hX hSound hApprox (fun x => G x i j)
      m₀ m₁ hm₀ hm₁ (hG i j) (hBound i j) (hDer i j)


theorem the_same_unit_ball_p3_metric_acts_on_its_actual_weak_jets :
  let E4 := S4StereographicMetric.E4
  let V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
  let S := ↥(Metric.sphere (0 : E4) 1)
  let σ : Measure S := (volume : Measure E4).toSphere
  let B := Metric.ball (0 : E4) 1
  let μ := (volume : Measure E4).restrict B
  let b := S4StereographicMetric.basis
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let U := Lp V 3 μ
  let B₀ := Lp V 3 σ
  let B₁ := Lp V 3 (σ.prod σ)
  let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4))
  let gap := fun (h : S → V) (q : S × S) =>
    ((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)
  let weak := fun (a : U × (Fin 4 → U)) =>
    ∀ (ψ : E4 → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
      ∀ i : Fin 4, (∫ x : E4, ψ x • a.2 i x ∂μ) =
        -(∫ x : E4, (fderiv ℝ ψ x (b i)) • a.1 x ∂μ)
  let agrees := fun (F : E4 → V) (a : U × (Fin 4 → U)) =>
    (fun x : E4 => a.1 x) =ᵐ[μ] F ∧
    ∀ i : Fin 4, (fun x : E4 => a.2 i x) =ᵐ[μ] (fun x : E4 => fderiv ℝ F x (b i))
  ∀ (Trace : Submodule ℝ (B₀ × B₁)),
    (Trace : Set (B₀ × B₁)) =
      {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun x : S => a.1 x)} →
    ∀ (X : Submodule ℝ (U × (Fin 4 → U))) (tr : X →L[ℝ] Trace),
      (X : Set (U × (Fin 4 → U))) = {a | weak a} →
      (∀ (F : E4 → V) (a : X), ContDiff ℝ ∞ F → HasCompactSupport F → agrees F a.val →
        (fun θ : S => (tr a).val.1 θ) =ᵐ[σ] (fun θ : S => F (θ : E4))) →
      (∀ a : X, ∃ (F : ℕ → E4 → V) (approx : ℕ → X),
        (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n) ∧ agrees (F n) (approx n).val) ∧
        Filter.Tendsto approx Filter.atTop (nhds a)) →
      ∀ (G : E4 → Matrix (Fin 4) (Fin 4) ℝ)
        (m₀ m₁ : ℝ),
        0 ≤ m₀ → 0 ≤ m₁ →
        (∀ i j, ContDiff ℝ ∞ (fun x : E4 => G x i j)) →
        (∀ i j, ∀ᵐ x ∂μ, |G x i j| ≤ m₀) →
        (∀ i j k, ∀ᵐ x ∂μ, |fderiv ℝ (fun x : E4 => G x i j) x (b k)| ≤ m₁) →
        ∃ multiply : (Fin 4 → X) →L[ℝ] (Fin 4 → X),
          ‖multiply‖ ≤ 4 * (m₀ + m₁) ∧
          ∀ a : Fin 4 → X, ∀ i : Fin 4,
            ((fun x : E4 => (multiply a i).val.1 x) =ᵐ[μ]
              fun x => ∑ j : Fin 4, G x i j • (a j).val.1 x) ∧
            (∀ k : Fin 4, (fun x : E4 => (multiply a i).val.2 k x) =ᵐ[μ]
              fun x => ∑ j : Fin 4, ((fderiv ℝ (fun y : E4 => G y i j) x (b k)) • (a j).val.1 x +
                G x i j • (a j).val.2 k x)) ∧
            ((fun θ : S => (tr (multiply a i)).val.1 θ) =ᵐ[σ]
              fun θ => ∑ j : Fin 4, G (θ : E4) i j • (tr (a j)).val.1 θ) := by
  exact multiplyMetricRows

#print axioms the_same_unit_ball_p3_metric_acts_on_its_actual_weak_jets

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3MetricActsOnItsActualWeakJets
