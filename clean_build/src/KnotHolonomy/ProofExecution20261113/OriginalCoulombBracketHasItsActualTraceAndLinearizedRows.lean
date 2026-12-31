import KnotHolonomy.ProofExecution20261113.OriginalFirstWeakGraphHasItsActualMixedGaugeMultiplications
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallSecondWeakJetsHaveTheirActualContinuousRepresentative
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallGaugeResidualHasItsActualSignedRows
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace Matrix
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000

namespace KnotHolonomy.ProofExecution20261113.OriginalCoulombBracketHasItsActualTraceAndLinearizedRows

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V ClosedBall Sphere μ σ MetricField)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (Jet weakJet)
open OriginalUnitBallSecondWeakJetsHaveTheirActualContinuousRepresentative (Closed readClosed)
open OriginalFirstWeakGraphHasItsActualMixedGaugeMultiplications (FirstJet)
open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (actualTraceGraph)
open OriginalUnitBallGaugeResidualHasItsActualSignedRows
  (BoundaryValue derivative bulkRead signedBoundaryRead)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

def ExpectedActualMixedPhysicalBracketHasSameTrace : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (X : Submodule ℝ (FirstJet V)) (tr : X →L[ℝ] BoundaryValue)
    (Y : Submodule ℝ (Jet V)),
    actualTraceGraph X tr → (Y : Set (Jet V)) = {a | weakJet a} →
    ∃ (B : X →L[ℝ] Y →L[ℝ] X) (C : ℝ), 0 < C ∧
      (∀ a : X, ∀ z : Y, ‖B a z‖ ≤ C * ‖a‖ * ‖z‖) ∧
      ∀ (a : X) (z : Y),
        ((fun x : E4 => (B a z).val.1 x) =ᵐ[μ] fun x => bracket (a.val.1 x) (z.val.1 x)) ∧
        (∀ k, (fun x : E4 => (B a z).val.2 k x) =ᵐ[μ]
          fun x => bracket (a.val.2 k x) (z.val.1 x) + bracket (a.val.1 x) (z.val.2.1 k x)) ∧
        ∀ f : C(Closed, V), readClosed f =ᵐ[μ] (fun x => z.val.1 x) →
          (fun θ : Sphere => tr (B a z) θ) =ᵐ[σ] fun θ =>
            bracket (tr a θ) (f ⟨(θ : E4), Metric.sphere_subset_closedBall θ.property⟩)

def ExpectedActualCoulombLinearizationHasSameSignedRows : Prop :=
  letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  ∀ (X : Submodule ℝ (FirstJet V)) (tr : X →L[ℝ] BoundaryValue)
    (Y : Submodule ℝ (Jet V)),
    actualTraceGraph X tr → (Y : Set (Jet V)) = {a | weakJet a} →
    ∀ (G : MetricField) (a d h : Fin 4 → X) (z : Y) (c : Fin 4 → Lp V 4 μ),
      (∀ i, (fun x : E4 => c i x) =ᵐ[μ] fun x => ∑ j : Fin 4, G x i j • (a j).val.1 x) →
      bulkRead G (fun j => (a j).val) =ᵐ[μ] 0 →
      signedBoundaryRead G (fun j => tr (a j)) =ᵐ[σ] 0 →
      (∀ i, (d i).val = (z.val.2.1 i, z.val.2.2 i)) →
      (∀ i, (fun x : E4 => (h i).val.1 x) =ᵐ[μ]
        fun x => z.val.2.1 i x + bracket ((a i).val.1 x) (z.val.1 x)) →
      (∀ i k, (fun x : E4 => (h i).val.2 k x) =ᵐ[μ]
        fun x => z.val.2.2 i k x + bracket ((a i).val.2 k x) (z.val.1 x) +
          bracket ((a i).val.1 x) (z.val.2.1 k x)) →
      (bulkRead G (fun j => (h j).val) =ᵐ[μ] fun x =>
        (∑ i : Fin 4, ∑ j : Fin 4,
          (derivative (fun y : E4 => G y i j) i x • z.val.2.1 j x +
            G x i j • z.val.2.2 j i x)) +
          ∑ i : Fin 4, bracket (c i x) (z.val.2.1 i x)) ∧
      signedBoundaryRead G (fun j => tr (h j)) =ᵐ[σ] signedBoundaryRead G (fun j => tr (d j))


open OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace (smoothRead)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (L3 weak)
open OriginalUnitBallSecondWeakJetsHaveTheirActualSmoothCriticalCore (D)
open OriginalUnitBallSecondWeakJetsHaveTheirActualContinuousRepresentative
  (the_same_second_weak_jet_has_its_actual_continuous_representative
    the_same_continuous_closed_representative_is_unique)
open OriginalFirstWeakGraphHasItsActualMixedGaugeMultiplications
  (firstRows the_same_mixed_product_has_its_actual_continuous_first_graph_map)
open OriginalUnitBallGaugeResidualHasItsActualSignedRows (metricConormal)

open private memLp_of_continuous tendsto_toLp smooth_weak from
  KnotHolonomy.ProofExecution20261113.OriginalFirstWeakGraphHasItsActualMixedGaugeMultiplications
open private directional_product from
  KnotHolonomy.ProofExecution20261113.OriginalUnitBallStrongWeakJetsHaveTheirActualBilinearRows

set_option Elab.async false
set_option maxRecDepth 4096

private theorem actual_trace_domain_is_first_rows
    (X : Submodule ℝ (FirstJet V)) (tr : X →L[ℝ] BoundaryValue)
    (hTrace : actualTraceGraph X tr) :
    (X : Set (FirstJet V)) = {a | firstRows a} := by
  have hX : (X : Set (FirstJet V)) =
      {a | OriginalUnitBallP3FirstJetsDescendToTheirActualP2Trace.weakJet (p := 3) a} := hTrace.1
  refine hX.trans (Set.ext fun a => ?_)
  constructor
  · intro ha i ψ hψ hS hBall
    exact ha ψ hψ hS hBall i
  · intro ha ψ hψ hS hBall i
    exact ha i ψ hψ hS hBall

private theorem contDiff_direction {F : E4 → V} (hF : ContDiff ℝ ∞ F) (i : Fin 4) :
    ContDiff ℝ ∞ (D F i) :=
  (hF.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

private theorem same_second_graph_smooth_approximants
    (Y : Submodule ℝ (Jet V)) (hY : (Y : Set (Jet V)) = {a | weakJet a}) (z : Y) :
    ∃ (f : C(Closed, V)) (F : ℕ → E4 → V) (q : ℕ → Y),
      (readClosed f =ᵐ[μ] fun x => z.val.1 x) ∧
      (∀ n, ContDiff ℝ ∞ (F n) ∧ HasCompactSupport (F n)) ∧
      (∀ n, (fun x : E4 => (q n).val.1 x) =ᵐ[μ] F n) ∧
      (∀ n k, (fun x : E4 => (q n).val.2.1 k x) =ᵐ[μ] D (F n) k) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x : Closed, ‖F n x - f x‖ < ε) ∧
      Tendsto q atTop (𝓝 z) := by
  obtain ⟨_, _, hApprox⟩ := the_same_second_weak_jet_has_its_actual_continuous_representative V
  have hz : weakJet z.val := by
    have hz : z.val ∈ (Y : Set (Jet V)) := z.property
    rwa [hY] at hz
  obtain ⟨f, F, hf, _, _, hSmooth, hUniform, hVal, _, hD, hDD⟩ := hApprox z.val hz
  let m₀ (n : ℕ) : MemLp (F n) 3 μ := memLp_of_continuous (hSmooth n).1.continuous 3
  let m₁ (n : ℕ) (i : Fin 4) : MemLp (D (F n) i) 3 μ :=
    memLp_of_continuous (contDiff_direction (hSmooth n).1 i).continuous 3
  let m₂ (n : ℕ) (i k : Fin 4) : MemLp (D (D (F n) i) k) 3 μ :=
    memLp_of_continuous (contDiff_direction (contDiff_direction (hSmooth n).1 i) k).continuous 3
  let j (n : ℕ) : Jet V :=
    ((m₀ n).toLp (F n), (fun i => (m₁ n i).toLp (D (F n) i)),
      fun i k => (m₂ n i k).toLp (D (D (F n) i) k))
  have hj (n : ℕ) : j n ∈ Y := by
    change j n ∈ (Y : Set (Jet V))
    rw [hY]
    refine ⟨?_, ?_⟩
    · intro i
      exact smooth_weak (hSmooth n).1 i (m₀ n).coeFn_toLp (m₁ n i).coeFn_toLp
    · intro i k
      exact smooth_weak (contDiff_direction (hSmooth n).1 i) k
        (m₁ n i).coeFn_toLp (m₂ n i k).coeFn_toLp
  let q (n : ℕ) : Y := ⟨j n, hj n⟩
  have hConv : Tendsto j atTop (𝓝 z.val) := by
    exact (tendsto_toLp m₀ hVal).prodMk_nhds
      ((tendsto_pi_nhds.2 fun i => tendsto_toLp (fun n => m₁ n i) (hD i).1).prodMk_nhds
        (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k =>
          tendsto_toLp (fun n => m₂ n i k) (hDD i k)))
  exact ⟨f, F, q, hf, hSmooth, fun n => (m₀ n).coeFn_toLp, fun n k => (m₁ n k).coeFn_toLp,
    hUniform, tendsto_subtype_rng.2 hConv⟩

private def BulkBracketReads
    {X : Submodule ℝ (FirstJet V)} {Y : Submodule ℝ (Jet V)}
    (B : X →L[ℝ] Y →L[ℝ] X) : Prop :=
  ∀ (a : X) (z : Y),
    ((fun x : E4 => (B a z).val.1 x) =ᵐ[μ] fun x => bracket (a.val.1 x) (z.val.1 x)) ∧
    ∀ k, (fun x : E4 => (B a z).val.2 k x) =ᵐ[μ] fun x =>
      bracket (a.val.2 k x) (z.val.1 x) + bracket (a.val.1 x) (z.val.2.1 k x)

private theorem same_smooth_bracket_trace
    {X : Submodule ℝ (FirstJet V)} {Y : Submodule ℝ (Jet V)}
    (tr : X →L[ℝ] BoundaryValue) (hTrace : actualTraceGraph X tr)
    (B : X →L[ℝ] Y →L[ℝ] X) (hReads : BulkBracketReads B)
    (a : X) (z : Y) {A F : E4 → V}
    (hA : ContDiff ℝ ∞ A) (hAC : HasCompactSupport A) (hAR : smoothRead a.val A)
    (hF : ContDiff ℝ ∞ F)
    (hFR : (fun x : E4 => z.val.1 x) =ᵐ[μ] F)
    (hFD : ∀ k, (fun x : E4 => z.val.2.1 k x) =ᵐ[μ] D F k) :
    (fun θ : Sphere => tr (B a z) θ) =ᵐ[σ] fun θ => bracket (A (θ : E4)) (F (θ : E4)) := by
  have hSmooth : ContDiff ℝ ∞ (fun x => bracket (A x) (F x)) :=
    (bracket.contDiff.comp hA).clm_apply hF
  have hSupport : HasCompactSupport (fun x => bracket (A x) (F x)) := by
    refine hAC.mono' ?_
    intro x hx
    change bracket (A x) (F x) ≠ 0 at hx
    apply subset_tsupport
    change A x ≠ 0
    intro h₀
    apply hx
    rw [h₀, map_zero, _root_.zero_apply]
  refine hTrace.2.1 (B a z) _ hSmooth hSupport ⟨?_, ?_⟩
  · refine (hReads a z).1.trans ?_
    filter_upwards [hAR.1, hFR] with x hx hy
    exact congrArg₂ (fun r s => bracket r s) hx hy
  · intro k
    refine (hReads a z).2 k |>.trans ?_
    filter_upwards [hAR.1, hAR.2 k, hFR, hFD k] with x hx hdx hy hdy
    exact (congrArg₂ (· + ·) (congrArg₂ (fun r s => bracket r s) hdx hy)
      (congrArg₂ (fun r s => bracket r s) hx hdy)).trans (directional_product bracket hA hF k x).symm

private theorem ae_bilinear_limit
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (m : W →L[ℝ] W →L[ℝ] W)
    (u v : ℕ → Lp W 3 ν) (u₀ v₀ : Lp W 3 ν)
    (F : ℕ → Ω → W) (f : Ω → W)
    (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 v₀))
    (hF : ∀ θ, Tendsto (fun n => F n θ) atTop (𝓝 (f θ)))
    (hRows : ∀ n, (fun θ : Ω => v n θ) =ᵐ[ν] fun θ => m (u n θ) (F n θ)) :
    (fun θ : Ω => v₀ θ) =ᵐ[ν] fun θ => m (u₀ θ) (f θ) := by
  obtain ⟨s, hs, hUS⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  have hVS : Tendsto (fun n => v (s n)) atTop (𝓝 v₀) := hv.comp hs.tendsto_atTop
  obtain ⟨r, hr, hVSr⟩ := (tendstoInMeasure_of_tendsto_Lp hVS).exists_seq_tendsto_ae
  filter_upwards [hUS, hVSr, ae_all_iff.mpr hRows] with θ hU hV hRow
  have hVpoint : Tendsto (fun n => m (u (s (r n)) θ) (F (s (r n)) θ))
      atTop (𝓝 (v₀ θ)) := hV.congr fun n => hRow (s (r n))
  have hProduct : Tendsto (fun n => m (u (s (r n)) θ) (F (s (r n)) θ))
      atTop (𝓝 (m (u₀ θ) (f θ))) :=
    (m.continuous₂.tendsto (u₀ θ, f θ)).comp
      ((hU.comp hr.tendsto_atTop).prodMk_nhds ((hF θ).comp (hs.comp hr).tendsto_atTop))
  exact tendsto_nhds_unique hVpoint hProduct

private theorem same_rough_bracket_trace
    {X : Submodule ℝ (FirstJet V)} {Y : Submodule ℝ (Jet V)}
    (tr : X →L[ℝ] BoundaryValue) (hTrace : actualTraceGraph X tr)
    (hY : (Y : Set (Jet V)) = {a | weakJet a})
    (B : X →L[ℝ] Y →L[ℝ] X) (hReads : BulkBracketReads B)
    (hCont : Continuous (fun v : X × Y => B v.1 v.2))
    (a : X) (z : Y) (f : C(Closed, V)) (hf : readClosed f =ᵐ[μ] fun x => z.val.1 x) :
    (fun θ : Sphere => tr (B a z) θ) =ᵐ[σ] fun θ =>
      bracket (tr a θ) (f ⟨(θ : E4), Metric.sphere_subset_closedBall θ.property⟩) := by
  obtain ⟨A, p, hA, hp⟩ := hTrace.2.2 a
  obtain ⟨g, F, q, hg, hF, hFR, hFD, hUniform, hq⟩ := same_second_graph_smooth_approximants Y hY z
  have hgf : g = f := the_same_continuous_closed_representative_is_unique V g f (hg.trans hf.symm)
  subst g
  have hAT : Tendsto (fun n => tr (p n)) atTop (𝓝 (tr a)) := (tr.continuous.tendsto a).comp hp
  have hMix : Tendsto (fun n => B (p n) (q n)) atTop (𝓝 (B a z)) :=
    (hCont.tendsto (a, z)).comp (hp.prodMk_nhds hq)
  have hBT : Tendsto (fun n => tr (B (p n) (q n))) atTop (𝓝 (tr (B a z))) :=
    (tr.continuous.tendsto (B a z)).comp hMix
  have hATread (n : ℕ) : (fun θ : Sphere => tr (p n) θ) =ᵐ[σ] fun θ => A n (θ : E4) :=
    hTrace.2.1 (p n) (A n) (hA n).1 (hA n).2.1 (hA n).2.2
  have hBTread (n : ℕ) :
      (fun θ : Sphere => tr (B (p n) (q n)) θ) =ᵐ[σ] fun θ =>
        bracket (A n (θ : E4)) (F n (θ : E4)) :=
    same_smooth_bracket_trace tr hTrace B hReads (p n) (q n) (hA n).1 (hA n).2.1 (hA n).2.2
      (hF n).1 (hFR n) (hFD n)
  let onSphere (θ : Sphere) : Closed := ⟨(θ : E4), Metric.sphere_subset_closedBall θ.property⟩
  have hFpoint (θ : Sphere) : Tendsto (fun n => F n (θ : E4)) atTop (𝓝 (f (onSphere θ))) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hUniform ε hε] with n hn
    simpa only [dist_eq_norm] using hn (onSphere θ)
  have hProducts (n : ℕ) :
      (fun θ : Sphere => tr (B (p n) (q n)) θ) =ᵐ[σ] fun θ =>
        bracket (tr (p n) θ) (F n (θ : E4)) := by
    refine (hBTread n).trans ?_
    filter_upwards [hATread n] with θ hθ
    exact congrArg (fun v => bracket v (F n (θ : E4))) hθ.symm
  exact ae_bilinear_limit σ bracket (fun n => tr (p n)) (fun n => tr (B (p n) (q n)))
    (tr a) (tr (B a z)) (fun n θ => F n (θ : E4)) (fun θ => f (onSphere θ))
    hAT hBT hFpoint hProducts

theorem the_same_actual_mixed_physical_bracket_has_its_same_trace :
    ExpectedActualMixedPhysicalBracketHasSameTrace := by
  intro X tr Y hTrace hY
  have hX := actual_trace_domain_is_first_rows X tr hTrace
  obtain ⟨C, hC, hMul⟩ :=
    the_same_mixed_product_has_its_actual_continuous_first_graph_map V V V X Y X hX hY hX
  obtain ⟨B, hB, hReads⟩ := hMul bracket
  let M := C * ‖bracket‖ + 1
  have hM : 0 < M :=
    add_pos_of_nonneg_of_pos (mul_nonneg hC.le (ContinuousLinearMap.opNorm_nonneg bracket)) zero_lt_one
  have hBound (a : X) (z : Y) : ‖B a z‖ ≤ M * ‖a‖ * ‖z‖ :=
    (hB a z).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg a)) (norm_nonneg z))
  have hBilinear : IsBoundedBilinearMap ℝ (fun v : X × Y => B v.1 v.2) :=
    { add_left := B.map_add₂
      smul_left := B.map_smul₂
      add_right := fun a => (B a).map_add
      smul_right := fun c a => (B a).map_smul c
      bound := ⟨M, hM, hBound⟩ }
  refine ⟨B, M, hM, hBound, ?_⟩
  intro a z
  exact ⟨(hReads a z).1, (hReads a z).2,
    same_rough_bracket_trace tr hTrace hY B hReads hBilinear.continuous a z⟩

open OriginalUnitBallSecondWeakJetsHaveTheirActualContinuousRepresentative
  (the_same_second_weak_graph_has_its_actual_continuous_read_map)

private theorem actual_bracket_row_as_sum
    {X : Submodule ℝ (FirstJet V)} {Y : Submodule ℝ (Jet V)}
    (B : X →L[ℝ] Y →L[ℝ] X) (hReads : BulkBracketReads B)
    (a d h : X) (z : Y) (i : Fin 4)
    (hd : d.val = (z.val.2.1 i, z.val.2.2 i))
    (h₀ : (fun x : E4 => h.val.1 x) =ᵐ[μ]
      fun x => z.val.2.1 i x + bracket (a.val.1 x) (z.val.1 x))
    (h₁ : ∀ k, (fun x : E4 => h.val.2 k x) =ᵐ[μ]
      fun x => z.val.2.2 i k x + bracket (a.val.2 k x) (z.val.1 x) +
        bracket (a.val.1 x) (z.val.2.1 k x)) :
    h = d + B a z := by
  apply Subtype.ext
  apply Prod.ext
  · change h.val.1 = d.val.1 + (B a z).val.1
    apply Lp.ext
    filter_upwards [h₀, (hReads a z).1, Lp.coeFn_add d.val.1 (B a z).val.1] with x hh hb hadd
    change (d.val.1 + (B a z).val.1) x = d.val.1 x + (B a z).val.1 x at hadd
    rw [hadd, hb, show d.val.1 = z.val.2.1 i from congrArg Prod.fst hd]
    exact hh
  · funext k
    change h.val.2 k = d.val.2 k + (B a z).val.2 k
    apply Lp.ext
    filter_upwards [h₁ k, (hReads a z).2 k, Lp.coeFn_add (d.val.2 k) ((B a z).val.2 k)] with x hh hb hadd
    change (d.val.2 k + (B a z).val.2 k) x = d.val.2 k x + (B a z).val.2 k x at hadd
    rw [hadd, hb, show d.val.2 k = z.val.2.2 i k from congrArg (fun v : FirstJet V => v.2 k) hd]
    simpa only [add_assoc] using hh

private theorem bulk_bracket_algebra
    (R G : Fin 4 → Fin 4 → ℝ) (a : Fin 4 → V) (da : Fin 4 → Fin 4 → V)
    (z : V) (p : Fin 4 → V) (q : Fin 4 → Fin 4 → V) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      (R i j • (p j + bracket (a j) z) +
        G i j • (q j i + bracket (da j i) z + bracket (a j) (p i)))) =
      (∑ i : Fin 4, ∑ j : Fin 4, (R i j • p j + G i j • q j i)) +
        bracket (∑ i : Fin 4, ∑ j : Fin 4, (R i j • a j + G i j • da j i)) z +
        ∑ i : Fin 4, bracket (∑ j : Fin 4, G i j • a j) (p i) := by
  simp only [map_sum, map_add, map_smul, _root_.sum_apply,
    _root_.add_apply, _root_.smul_apply, smul_add, Finset.sum_add_distrib]
  abel

private theorem conormal_bracket_algebra
    (n : Fin 4 → ℝ) (a d : Fin 4 → V) (z : V) :
    -(∑ j : Fin 4, n j • (d j + bracket (a j) z)) =
      -(∑ j : Fin 4, n j • d j) + bracket (-(∑ j : Fin 4, n j • a j)) z := by
  simp only [map_neg, map_sum, map_smul, _root_.neg_apply,
    _root_.sum_apply, _root_.smul_apply, smul_add, Finset.sum_add_distrib]
  abel

private theorem same_signed_coulomb_linearized_bulk
    (X : Submodule ℝ (FirstJet V)) (Y : Submodule ℝ (Jet V))
    (G : MetricField) (a h : Fin 4 → X) (z : Y) (c : Fin 4 → Lp V 4 μ)
    (hc : ∀ i, (fun x : E4 => c i x) =ᵐ[μ] fun x => ∑ j : Fin 4, G x i j • (a j).val.1 x)
    (hCoulomb : bulkRead G (fun j => (a j).val) =ᵐ[μ] 0)
    (h₀ : ∀ i, (fun x : E4 => (h i).val.1 x) =ᵐ[μ]
      fun x => z.val.2.1 i x + bracket ((a i).val.1 x) (z.val.1 x))
    (h₁ : ∀ i k, (fun x : E4 => (h i).val.2 k x) =ᵐ[μ]
      fun x => z.val.2.2 i k x + bracket ((a i).val.2 k x) (z.val.1 x) +
        bracket ((a i).val.1 x) (z.val.2.1 k x)) :
    bulkRead G (fun j => (h j).val) =ᵐ[μ] fun x =>
      (∑ i : Fin 4, ∑ j : Fin 4,
        (derivative (fun y : E4 => G y i j) i x • z.val.2.1 j x +
          G x i j • z.val.2.2 j i x)) +
        ∑ i : Fin 4, bracket (c i x) (z.val.2.1 i x) := by
  filter_upwards [hCoulomb, ae_all_iff.mpr hc, ae_all_iff.mpr h₀,
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (h₁ i))] with x hC hcx h0x h1x
  let R (i j : Fin 4) : ℝ := derivative (fun y : E4 => G y i j) i x
  let M (i j : Fin 4) : ℝ := G x i j
  let A (j : Fin 4) : V := (a j).val.1 x
  let dA (j i : Fin 4) : V := (a j).val.2 i x
  let P (j : Fin 4) : V := z.val.2.1 j x
  let Q (j i : Fin 4) : V := z.val.2.2 j i x
  let Z : V := z.val.1 x
  change (∑ i : Fin 4, ∑ j : Fin 4, (R i j • A j + M i j • dA j i)) = 0 at hC
  change (∑ i : Fin 4, ∑ j : Fin 4, (R i j • (h j).val.1 x + M i j • (h j).val.2 i x)) =
    (∑ i : Fin 4, ∑ j : Fin 4, (R i j • P j + M i j • Q j i)) +
      ∑ i : Fin 4, bracket (c i x) (P i)
  have hSum : (∑ i : Fin 4, bracket (∑ j : Fin 4, M i j • A j) (P i)) =
      ∑ i : Fin 4, bracket (c i x) (P i) :=
    Finset.sum_congr rfl fun i _ => congrArg (fun y => bracket y (P i)) (hcx i).symm
  calc
    _ = (∑ i : Fin 4, ∑ j : Fin 4,
          (R i j • (P j + bracket (A j) Z) +
            M i j • (Q j i + bracket (dA j i) Z + bracket (A j) (P i)))) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        congrArg₂ (· + ·) (congrArg (fun v : V => R i j • v) (h0x j))
          (congrArg (fun v : V => M i j • v) (h1x j i))
    _ = (∑ i : Fin 4, ∑ j : Fin 4, (R i j • P j + M i j • Q j i)) +
        bracket (∑ i : Fin 4, ∑ j : Fin 4, (R i j • A j + M i j • dA j i)) Z +
        ∑ i : Fin 4, bracket (∑ j : Fin 4, M i j • A j) (P i) :=
      bulk_bracket_algebra R M A dA Z P Q
    _ = _ := by
      rw [hC, hSum]
      simp only [map_zero, _root_.zero_apply, add_zero]

private theorem same_signed_coulomb_linearized_boundary
    {X : Submodule ℝ (FirstJet V)} {Y : Submodule ℝ (Jet V)}
    (tr : X →L[ℝ] BoundaryValue) (B : X →L[ℝ] Y →L[ℝ] X)
    (G : MetricField) (a d h : Fin 4 → X) (z : Y) (f : C(Closed, V))
    (hCoulomb : signedBoundaryRead G (fun j => tr (a j)) =ᵐ[σ] 0)
    (hAdd : ∀ j, h j = d j + B (a j) z)
    (hTrace : ∀ j, (fun θ : Sphere => tr (B (a j) z) θ) =ᵐ[σ] fun θ =>
      bracket (tr (a j) θ) (f ⟨(θ : E4), Metric.sphere_subset_closedBall θ.property⟩)) :
    signedBoundaryRead G (fun j => tr (h j)) =ᵐ[σ] signedBoundaryRead G (fun j => tr (d j)) := by
  have hSum (j : Fin 4) : (fun θ : Sphere => tr (h j) θ) =ᵐ[σ]
      fun θ => tr (d j) θ + tr (B (a j) z) θ := by
    rw [hAdd j, map_add]
    exact Lp.coeFn_add _ _
  filter_upwards [hCoulomb, ae_all_iff.mpr hSum, ae_all_iff.mpr hTrace] with θ hC hSumθ hTraceθ
  change signedBoundaryRead G (fun j => tr (a j)) θ = 0 at hC
  unfold signedBoundaryRead at hC ⊢
  simp only [hSumθ, hTraceθ]
  rw [conormal_bracket_algebra, hC]
  simp only [map_zero, _root_.zero_apply, add_zero]

theorem the_same_actual_coulomb_linearization_has_its_same_signed_rows :
    ExpectedActualCoulombLinearizationHasSameSignedRows := by
  intro X tr Y hTrace hY G a d h z c hc hBulk hBoundary hd h₀ h₁
  refine ⟨same_signed_coulomb_linearized_bulk X Y G a h z c hc hBulk h₀ h₁, ?_⟩
  obtain ⟨B, _, _, _, hBracket⟩ :=
    the_same_actual_mixed_physical_bracket_has_its_same_trace X tr Y hTrace hY
  have hReads : BulkBracketReads B := fun a z => ⟨(hBracket a z).1, (hBracket a z).2.1⟩
  have hAdd (j : Fin 4) : h j = d j + B (a j) z :=
    actual_bracket_row_as_sum B hReads (a j) (d j) (h j) z j (hd j) (h₀ j) (h₁ j)
  obtain ⟨T, _, _, _, hT, _, _⟩ :=
    the_same_second_weak_graph_has_its_actual_continuous_read_map V Y hY
  exact same_signed_coulomb_linearized_boundary tr B G a d h z (T z) hBoundary hAdd
    (fun j => (hBracket (a j) z).2.2 (T z) (hT z))

#print axioms the_same_actual_mixed_physical_bracket_has_its_same_trace
#print axioms the_same_actual_coulomb_linearization_has_its_same_signed_rows

end KnotHolonomy.ProofExecution20261113.OriginalCoulombBracketHasItsActualTraceAndLinearizedRows
