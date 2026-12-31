import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateFriedrichsL2Remainder
import KnotHolonomy.ProofExecution20261113.FourCoordinateSmoothFriedrichsConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateFriedrichsRemainderConvergence

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open Set
open Filter
open scoped Topology
open scoped MeasureTheory
open scoped ContDiff
open scoped ENNReal
open scoped BigOperators
open scoped BoundedContinuousFunction
open scoped NNReal

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev Fiber := EuclideanSpace ℂ (Fin 2 × Fin 2)
private abbrev volume4 : Measure E4 := volume
local notation "L2Coeffs" => Lp Fiber 2 volume4
private abbrev positiveSide : Filter ℝ := 𝓝[Set.Ioi (0 : ℝ)] 0

private def recordBoundary (label : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B338:{label}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private theorem eventually_positive : ∀ᶠ ε : ℝ in positiveSide, 0 < ε :=
  self_mem_nhdsWithin

private theorem translated_ae_for_integrals {u v : E4 → Fiber}
    (huv : u =ᵐ[volume4] v) (ε : ℝ) :
    ∀ᵐ x ∂volume4, ∀ᵐ z ∂volume4, u (x - ε • z) = v (x - ε • z) := by
  let shift := fun p : E4 × E4 => p.1 - ε • p.2
  have hShift : Continuous shift :=
    continuous_fst.sub ((continuous_const : Continuous (fun _ : E4 × E4 => ε)).smul continuous_snd)
  have hPreserve : Measure.QuasiMeasurePreserving shift (volume4.prod volume4) volume4 :=
    QuasiMeasurePreserving.prod_of_left hShift.measurable
      (ae_of_all volume4 fun z => (measurePreserving_sub_right volume4 (ε • z)).quasiMeasurePreserving)
  exact Measure.ae_ae_of_ae_prod (hPreserve.ae_eq_comp huv)

run_cmd recordBoundary "ACTUAL_HAAR_TRANSLATED_AE_INTEGRANDS_END"

private theorem convergence_from_smooth_dense_core
    (R : ℝ → L2Coeffs →ₗ[ℝ] L2Coeffs) (K : ℝ)
    (hBound : ∀ ε : ℝ, 0 < ε → ∀ u : L2Coeffs, ‖R ε u‖ ≤ K * ‖u‖)
    (hCore : ∀ (w : L2Coeffs) (v : E4 → Fiber),
      (fun x : E4 => w x) =ᵐ[volume4] v → HasCompactSupport v → ContDiff ℝ ∞ v →
      Tendsto (fun ε : ℝ => R ε w) positiveSide (𝓝 0))
    (u : L2Coeffs) : Tendsto (fun ε : ℝ => R ε u) positiveSide (𝓝 0) := by
  let S : Set L2Coeffs := {w | ∃ v : E4 → Fiber,
    (fun x : E4 => w x) =ᵐ[volume4] v ∧ HasCompactSupport v ∧ ContDiff ℝ ∞ v}
  have hDense : Dense S := Lp.dense_hasCompactSupport_contDiff (p := 2) (by norm_num)
  let B : ℝ := |K| + 1
  have hB : 0 < B := by
    dsimp [B]
    positivity
  have hKB : K ≤ B := (le_abs_self K).trans (le_add_of_nonneg_right zero_le_one)
  apply Metric.tendsto_nhds.2
  intro t ht
  have htApprox : 0 < t / (2 * B) := div_pos ht (mul_pos (by norm_num) hB)
  obtain ⟨w, ⟨v, hw, hvCompact, hvSmooth⟩, hClose⟩ :=
    (Metric.mem_closure_iff.1 (hDense u)) _ htApprox
  have hwNear : ‖u - w‖ < t / (2 * B) := by
    simpa only [dist_eq_norm] using hClose
  have hCoreSmall := (Metric.tendsto_nhds.1 (hCore w v hw hvCompact hvSmooth)) (t / 2) (half_pos ht)
  filter_upwards [hCoreSmall, eventually_positive] with ε hεCore hε
  have hSmallCore : ‖R ε w‖ < t / 2 := by simpa only [dist_zero_right] using hεCore
  have hSmallDiff : ‖R ε (u - w)‖ < t / 2 := by
    calc
      _ ≤ K * ‖u - w‖ := hBound ε hε (u - w)
      _ ≤ B * ‖u - w‖ := mul_le_mul_of_nonneg_right hKB (norm_nonneg _)
      _ < B * (t / (2 * B)) := mul_lt_mul_of_pos_left hwNear hB
      _ = t / 2 := by field_simp [hB.ne']
  have hAdd : R ε u = R ε (u - w) + R ε w := by rw [← map_add, sub_add_cancel]
  simp only [dist_zero_right, hAdd]
  exact (norm_add_le _ _).trans_lt (by linarith)

run_cmd recordBoundary "ACTUAL_SMOOTH_DENSITY_EXTENSION_END"

theorem original_friedrichs_remainder_strong_l2_limit :
    let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
      let μ : Measure E4 := volume;
      let H := Lp C 2 μ;
      let A := BoundedContinuousFunction E4 (C →L[ℂ] C);
      ∀ (T : E4 → H →ₗᵢ[ℝ] H),
        (∀ (z : E4) (u : H), (fun x : E4 => T z u x) =ᵐ[μ] fun x : E4 => u (x - z)) →
        (∀ u : H, Continuous (fun z : E4 => T z u)) →
      ∀ (k : E4 → ℝ), ContDiff ℝ ∞ k → HasCompactSupport k → tsupport k ⊆ Metric.closedBall (0 : E4) 1 →
        (∀ u : H, Tendsto (fun ε : ℝ => ∫ z : E4, k z • T (ε • z) u ∂μ) (𝓝 (0 : ℝ)) (𝓝 u)) →
      ∀ (a b : Fin 4 → A) (c : A) (L : Fin 4 → ℝ≥0),
        (∀ i : Fin 4, LipschitzWith (L i) (a i)) →
        (∀ i : Fin 4, ContDiff ℝ ∞ (a i)) → ContDiff ℝ ∞ c →
        (∀ (i : Fin 4) (x : E4), b i x = fderiv ℝ (a i) x (basis i)) →
        let Dk := fun (i : Fin 4) (z : E4) => fderiv ℝ k z (basis i);
        let r := fun (ε : ℝ) (u : H) (i : Fin 4) (x z : E4) =>
          (Dk i z / ε) • (a i x - a i (x - ε • z)) (u (x - ε • z)) +
            k z • b i (x - ε • z) (u (x - ε • z));
        let r0 := fun (ε : ℝ) (u : H) (x z : E4) =>
          k z • (c x - c (x - ε • z)) (u (x - ε • z));
        let K := (∑ i : Fin 4, ((L i : ℝ) * (∫ z : E4, ‖z‖ * |Dk i z| ∂μ) +
          ‖b i‖ * (∫ z : E4, |k z| ∂μ))) + (2 * ‖c‖) * (∫ z : E4, |k z| ∂μ);
        ∃ R : ℝ → H →ₗ[ℝ] H,
          (∀ ε : ℝ, 0 < ε → (∀ u : H, ‖R ε u‖ ≤ K * ‖u‖) ∧
            ∀ u : H, ∀ᵐ x ∂μ, (∀ i : Fin 4, Integrable (r ε u i x) μ) ∧
              Integrable (r0 ε u x) μ ∧
              R ε u x = (∑ i : Fin 4, ∫ z : E4, r ε u i x z ∂μ) +
                ∫ z : E4, r0 ε u x z ∂μ) ∧
          ∀ u : H, Tendsto (fun ε : ℝ => R ε u) (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
  intro C μ H A T hT hTC k hk hkc hkUnit hkApprox a b c L ha haSmooth hc hb Dk r r0 K
  let Exact (ε : ℝ) (Q : L2Coeffs →ₗ[ℝ] L2Coeffs) : Prop :=
    (∀ u : L2Coeffs, ‖Q u‖ ≤ K * ‖u‖) ∧
      ∀ u : L2Coeffs, ∀ᵐ x ∂volume4, (∀ i : Fin 4, Integrable (r ε u i x) volume4) ∧
        Integrable (r0 ε u x) volume4 ∧
        Q u x = (∑ i : Fin 4, ∫ z : E4, r ε u i x z ∂volume4) +
          ∫ z : E4, r0 ε u x z ∂volume4
  have hExists (ε : ℝ) (hε : 0 < ε) : ∃ Q : L2Coeffs →ₗ[ℝ] L2Coeffs, Exact ε Q :=
    FourCoordinateFriedrichsL2Remainder.original_friedrichs_full_remainder_l2
      T hT hTC a b c L ha haSmooth hc hb k hk hkc ε hε
  let R (ε : ℝ) : L2Coeffs →ₗ[ℝ] L2Coeffs :=
    if hε : 0 < ε then Classical.choose (hExists ε hε) else 0
  have hR (ε : ℝ) (hε : 0 < ε) : Exact ε (R ε) := by
    have hVal : R ε = Classical.choose (hExists ε hε) := dite_eq_left hε
    rw [hVal]
    exact Classical.choose_spec (hExists ε hε)
  refine ⟨R, hR, ?_⟩
  apply convergence_from_smooth_dense_core R K (fun ε hε => (hR ε hε).1)
  intro w v hw hvCompact hvSmooth
  obtain ⟨F, hF, hFRep⟩ :=
    FourCoordinateSmoothFriedrichsConvergence.original_smooth_friedrichs_remainder_l2_limit
      k T hk hkc hkUnit hT hTC hkApprox a c haSmooth hc v hvSmooth hvCompact
  have hMatch (ε : ℝ) (hε : 0 < ε) : R ε w = F ε := by
    let rSmooth := fun (i : Fin 4) (x z : E4) =>
      (Dk i z / ε) • (a i x - a i (x - ε • z)) (v (x - ε • z)) +
        k z • (fderiv ℝ (a i) (x - ε • z) (basis i)) (v (x - ε • z))
    let lowerSmooth := fun x z : E4 => k z • (c x - c (x - ε • z)) (v (x - ε • z))
    let value := fun x : E4 =>
      (∑ i : Fin 4, ∫ z : E4, r ε w i x z ∂volume4) +
        ∫ z : E4, r0 ε w x z ∂volume4
    let smoothValue := fun x : E4 =>
      (∑ i : Fin 4, ∫ z : E4, rSmooth i x z ∂volume4) +
        ∫ z : E4, lowerSmooth x z ∂volume4
    have hRRep : (fun x : E4 => R ε w x) =ᵐ[volume4] value :=
      ((hR ε hε).2 w).mono (fun _ hx => hx.2.2)
    have hFS : (fun x : E4 => F ε x) =ᵐ[volume4] smoothValue := hFRep ε hε
    have hIntegrals : value =ᵐ[volume4] smoothValue := by
      filter_upwards [translated_ae_for_integrals hw ε] with x hx
      change (∑ i : Fin 4, ∫ z : E4, r ε w i x z ∂volume4) +
          (∫ z : E4, r0 ε w x z ∂volume4) =
        (∑ i : Fin 4, ∫ z : E4, rSmooth i x z ∂volume4) +
          (∫ z : E4, lowerSmooth x z ∂volume4)
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl
        intro i _
        apply integral_congr_ae
        filter_upwards [hx] with z hz
        change (Dk i z / ε) • (a i x - a i (x - ε • z)) (w (x - ε • z)) +
            k z • b i (x - ε • z) (w (x - ε • z)) =
          (Dk i z / ε) • (a i x - a i (x - ε • z)) (v (x - ε • z)) +
            k z • (fderiv ℝ (a i) (x - ε • z) (basis i)) (v (x - ε • z))
        rw [hz, hb i (x - ε • z)]
      · apply integral_congr_ae
        filter_upwards [hx] with z hz
        change k z • (c x - c (x - ε • z)) (w (x - ε • z)) =
          k z • (c x - c (x - ε • z)) (v (x - ε • z))
        rw [hz]
    exact Lp.ext ((hRRep.trans hIntegrals).trans hFS.symm)
  have hEvent : (fun ε : ℝ => R ε w) =ᶠ[positiveSide] F :=
    eventually_positive.mono (fun ε hp => hMatch ε hp)
  exact (hF.mono_left nhdsWithin_le_nhds).congr' hEvent.symm

run_cmd recordBoundary "ACTUAL_B334_B335_SAME_REMAINDER_STRONG_LIMIT_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateFriedrichsRemainderConvergence
