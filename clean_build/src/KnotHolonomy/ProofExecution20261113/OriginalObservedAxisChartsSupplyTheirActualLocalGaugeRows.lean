import KnotHolonomy.ProofExecution20261113.OriginalObservedBubbleAtlasHasItsSamePositiveNativeLimit
import KnotHolonomy.ProofExecution20261113.OriginalOrbitCoulombGaugesHaveTheirActualCrossOverlap

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ContDiff ENNReal BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalObservedAxisChartsSupplyTheirActualLocalGaugeRows

universe u

open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd matrixRead)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalOrbitCoulombGaugesHaveTheirActualCrossOverlap (LocalGaugeRowsOn LocalNativeRowsOn)

def ExpectedActualObservedAxisChartsEnterTheirSameInvariantPhysicalTail : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (I : Type u) [Fintype I]
    (U : Set E4) (x₀ : E4) (z : ℕ → E4) (ρ : ℕ → ℝ)
    (c : I → E4) (r : I → ℝ) (A : ℕ → Fin 4 → E4 → V)
    (energy : ℕ → ℝ) (t : ℕ → ℕ) (β : ℝ),
    let window := Metric.ball (0 : E4) (1 / 8)
    let chart := fun i (x : E4) => c i + r i • x
    let ψ := fun n (x : E4) => z n + ρ n • x
    let centered := fun (k : ℤ) (x : E4) => x₀ + integerDeck ν k (x - x₀)
    IsOpen U → x₀ ∈ U → Tendsto z atTop (𝓝 x₀) → Tendsto ρ atTop (𝓝 0) →
    (∀ n, 0 < ρ n ∧ KnotHolonomy.FullContracts20261013.ASDGeometry.normalProjection (z n - x₀) = 0) →
    (∀ i, 0 < r i) → (∀ n (k : ℤ) (i : Fin 4), A n i =ᵐ[(volume : Measure E4).restrict U]
      fun x => ∑ j : Fin 4, integerRotationEntry ν k j i •
        actualAd (integerLift ν ell k)⁻¹ (A n j (centered k x))) →
    StrictMono t → 0 < β → Tendsto (energy ∘ t) atTop (𝓝 β) →
    ∃ (ε : ℝ) (N : ℕ),
      let M := Metric.ball x₀ ε
      let t' := t ∘ fun n : ℕ => n + N
      0 < ε ∧ IsOpen M ∧ M ⊆ U ∧ StrictMono t' ∧ Tendsto (energy ∘ t') atTop (𝓝 β) ∧
      (∀ n, 0 < ρ (t' n) ∧ KnotHolonomy.FullContracts20261013.ASDGeometry.normalProjection (z (t' n) - x₀) = 0) ∧
      (∀ k : ℤ, MapsTo (centered k) M M) ∧
      (∀ n i, ψ (t' n) '' (chart i '' window) ⊆ M) ∧
      ∀ n (k : ℤ) (i : Fin 4), A (t' n) i =ᵐ[(volume : Measure E4).restrict M]
        fun x => ∑ j : Fin 4, integerRotationEntry ν k j i •
          actualAd (integerLift ν ell k)⁻¹ (A (t' n) j (centered k x))

def ExpectedActualStoredCoulombGaugeSuppliesItsSameSmallWindowRows : Prop :=
  ∀ (W : Set E4) (v : GaugeSecondJet) (u : E4 → SU2)
    (Ain A a : Fin 4 → E4 → V),
    let P := fun i (x : E4) => v.2.1 i x
    IsOpen W → W ⊆ Ball → weakMatrixSecond v →
    (fun x : E4 => v.1 x) =ᵐ[μ] (fun x => (u x : Matrix2)) →
    (∀ i, Ain i =ᵐ[μ] A i) →
    (∀ᵐ x ∂μ, ∀ i, P i x =
      (u x : Matrix2) * matrixRead (Ain i x) - matrixRead (a i x) * (u x : Matrix2)) →
    LocalGaugeRowsOn W u P A a

def ExpectedActualNativeWeakRowsSupplyTheirSameSmallWindowGaugeRead : Prop :=
  ∀ (O W : Set E4) (a : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V),
    let ν := (volume : Measure E4).restrict O
    IsOpen O → IsOpen W → W ⊆ O → O ⊆ Ball →
    OriginalNativeAffineWeakRows O O a J →
    (∀ i, MemLp (a i) ⊤ ν) → (∀ j i, MemLp (J j i) 6 ν) →
    LocalNativeRowsOn W a J


open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
  (the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions)
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalCoulombOverlapHasItsActualRelativeGauge
  (overlapWeakDerivative the_actual_weak_gauges_restrict_to_their_original_overlap)
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
  (the_actual_adjoint_matrix_read_has_its_skew_trace_projection)
open private direction_continuous direction_hasCompactSupport overlapWeakDerivative_restrict from
  KnotHolonomy.ProofExecution20261113.OriginalCoulombOverlapHasItsActualRelativeGauge

theorem the_actual_observed_axis_charts_enter_their_same_invariant_physical_tail :
    ExpectedActualObservedAxisChartsEnterTheirSameInvariantPhysicalTail.{u} := by
  intro ν ell _ I _ U x₀ z ρ c r A energy t β window chart ψ centered
    hU hx₀ hZ hρ hAxis hr hA ht hβ hEnergy
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let B (i : I) : ℝ := ‖c i‖ + r i * (1 / 8)
  have hChart (i : I) {x : E4} (hx : x ∈ window) : ‖chart i x‖ ≤ B i := by
    have hxNorm : ‖x‖ < 1 / 8 := by simpa [window, Metric.mem_ball, dist_zero_right] using hx
    calc
      ‖chart i x‖ ≤ ‖c i‖ + ‖r i • x‖ := norm_add_le _ _
      _ = ‖c i‖ + r i * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr i)]
      _ ≤ B i := add_le_add_right (mul_le_mul_of_nonneg_left hxNorm.le (hr i).le) _
  have hBound : ∀ᶠ n in atTop, ∀ i : I, ‖z (t n) - x₀‖ + ρ (t n) * B i < ε := by
    refine eventually_all.mpr fun i => ?_
    have hz : Tendsto (fun n => ‖z (t n) - x₀‖) atTop (𝓝 0) := by
      have hConst : Tendsto (fun _ : ℕ => x₀) atTop (𝓝 x₀) := tendsto_const_nhds
      simpa only [Function.comp_apply, sub_self, norm_zero] using
        ((hZ.comp ht.tendsto_atTop).sub hConst).norm
    have hScale : Tendsto (fun n => ρ (t n) * B i) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, zero_mul] using (hρ.comp ht.tendsto_atTop).mul_const (B i)
    have hlim : Tendsto (fun n => ‖z (t n) - x₀‖ + ρ (t n) * B i) atTop (𝓝 0) := by
      simpa only [zero_add] using hz.add hScale
    exact hlim.eventually (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hBound
  let t' : ℕ → ℕ := t ∘ fun n => n + N
  obtain ⟨O, hO, _⟩ := the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions ν ell
  have hDeckNorm (k : ℤ) (x : E4) : ‖integerDeck ν k x‖ = ‖x‖ := by
    change ‖KnotHolonomy.FullContracts20261013.ASDAdjoint.deckCoordinates ν k x‖ = ‖x‖
    rw [← hO k x]
    exact (O (Multiplicative.ofAdd (k : ZMod ν))).norm_map x
  refine ⟨ε, N, hε, Metric.isOpen_ball, hBall,
    ht.comp (fun _ _ h => Nat.add_lt_add_right h N),
    hEnergy.comp (tendsto_add_atTop_nat N), fun n => hAxis (t' n), ?_, ?_, ?_⟩
  · intro k x hx
    change dist (x₀ + integerDeck ν k (x - x₀)) x₀ < ε
    rw [dist_eq_norm, add_sub_cancel_left, hDeckNorm]
    simpa only [dist_eq_norm] using (Metric.mem_ball.mp hx : dist x x₀ < ε)
  · intro n i y hy
    obtain ⟨w, ⟨x, hx, rfl⟩, rfl⟩ := hy
    have hNn : N ≤ n + N := Nat.le_add_left N n
    have hρpos := (hAxis (t' n)).1
    change dist (z (t' n) + ρ (t' n) • chart i x) x₀ < ε
    rw [dist_eq_norm, add_sub_right_comm]
    calc
      _ ≤ ‖z (t' n) - x₀‖ + ‖ρ (t' n) • chart i x‖ := norm_add_le _ _
      _ = ‖z (t' n) - x₀‖ + ρ (t' n) * ‖chart i x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρpos]
      _ ≤ ‖z (t' n) - x₀‖ + ρ (t' n) * B i :=
        add_le_add_right (mul_le_mul_of_nonneg_left (hChart i hx) hρpos.le) _
      _ < ε := hN (n + N) hNn i
  · intro n k i
    exact ae_mono (Measure.restrict_mono hBall le_rfl) (hA (t' n) k i)

theorem the_actual_stored_coulomb_gauge_supplies_its_same_small_window_rows :
    ExpectedActualStoredCoulombGaugeSuppliesItsSameSmallWindowRows := by
  intro W v u Ain A a P hW hWB hWeak hu hAin hP
  have hGauge := the_actual_weak_gauges_restrict_to_their_original_overlap W v u
    hW hWB hWeak hu
  have hAinAll : ∀ᵐ x ∂μ, ∀ i, Ain i x = A i x := eventually_all.mpr hAin
  have hMeasure : (volume : Measure E4).restrict W ≤ μ := Measure.restrict_mono hWB le_rfl
  refine ⟨hGauge.1, hGauge.2, ?_⟩
  filter_upwards [ae_mono hMeasure hAinAll, ae_mono hMeasure hP] with x hxA hxP i
  simpa only [hxA i] using hxP i

private theorem native_read_weak_rows (read : V →L[ℝ] Matrix2)
    {O : Set E4} {a : Fin 4 → E4 → V} {J : Fin 4 → Fin 4 → E4 → V}
    (hWeak : OriginalNativeAffineWeakRows O O a J) (j i : Fin 4) :
    overlapWeakDerivative O (fun x => read (a i x)) (fun x => read (J j i x)) j := by
  let ν := (volume : Measure E4).restrict O
  intro φ hφ hφc hφO
  have hLeft : Integrable (fun x => φ x • J j i x) ν :=
    ((hWeak.2.1 j i).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      hφ.continuous hφc
  have hRight : Integrable (fun x => direction φ j x • a i x) ν :=
    ((hWeak.1 i).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
      (direction_continuous hφ j) (direction_hasCompactSupport hφc j)
  refine ⟨(read.integrable_comp hLeft).norm.congr
    (Eventually.of_forall fun x => congrArg norm (map_smul read (φ x) (J j i x))),
    (read.integrable_comp hRight).norm.congr
      (Eventually.of_forall fun x => congrArg norm (map_smul read (direction φ j x) (a i x))),
    ?_⟩
  simp_rw [← map_smul]
  change (∫ x, read (φ x • J j i x) ∂ν) = -(∫ x, read (direction φ j x • a i x) ∂ν)
  have hEq := hWeak.2.2 φ hφ hφc hφO j i
  change (∫ x, φ x • J j i x ∂ν) = -(∫ x, direction φ j x • a i x ∂ν) at hEq
  calc
    _ = read (∫ x, φ x • J j i x ∂ν) := read.integral_comp_comm hLeft
    _ = -read (∫ x, direction φ j x • a i x ∂ν) := by rw [hEq, map_neg]
    _ = _ := congrArg Neg.neg (read.integral_comp_comm hRight).symm

theorem the_actual_native_weak_rows_supply_their_same_small_window_gauge_read :
    ExpectedActualNativeWeakRowsSupplyTheirSameSmallWindowGaugeRead := by
  intro O W a J ν _hO _hW hWO _hOB hWeak ha hJ
  have hMeasure : (volume : Measure E4).restrict W ≤ ν := Measure.restrict_mono hWO le_rfl
  obtain ⟨read, _, hRead, _, _, _⟩ :=
    the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  refine ⟨fun i => (ha i).mono_measure hMeasure, fun j i => ⟨(hJ j i).mono_measure hMeasure, ?_⟩⟩
  have hRow := overlapWeakDerivative_restrict hWO (native_read_weak_rows read hWeak j i)
  simpa only [hRead] using hRow


end KnotHolonomy.ProofExecution20261113.OriginalObservedAxisChartsSupplyTheirActualLocalGaugeRows
