import KnotHolonomy.ProofExecution20261113.OriginalPositivePlateauFitsTheActualInnerGoodBall
import KnotHolonomy.ProofExecution20261113.OriginalDeckCoulombKeepsItsCommonEnergyAndW16

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ENNReal ContDiff BigOperators InnerProductSpace BoundedContinuousFunction Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (metricTwoSquare)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow)

def nativeObservedEnergyDensity (g : MetricField) (A : Fin 4 → E4 → V)
    (J : Fin 4 → Fin 4 → E4 → V) (x : E4) : ℝ :=
  Real.sqrt ((g x).det) *
    (Real.sqrt (metricTwoSquare (g x)⁻¹
      (curvatureRow (fun i => A i x) (fun j i => J j i x)))) ^ 2

def nativeCutoffEnergyDensity (K : Set E4) (θ : E4 → ℝ) (g : MetricField)
    (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V) : E4 → ℝ :=
  K.indicator (fun x => θ x * nativeObservedEnergyDensity g A J x)

def ExpectedActualNativeWeakCurvatureHasItsLocalL2Read : Prop :=
  ∀ (K : Set E4) (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V),
    let ν : Measure E4 := volume.restrict K
    (∀ i, MemLp (A i) 4 ν) → (∀ j i, MemLp (J j i) 2 ν) →
    ∀ i j, MemLp (fun x => curvatureRow (fun k => A k x) (fun k l => J k l x) i j) 2 ν

def ExpectedActualNativeCurvatureCutoffKeepsItsOwnEnergy : Prop :=
  ∀ (K U : Set E4) (θ : E4 → ℝ) (g : MetricField)
    (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V),
    let raw := nativeObservedEnergyDensity g A J
    let e := nativeCutoffEnergyDensity K θ g A J
    IsCompact K → U ⊆ K →
    Continuous θ → (∀ x ∈ K, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
    (∀ i j, ContinuousOn (fun x => g x i j) K) →
    (∀ x ∈ K, (g x).PosDef) →
    (∀ i, MemLp (A i) 4 ((volume : Measure E4).restrict K)) →
    (∀ j i, MemLp (J j i) 2 ((volume : Measure E4).restrict K)) →
    IntegrableOn raw K (volume : Measure E4) ∧ Integrable e (volume : Measure E4) ∧
    (∀ x, 0 ≤ e x) ∧ (∀ x ∉ K, e x = 0) ∧ EqOn e raw U ∧
    (∫ x, e x) ≤ (∫ x in K, raw x)

def ExpectedActualObservedNativeCurvatureFeedsItsSameInnerPlateau : Prop :=
  let E4 := S4StereographicMetric.E4;
  let dχ := fun (χ : E4 → ℝ) (i : Fin 4) (x : E4) =>
    fderiv ℝ χ x (S4StereographicMetric.basis i);
  let μ := fun (e : ℕ → E4 → ℝ) n =>
    (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e n x));
  ∀ (K₀ U : Set E4) (θ : E4 → ℝ) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V) (M : ℝ),
    let raw := fun n => nativeObservedEnergyDensity g (A n) (J n)
    let e := fun n => nativeCutoffEnergyDensity K₀ θ g (A n) (J n)
    IsCompact K₀ → IsOpen U → U ⊆ K₀ → 0 ≤ M →
    Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
    (∀ i j, ContinuousOn (fun x => g x i j) K₀) →
    (∀ x ∈ K₀, (g x).PosDef) →
    (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
    (∀ n j i, MemLp (J n j i) 2 ((volume : Measure E4).restrict K₀)) →
    (∀ n, (∫ x in K₀, raw n x) ≤ M) →
    ∀ (x₀ : E4) (a ε : ℝ) (z₀ : ℕ → E4) (r₀ : ℕ → ℝ),
      x₀ ∈ U → 0 < a → 0 < ε →
      Tendsto z₀ atTop (𝓝 x₀) → Tendsto r₀ atTop (𝓝 0) →
      (∃ᶠ n in atTop, ENNReal.ofReal a ≤ μ raw n (Metric.closedBall (z₀ n) (r₀ n))) →
        (∀ n, EqOn (e n) (raw n) U) ∧
        ∃ (s : ℕ → ℕ) (ν : Measure E4), StrictMono s ∧ IsFiniteMeasure ν ∧
          ν K₀ᶜ = 0 ∧ ν Set.univ ≤ ENNReal.ofReal M ∧ ENNReal.ofReal a ≤ ν {x₀} ∧
          (∀ φ : E4 →ᵇ ℝ,
            Tendsto (fun n => ∫ x, φ x ∂(μ e (s n))) atTop (𝓝 (∫ x, φ x ∂ν))) ∧
        let T : ℝ := 8;
        let K := Metric.closedBall (0 : E4) T;
        let O := Metric.ball (0 : E4) T;
        let P := Metric.closedBall (0 : E4) 1;
        IsCompact K ∧ IsOpen O ∧ O ⊆ K ∧ IsCompact P ∧ P ⊆ O ∧
        ∃ (centres : Finset E4) (α r : ℝ) (N : ℕ) (y : ℕ → E4) (ρ : ℕ → ℝ),
          0 < α ∧ α < (ν {x₀}).toReal ∧ 0 < r ∧
          (centres : Set E4) ⊆ K ∧
          (∀ x ∈ K, ∃ z ∈ centres, x ∈ Metric.ball z 1) ∧
          (centres.card : ℝ) * α < ε ∧
          Tendsto y atTop (𝓝 x₀) ∧ Tendsto ρ atTop (𝓝 0) ∧
          (∀ n, y n ∈ Metric.closedBall x₀ r ∧ 0 < ρ n ∧ ρ n ≤ r ∧
            Metric.closedBall (y n) (ρ n) ⊆ U ∧
            (∫ x in Metric.closedBall (y n) (ρ n), e (s (n+N)) x) = α ∧
            ∀ z ∈ Metric.closedBall x₀ r, ∀ t ≤ ρ n,
              μ e (s (n+N)) (Metric.closedBall z t) ≤ ENNReal.ofReal α) ∧
          let ψ := fun (n : ℕ) (x : E4) => y n + ρ n • x;
          let er := fun n x => ρ n ^ 4 * e (s (n+N)) (ψ n x);
          (∀ n, Integrable (er n) (volume : Measure E4)) ∧
          (∀ n (Q : Set E4), MeasurableSet Q →
            (∫ x in Q, er n x) = (∫ x in ψ n '' Q, e (s (n+N)) x)) ∧
          (∀ n, (∫ x in P, er n x) = α) ∧
          (∀ᶠ n in atTop, ∀ x ∈ K, ψ n x ∈ Metric.closedBall x₀ r) ∧
          (∀ᶠ n in atTop, ∀ z ∈ K, ∀ s : ℝ, s ≤ 1 →
            (∫ x in Metric.closedBall z s, er n x) ≤ α) ∧
          (∀ᶠ n in atTop, (∫ x in K, er n x) ≤ (centres.card : ℝ) * α) ∧
          ∃ (χ θ : E4 → ℝ) (W : Set E4),
            ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
            IsOpen W ∧ P ⊆ W ∧ W ⊆ O ∧
            (∀ x ∈ W, χ x = 1 ∧ ∀ j : Fin 4, dχ χ j x = 0) ∧
            ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ O ∧
            (∀ x ∈ tsupport χ, θ x = 1 ∧ ∀ j : Fin 4, dχ θ j x = 0) ∧
          let stageScale := fun n => 8 * ρ n
          let stageMap := fun n (x : E4) => y n + stageScale n • x
          let stageDensity := fun n (x : E4) => stageScale n ^ 4 * e (s (n+N)) (stageMap n x)
          let Pinner := Metric.closedBall (0 : E4) (1 / 8)
          let Kinner := Metric.closedBall (0 : E4) (3 / 16)
          let Oinner := Metric.ball (0 : E4) (3 / 16)
          Tendsto stageScale atTop (𝓝 0) ∧ (∀ n, 0 < stageScale n) ∧
          IsCompact Kinner ∧ IsOpen Oinner ∧ Oinner ⊆ Kinner ∧
          Kinner ⊆ Metric.ball (0 : E4) (1 / 4) ∧ IsCompact Pinner ∧ Pinner ⊆ Oinner ∧
          (∀ n, Integrable (stageDensity n) (volume : Measure E4)) ∧
          (∀ n (Q : Set E4), MeasurableSet Q →
            (∫ x in Q, stageDensity n x) = (∫ x in stageMap n '' Q, e (s (n+N)) x)) ∧
          (∀ n, stageMap n '' Pinner = Metric.closedBall (y n) (ρ n) ∧
            (∫ x in Pinner, stageDensity n x) = α) ∧
          (∀ᶠ n in atTop, (∫ x in Metric.ball (0 : E4) 1, stageDensity n x) < ε) ∧
          ∃ η : E4 → ℝ,
            ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ Oinner ∧
            ∀ x ∈ Pinner, η x = 1 ∧ ∀ j : Fin 4, dχ η j x = 0


set_option Elab.async false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalPositivePlateauFitsTheActualInnerGoodBall
  (the_same_actual_positive_plateau_fits_its_actual_inner_good_ball)
open scoped NNReal

local instance : ENNReal.HolderTriple 4 4 2 := ⟨by
  change (((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0) : ℝ≥0∞)⁻¹) = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
    ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0)]
  norm_cast
  norm_num⟩

local instance : ENNReal.HolderTriple 2 2 1 := ⟨by
  change (((2 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((2 : ℝ≥0) : ℝ≥0∞)⁻¹) = ((1 : ℝ≥0) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0),
    ← ENNReal.coe_inv (by norm_num : (1 : ℝ≥0) ≠ 0)]
  norm_cast
  norm_num⟩

theorem the_actual_native_weak_curvature_has_its_local_l2_read :
    ExpectedActualNativeWeakCurvatureHasItsLocalL2Read := by
  intro K A J ν hA hJ i j
  change MemLp (fun x => J i j x - J j i x + bracket (A i x) (A j x)) 2 ν
  exact ((hJ i j).sub (hJ j i)).add (bracket.memLp_of_bilin 2 (hA i) (hA j))

private lemma continuous_on_compact_memLp_top {K : Set E4} {w : E4 → ℝ}
    (hK : IsCompact K) (hw : ContinuousOn w K) :
    MemLp w ⊤ ((volume : Measure E4).restrict K) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hw
  apply memLp_top_of_bound (hw.aemeasurable hK.measurableSet).aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hK.measurableSet] with x hx
  exact hC x hx

private lemma continuous_inverse_on_actual_compact {K : Set E4} {g : MetricField}
    (hg : ContinuousOn g K) (hPos : ∀ x ∈ K, (g x).PosDef) :
    ContinuousOn (fun x => (g x)⁻¹) K := by
  intro x hx
  have hScalar : ContinuousAt (Ring.inverse : ℝ → ℝ) (g x).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hPos x hx).det_pos.ne'
  exact (continuousAt_matrix_inv (g x) hScalar).comp_continuousWithinAt (hg x hx)

private lemma native_raw_energy_integrable {K : Set E4} {g : MetricField}
    {A : Fin 4 → E4 → V} {J : Fin 4 → Fin 4 → E4 → V}
    (hK : IsCompact K) (hG : ∀ i j, ContinuousOn (fun x => g x i j) K)
    (hPos : ∀ x ∈ K, (g x).PosDef)
    (hF : ∀ i j, MemLp (fun x => curvatureRow (fun k => A k x) (fun k l => J k l x) i j)
      2 ((volume : Measure E4).restrict K)) :
    IntegrableOn (nativeObservedEnergyDensity g A J) K (volume : Measure E4) := by
  let ν : Measure E4 := volume.restrict K
  let F (i j : Fin 4) (x : E4) := curvatureRow (fun k => A k x) (fun k l => J k l x) i j
  let S (x : E4) := metricTwoSquare (g x)⁻¹ (fun i j => F i j x)
  have hGram : ContinuousOn g K := continuousOn_pi.2 fun i => continuousOn_pi.2 (hG i)
  have hInv := continuous_inverse_on_actual_compact hGram hPos
  have hInvEntry (i j : Fin 4) : ContinuousOn (fun x => ((g x)⁻¹) i j) K :=
    (continuous_id.matrix_elem i j).comp_continuousOn' hInv
  have hDensity : ContinuousOn (fun x => Real.sqrt (g x).det) K :=
    Real.continuous_sqrt.comp_continuousOn' (continuous_id.matrix_det.comp_continuousOn' hGram)
  have hTerm (i j k l : Fin 4) : Integrable
      (fun x => (((g x)⁻¹) i k * ((g x)⁻¹) j l) * inner ℝ (F i j x) (F k l x)) ν := by
    have hPair : Integrable (fun x => inner ℝ (F i j x) (F k l x)) ν :=
      memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (hF i j) (hF k l))
    exact hPair.mul_of_top_right (continuous_on_compact_memLp_top hK
      ((hInvEntry i k).mul (hInvEntry j l)))
  have hSquare : Integrable S ν := by
    unfold S metricTwoSquare
    exact (integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ =>
      integrable_finsetSum Finset.univ fun k _ =>
      integrable_finsetSum Finset.univ fun l _ => hTerm i j k l).const_mul _
  have hSqrtSquare : Integrable (fun x => (Real.sqrt (S x)) ^ 2) ν := by
    have hPosPart : (fun x => (Real.sqrt (S x)) ^ 2) = (S ⊔ (0 : E4 → ℝ)) := by
      funext x
      change (Real.sqrt (S x)) ^ 2 = max (S x) 0
      by_cases hx : 0 ≤ S x
      · rw [Real.sq_sqrt hx, max_eq_left hx]
      · have hNonpos := le_of_not_ge hx
        rw [Real.sqrt_eq_zero_of_nonpos hNonpos, max_eq_right hNonpos]
        norm_num
    rw [hPosPart]
    exact hSquare.sup (integrable_zero E4 ℝ ν)
  change Integrable (fun x => Real.sqrt (g x).det * (Real.sqrt (S x)) ^ 2) ν
  exact hSqrtSquare.mul_of_top_right (continuous_on_compact_memLp_top hK hDensity)

private lemma native_raw_energy_nonnegative (g : MetricField)
    (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V) (x : E4) :
    0 ≤ nativeObservedEnergyDensity g A J x :=
  mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)

theorem the_actual_native_curvature_cutoff_keeps_its_own_energy :
    ExpectedActualNativeCurvatureCutoffKeepsItsOwnEnergy := by
  intro K U θ g A J raw e hK hUK hθ hθRange hθOne hG hPos hA hJ
  let ν : Measure E4 := volume.restrict K
  have hRaw : Integrable raw ν :=
    native_raw_energy_integrable hK hG hPos
      (the_actual_native_weak_curvature_has_its_local_l2_read K A J hA hJ)
  have hProd : Integrable (fun x => θ x * raw x) ν :=
    hRaw.mul_of_top_right (continuous_on_compact_memLp_top hK hθ.continuousOn)
  have hCut (x : E4) : e x = K.indicator (fun x => θ x * raw x) x := rfl
  have hInt : Integrable e (volume : Measure E4) :=
    (integrable_indicator_iff hK.measurableSet).2 hProd
  refine ⟨hRaw, hInt, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ K
    · rw [hCut, indicator_of_mem hx]
      exact mul_nonneg (hθRange x hx).1 (native_raw_energy_nonnegative g A J x)
    · rw [hCut, indicator_of_notMem hx]
  · intro x hx
    rw [hCut, indicator_of_notMem hx]
  · intro x hx
    rw [hCut, indicator_of_mem (hUK hx), hθOne x hx, one_mul]
  · have hBelow : ∀ᵐ x ∂ν, θ x * raw x ≤ raw x := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hK.measurableSet] with x hx
      exact mul_le_of_le_one_left (native_raw_energy_nonnegative g A J x) (hθRange x hx).2
    rw [show e = K.indicator (fun x => θ x * raw x) from rfl, integral_indicator hK.measurableSet]
    exact integral_mono_ae hProd hRaw hBelow

private lemma observed_balls_eventually_inside {U : Set E4} {x₀ : E4}
    {z : ℕ → E4} {r : ℕ → ℝ} (hU : IsOpen U) (hx₀ : x₀ ∈ U)
    (hz : Tendsto z atTop (𝓝 x₀)) (hr : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ n in atTop, Metric.closedBall (z n) (r n) ⊆ U := by
  obtain ⟨d, hd, hBall⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hzSmall := hz.eventually (Metric.ball_mem_nhds x₀ (half_pos hd))
  have hrSmall := hr.eventually (Iio_mem_nhds (half_pos hd))
  filter_upwards [hzSmall, hrSmall] with n hzn hrn
  intro x hx
  apply hBall
  apply Metric.mem_ball.mpr
  calc
    dist x x₀ ≤ dist x (z n) + dist (z n) x₀ := dist_triangle _ _ _
    _ < d / 2 + d / 2 := add_lt_add
      ((Metric.mem_closedBall.mp hx).trans_lt hrn) (Metric.mem_ball.mp hzn)
    _ = d := by ring

private lemma native_cutoff_keeps_observed_mass {U Q : Set E4} {e raw : E4 → ℝ}
    (hEq : EqOn e raw U) (hQU : Q ⊆ U) (hQ : MeasurableSet Q) :
    (volume.withDensity (fun x => ENNReal.ofReal (e x))) Q =
      (volume.withDensity (fun x => ENNReal.ofReal (raw x))) Q := by
  rw [withDensity_apply _ hQ, withDensity_apply _ hQ]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hQ] with x hx
  exact congrArg ENNReal.ofReal (hEq (hQU hx))

set_option maxHeartbeats 11000000 in
theorem the_same_actual_observed_native_curvature_feeds_its_inner_plateau :
    ExpectedActualObservedNativeCurvatureFeedsItsSameInnerPlateau := by
  intro K₀ U θ g A J M raw e hK hU hUK hM hθ hθRange hθOne hG hPos hA hJ hRawBound
    x₀ a ε z₀ r₀ hx₀ ha hε hz₀ hr₀ hObserved
  have hEach (n : ℕ) :=
    the_actual_native_curvature_cutoff_keeps_its_own_energy K₀ U θ g (A n) (J n)
      hK hUK hθ hθRange hθOne hG hPos (hA n) (hJ n)
  have heIntegrable (n : ℕ) : Integrable (e n) (volume : Measure E4) := (hEach n).2.1
  have heNonneg (n : ℕ) (x : E4) : 0 ≤ e n x := (hEach n).2.2.1 x
  have heSupport (n : ℕ) : ∀ᵐ x ∂(volume.restrict K₀ᶜ : Measure E4), e n x = 0 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E4)) hK.measurableSet.compl] with x hx
    exact (hEach n).2.2.2.1 x hx
  have heEq (n : ℕ) : EqOn (e n) (raw n) U := (hEach n).2.2.2.2.1
  have heBound (n : ℕ) : (∫ x, e n x) ≤ M := (hEach n).2.2.2.2.2.trans (hRawBound n)
  have heObserved :
      ∃ᶠ n in atTop, ENNReal.ofReal a ≤
        (volume.withDensity (fun x => ENNReal.ofReal (e n x))) (Metric.closedBall (z₀ n) (r₀ n)) := by
    have hInside := observed_balls_eventually_inside hU hx₀ hz₀ hr₀
    refine (hObserved.and_eventually hInside).mono fun n ⟨hMass, hBall⟩ => ?_
    rw [native_cutoff_keeps_observed_mass (heEq n) hBall measurableSet_closedBall]
    exact hMass
  refine ⟨heEq, ?_⟩
  exact the_same_actual_positive_plateau_fits_its_actual_inner_good_ball K₀ hK e M hM
    heIntegrable heNonneg heSupport heBound U x₀ a ε z₀ r₀ hU hx₀ ha hε hz₀ hr₀ heObserved

end KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
