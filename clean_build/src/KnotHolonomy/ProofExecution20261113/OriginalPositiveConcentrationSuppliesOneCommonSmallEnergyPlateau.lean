import KnotHolonomy.ProofExecution20261113.OriginalConcentrationRadiiSelectTheSameIsolatedAtom
import KnotHolonomy.ProofExecution20261113.OriginalWeakAffineRescalingPreservesItsActualCurvatureMass

noncomputable section
open Filter Set MeasureTheory
open scoped _root_.Topology MeasureTheory ContDiff ENNReal BigOperators BoundedContinuousFunction
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 11000000

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveConcentrationSuppliesOneCommonSmallEnergyPlateau

open scoped BigOperators

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B942:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B936_B939_PARENTS"

private abbrev X := S4StereographicMetric.E4

private theorem finite_unit_cover {K : Set X} (hK : IsCompact K) :
    ∃ centres : Finset X, (centres : Set X) ⊆ K ∧
      ∀ x ∈ K, ∃ z ∈ centres, x ∈ Metric.ball z 1 := by
  have hCover : K ⊆ ⋃ z ∈ K, Metric.ball z 1 := by
    intro x hx
    exact mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self zero_lt_one⟩
  obtain ⟨S, hSK, hS, hCS⟩ := hK.elim_finite_subcover_image
    (fun _ _ => Metric.isOpen_ball) hCover
  refine ⟨hS.toFinset, fun x hx => hSK (hS.mem_toFinset.mp hx), ?_⟩
  intro x hx
  obtain ⟨z, hz, hzx⟩ := mem_iUnion₂.mp (hCS hx)
  exact ⟨z, hS.mem_toFinset.mpr hz, hzx⟩

private theorem small_mass_threshold (centres : Finset X) {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ α < m ∧ (centres.card : ℝ) * α < ε := by
  let c := (centres.card : ℝ)
  let α := min (m / 2) (ε / (2 * (c + 1)))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hd : 0 < 2 * (c + 1) := by linarith
  refine ⟨α, lt_min (half_pos hm) (div_pos hε hd),
    (min_le_left _ _).trans_lt (half_lt_self hm), ?_⟩
  change c * α < ε
  calc
    c * α ≤ c * (ε / (2 * (c + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hc
    _ < ε := by
      rw [← mul_div_assoc, div_lt_iff₀ hd]
      exact mul_lt_mul_of_pos_right (show c < 2 * (c + 1) by linarith) hε |>.trans_eq
        (mul_comm _ _)

private theorem density_integral {f : X → ℝ} (hf : Integrable f volume) (hPos : ∀ x, 0 ≤ f x)
    {Q : Set X} (hQ : MeasurableSet Q) :
    (∫ x in Q, f x) = ((volume : Measure X).withDensity (fun x => ENNReal.ofReal (f x)) Q).toReal := by
  rw [withDensity_apply _ hQ]
  exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hPos)
    hf.aestronglyMeasurable.restrict

private theorem cover_integral_bound {K : Set X} (hK : MeasurableSet K)
    (centres : Finset X) (hCover : ∀ x ∈ K, ∃ z ∈ centres, x ∈ Metric.ball z 1)
    {f : X → ℝ} (hf : Integrable f volume) (hPos : ∀ x, 0 ≤ f x) {α : ℝ}
    (hSmall : ∀ z ∈ centres, (∫ x in Metric.closedBall z 1, f x) ≤ α) :
    (∫ x in K, f x) ≤ (centres.card : ℝ) * α := by
  let μ := (volume : Measure X).withDensity (fun x => ENNReal.ofReal (f x))
  let _ : IsFiniteMeasure μ := ⟨by
    change ((volume : Measure X).withDensity (fun x => ENNReal.ofReal (f x))) univ < ⊤
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall hPos)).mp hf.hasFiniteIntegral)⟩
  have hSub : K ⊆ ⋃ z ∈ centres, Metric.closedBall z 1 := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := hCover x hx
    exact mem_iUnion₂.mpr ⟨z, hz, Metric.ball_subset_closedBall hzx⟩
  calc
    (∫ x in K, f x) = μ.real K := density_integral hf hPos hK
    _ ≤ μ.real (⋃ z ∈ centres, Metric.closedBall z 1) :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hSub)
    _ ≤ ∑ z ∈ centres, μ.real (Metric.closedBall z 1) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _z ∈ centres, α := Finset.sum_le_sum (fun z hz => by
      have h : (∫ x in Metric.closedBall z 1, f x) = μ.real (Metric.closedBall z 1) :=
        density_integral hf hPos Metric.isClosed_closedBall.measurableSet
      rw [← h]
      exact hSmall z hz)
    _ = _ := by simp

private theorem affine_mass (y : X) (ρ : ℝ) (hρ : 0 < ρ) {f : X → ℝ}
    (hf : Integrable f volume) :
    let ψ : X → X := fun x => y + ρ • x
    let er : X → ℝ := fun x => ρ ^ 4 * f (ψ x)
    (∀ z s, ψ '' Metric.closedBall z s = Metric.closedBall (ψ z) (ρ * s)) ∧
    Integrable er volume ∧
    (∀ Q : Set X, MeasurableSet Q → (∫ x in Q, er x) = ∫ x in ψ '' Q, f x) := by
  intro ψ er
  obtain ⟨_, _, _, _, hBalls, hMap, _, _, _, _⟩ :=
    OriginalWeakAffineRescalingPreservesItsActualCurvatureMass.the_original_weak_derivatives_and_physical_energy_follow_the_same_rescaling
      (∅ : Set X) (∅ : Set X) isCompact_empty isOpen_empty (Subset.rfl) 0
      (fun i => Fin.elim0 i) 0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun _ => 0)
      (fun i => Fin.elim0 i) y ρ hρ
  have hψ : Measurable ψ := by
    change Measurable (fun x : X => y + ρ • x)
    exact (continuous_const.add (continuous_id.const_smul ρ)).measurable
  have hWeighted (Q : Set X) (hQ : MeasurableSet Q) :
      Integrable f (Measure.map ψ ((volume : Measure X).restrict Q)) := by
    rw [hMap Q hQ]
    exact hf.restrict.smul_measure ENNReal.ofReal_ne_top
  refine ⟨fun z s => (hBalls z s).2, ?_, ?_⟩
  · have hWhole : Integrable f (Measure.map ψ volume) := by
      simpa only [Measure.restrict_univ] using hWeighted univ MeasurableSet.univ
    exact (hWhole.comp_measurable hψ).const_mul _
  · intro Q hQ
    have hPull : (∫ x in Q, f (ψ x)) =
        ∫ x, f x ∂Measure.map ψ ((volume : Measure X).restrict Q) :=
      (integral_map hψ.aemeasurable (hWeighted Q hQ).aestronglyMeasurable).symm
    change (∫ x in Q, ρ ^ 4 * f (ψ x)) = ∫ x in ψ '' Q, f x
    rw [integral_const_mul, hPull, hMap Q hQ, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hρ.le 4)), smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 4 hρ.ne'), one_mul]

private theorem eventual_affine_inside {y : ℕ → X} {ρ : ℕ → ℝ} {x₀ : X} {r T : ℝ}
    (hr : 0 < r) (hT : 0 < T) (hy : Tendsto y atTop (𝓝 x₀)) (hρ : Tendsto ρ atTop (𝓝 0))
    (hPos : ∀ n, 0 < ρ n) :
    ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : X) T, y n + ρ n • x ∈ Metric.closedBall x₀ r := by
  have hDen : 0 < 2 * T := by positivity
  filter_upwards [(Metric.tendsto_nhds.mp hy) (r / 2) (half_pos hr),
    (Metric.tendsto_nhds.mp hρ) (r / (2 * T)) (div_pos hr hDen)] with n hY hR
  intro x hx
  have hρrad : ρ n < r / (2 * T) := by
    simpa [Real.dist_eq, abs_of_pos (hPos n)] using hR
  have hρT : ρ n * T < r / 2 := by
    have h := (lt_div_iff₀ hDen).mp hρrad
    linarith
  have hxNorm : ‖x‖ ≤ T := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx
  apply Metric.mem_closedBall.mpr
  calc
    dist (y n + ρ n • x) x₀ ≤ dist (y n + ρ n • x) (y n) + dist (y n) x₀ :=
      dist_triangle _ _ _
    _ = ρ n * ‖x‖ + dist (y n) x₀ := by
      have hDist : dist (y n + ρ n • x) (y n) = ρ n * ‖x‖ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hPos n)]
      rw [hDist]
    _ ≤ ρ n * T + dist (y n) x₀ :=
      add_le_add (mul_le_mul_of_nonneg_left hxNorm (hPos n).le) le_rfl
    _ ≤ r := by linarith

private theorem bump_constant (b : ContDiffBump (0 : X)) {x : X}
    (hx : x ∈ Metric.ball (0 : X) b.rIn) :
    b x = 1 ∧ ∀ j : Fin 4, fderiv ℝ (b : X → ℝ) x (S4StereographicMetric.basis j) = 0 := by
  have hGerm : (b : X → ℝ) =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
    exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
  refine ⟨b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), fun j => ?_⟩
  rw [hGerm.fderiv_eq, fderiv_const_apply, zero_apply]

private theorem nested_cutoffs {T : ℝ} (hT : 1 < T) :
    ∃ (χ θ : X → ℝ) (W : Set X),
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Metric.ball (0 : X) T ∧
      IsOpen W ∧ Metric.closedBall (0 : X) 1 ⊆ W ∧ W ⊆ Metric.ball (0 : X) T ∧
      (∀ x ∈ W, χ x = 1 ∧ ∀ j : Fin 4, fderiv ℝ χ x (S4StereographicMetric.basis j) = 0) ∧
      ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Metric.ball (0 : X) T ∧
      (∀ x ∈ tsupport χ, θ x = 1 ∧ ∀ j : Fin 4, fderiv ℝ θ x (S4StereographicMetric.basis j) = 0) := by
  let δ := (T - 1) / 6
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let r₁ := 1 + δ
  let χ : ContDiffBump (0 : X) := ⟨1 + 2 * δ, 1 + 3 * δ, by linarith, by linarith⟩
  let θ : ContDiffBump (0 : X) := ⟨1 + 4 * δ, 1 + 5 * δ, by linarith, by linarith⟩
  have hOut : θ.rOut < T := by dsimp [θ, δ]; linarith
  have hχθ : χ.rOut < θ.rIn := by dsimp [χ, θ]; linarith
  have hχOut : χ.rOut < T := hχθ.trans (θ.rIn_lt_rOut.trans hOut)
  have hrχ : r₁ < χ.rIn := by dsimp [χ, r₁]; linarith
  have hOne : 1 < r₁ := by dsimp [r₁]; linarith
  refine ⟨χ, θ, Metric.ball 0 r₁, χ.contDiff, χ.hasCompactSupport, ?_,
    Metric.isOpen_ball, Metric.closedBall_subset_ball hOne,
    Metric.ball_subset_ball (hrχ.trans (χ.rIn_lt_rOut.trans hχOut)).le,
    fun x hx => bump_constant χ (Metric.ball_subset_ball hrχ.le hx),
    θ.contDiff, θ.hasCompactSupport, ?_, ?_⟩
  · rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball hχOut
  · rw [θ.tsupport_eq]
    exact Metric.closedBall_subset_ball hOut
  · intro x hx
    rw [χ.tsupport_eq] at hx
    exact bump_constant θ (Metric.closedBall_subset_ball hχθ hx)

run_cmd recordBoundary "SAME_RESCALED_MASS_AND_NESTED_SMOOTH_CUTOFFS"

theorem the_original_concentration_selects_one_positive_mass_plateau_below_its_local_threshold :
let E4 := S4StereographicMetric.E4;
  let dχ := fun (χ : E4 → ℝ) (i : Fin 4) (x : E4) =>
    fderiv ℝ χ x (S4StereographicMetric.basis i);
  let μ := fun (e : ℕ → E4 → ℝ) n =>
    (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (e n x));
  ∀ (e : ℕ → E4 → ℝ), (∀ n, Integrable (e n) (volume : Measure E4)) →
    (∀ n x, 0 ≤ e n x) →
    ∀ (ν : Measure E4), IsFiniteMeasure ν →
      (∀ φ : E4 →ᵇ ℝ,
        Tendsto (fun n => ∫ x, φ x ∂(μ e n)) atTop (𝓝 (∫ x, φ x ∂ν))) →
      ∀ (U : Set E4) (x₀ : E4) (ε T : ℝ),
        IsOpen U → x₀ ∈ U → 0 < (ν {x₀}).toReal → 0 < ε → 1 < T →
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
            (∫ x in Metric.closedBall (y n) (ρ n), e (n+N) x) = α ∧
            ∀ z ∈ Metric.closedBall x₀ r, ∀ s ≤ ρ n,
              μ e (n+N) (Metric.closedBall z s) ≤ ENNReal.ofReal α) ∧
          let ψ := fun (n : ℕ) (x : E4) => y n + ρ n • x;
          let er := fun n x => ρ n ^ 4 * e (n+N) (ψ n x);
          (∀ n, Integrable (er n) (volume : Measure E4)) ∧
          (∀ n (Q : Set E4), MeasurableSet Q →
            (∫ x in Q, er n x) = (∫ x in ψ n '' Q, e (n+N) x)) ∧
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
            (∀ x ∈ tsupport χ, θ x = 1 ∧ ∀ j : Fin 4, dχ θ j x = 0) := by
  intro E4 dχ μ e hInt hNonneg ν hν hWeak U x₀ ε T hU hxU hAtom hε hT K O P
  have hK : IsCompact K := isCompact_closedBall _ _
  have hP : IsCompact P := isCompact_closedBall _ _
  refine ⟨hK, Metric.isOpen_ball, Metric.ball_subset_closedBall, hP,
    Metric.closedBall_subset_ball hT, ?_⟩
  obtain ⟨centres, hCentres, hCover⟩ := finite_unit_cover hK
  obtain ⟨α, hα, hαAtom, hαε⟩ := small_mass_threshold centres hAtom hε
  obtain ⟨_, _, r, hr, _, _, _, N, y, ρ, hy, hρ, hSel⟩ :=
    OriginalConcentrationRadiiSelectTheSameIsolatedAtom.the_original_first_positive_mass_radii_converge_to_the_same_concentration_atom
      e hInt hNonneg ν hν hWeak U x₀ α 1 hU hxU hα hαAtom zero_lt_one
  have hPos (n : ℕ) : 0 < ρ n := (hSel n).2.1
  refine ⟨centres, α, r, N, y, ρ, hα, hαAtom, hr, hCentres, hCover, hαε, hy, hρ, ?_, ?_⟩
  · intro n
    obtain ⟨hc, hp, hcap, hsub, _, _, _, hmass, hupper⟩ := hSel n
    exact ⟨hc, hp, hcap, hsub, hmass, hupper⟩
  intro ψ er
  have hAffine (n : ℕ) := affine_mass (y n) (ρ n) (hPos n) (hInt (n + N))
  have hBalls (n : ℕ) (z : E4) (s : ℝ) :
      ψ n '' Metric.closedBall z s = Metric.closedBall (ψ n z) (ρ n * s) := (hAffine n).1 z s
  have hEr (n : ℕ) : Integrable (er n) volume := (hAffine n).2.1
  have hIntegral (n : ℕ) (Q : Set E4) (hQ : MeasurableSet Q) :
      (∫ x in Q, er n x) = ∫ x in ψ n '' Q, e (n + N) x := (hAffine n).2.2 Q hQ
  have hErNonneg (n : ℕ) (x : E4) : 0 ≤ er n x := by
    change 0 ≤ ρ n ^ 4 * e (n + N) (ψ n x)
    exact mul_nonneg (pow_nonneg (hPos n).le 4) (hNonneg _ _)
  have hCentral (n : ℕ) : (∫ x in P, er n x) = α := by
    change (∫ x in Metric.closedBall (0 : E4) 1, er n x) = α
    have hψ0 : ψ n (0 : E4) = y n := by simp [ψ]
    rw [hIntegral n _ Metric.isClosed_closedBall.measurableSet, hBalls n, hψ0, mul_one]
    exact (hSel n).2.2.2.2.2.2.2.1
  have hInside : ∀ᶠ n in atTop, ∀ x ∈ K, ψ n x ∈ Metric.closedBall x₀ r :=
    eventual_affine_inside hr (zero_lt_one.trans hT) hy hρ hPos
  have hSmall : ∀ᶠ n in atTop, ∀ z ∈ K, ∀ s : ℝ, s ≤ 1 →
      (∫ x in Metric.closedBall z s, er n x) ≤ α := by
    filter_upwards [hInside] with n hn
    intro z hz s hs
    have hRad : ρ n * s ≤ ρ n := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (hPos n).le
    have hBound := (hSel n).2.2.2.2.2.2.2.2 (ψ n z) (hn z hz) (ρ n * s) hRad
    rw [hIntegral n _ Metric.isClosed_closedBall.measurableSet, hBalls n,
      density_integral (hInt (n + N)) (hNonneg (n + N)) Metric.isClosed_closedBall.measurableSet]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound).trans_eq (ENNReal.toReal_ofReal hα.le)
  have hKSmall : ∀ᶠ n in atTop, (∫ x in K, er n x) ≤ (centres.card : ℝ) * α :=
    hSmall.mono fun n hn => cover_integral_bound Metric.isClosed_closedBall.measurableSet
      centres hCover (hEr n) (hErNonneg n) (fun z hz => hn z (hCentres hz) 1 le_rfl)
  exact ⟨hEr, hIntegral, hCentral, hInside, hSmall, hKSmall, nested_cutoffs hT⟩

run_cmd recordBoundary "SAME_POSITIVE_MASS_AND_COMMON_SMALL_ENERGY"

end KnotHolonomy.ProofExecution20261113.OriginalPositiveConcentrationSuppliesOneCommonSmallEnergyPlateau
