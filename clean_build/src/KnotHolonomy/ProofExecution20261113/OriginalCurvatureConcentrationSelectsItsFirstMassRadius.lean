import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 5500000

namespace KnotHolonomy.ProofExecution20261113.OriginalCurvatureConcentrationSelectsItsFirstMassRadius

private abbrev X := S4StereographicMetric.E4

private def indicatorOne (D : Set X) : X → ℝ := D.indicator 1

private def ballMass (μ : Measure X) (z : X × ℝ) : ℝ :=
  (μ (Metric.ball z.1 z.2)).toReal

private def recordBoundary (label : String) : IO Unit :=
  IO.eprintln ("B933:" ++ label ++ ":NOT_PASS")

private theorem measure_indicator (μ : Measure X) {D : Set X} (hD : MeasurableSet D) :
    (∫ x, indicatorOne D x ∂μ) = (μ D).toReal :=
  integral_indicator_one hD

private theorem continuous_mass (μ : Measure X) [IsFiniteMeasure μ]
    (hSphere : ∀ y r, μ (Metric.sphere y r) = 0) : Continuous (ballMass μ) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let b : X × ℝ → X → ℝ := fun w => indicatorOne (Metric.ball w.1 w.2)
  have hEq (w : X × ℝ) : ∫ x, b w x ∂μ = ballMass μ w :=
    measure_indicator μ Metric.isOpen_ball.measurableSet
  have hCont :
      Tendsto (fun w : X × ℝ => ∫ x, b w x ∂μ) (𝓝 z) (𝓝 (∫ x, b z x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ : X => (1 : ℝ))
    · exact Eventually.of_forall fun w =>
        (measurable_const.indicator Metric.isOpen_ball.measurableSet).aestronglyMeasurable
    · refine Eventually.of_forall fun w => Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ Metric.ball w.1 w.2 <;> simp [b, indicatorOne, hx]
    · exact integrable_const 1
    · have hn : ∀ᵐ x ∂μ, x ∉ Metric.sphere z.1 z.2 := by
        apply ae_iff.mpr
        simpa only [not_not, Set.ofPred_mem_eq] using hSphere z.1 z.2
      filter_upwards [hn] with x hx
      have hd : Continuous (fun w : X × ℝ => dist x w.1) :=
        (continuous_const : Continuous (fun _ : X × ℝ => x)).dist continuous_fst
      have heq : (fun w => b w x) =ᶠ[𝓝 z] (fun _ => b z x) := by
        by_cases h : dist x z.1 < z.2
        · have he : ∀ᶠ w : X × ℝ in 𝓝 z, dist x w.1 < w.2 :=
            hd.continuousAt.eventually_lt continuous_snd.continuousAt h
          filter_upwards [he] with w hw
          simp [b, indicatorOne, Metric.mem_ball, h, hw]
        · have hs : z.2 < dist x z.1 :=
            lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (show dist x z.1 ≠ z.2 from hx))
          have he : ∀ᶠ w : X × ℝ in 𝓝 z, w.2 < dist x w.1 :=
            continuous_snd.continuousAt.eventually_lt hd.continuousAt hs
          filter_upwards [he] with w hw
          simp [b, indicatorOne, Metric.mem_ball, h, not_lt_of_gt hw]
      exact (tendsto_congr' heq).mpr tendsto_const_nhds
  change Tendsto (fun w : X × ℝ => ballMass μ w) (𝓝 z) (𝓝 (ballMass μ z))
  simpa only [hEq] using hCont

private theorem closed_mass_eq (μ : Measure X) {y : X} {r : ℝ}
    (hSphere : μ (Metric.sphere y r) = 0) :
    μ (Metric.closedBall y r) = μ (Metric.ball y r) := by
  apply le_antisymm _ (measure_mono Metric.ball_subset_closedBall)
  calc
    μ (Metric.closedBall y r) = μ (Metric.ball y r ∪ Metric.sphere y r) := by
      rw [Metric.ball_union_sphere]
    _ ≤ μ (Metric.ball y r) + μ (Metric.sphere y r) := measure_union_le _ _
    _ = _ := by rw [hSphere, add_zero]

#eval recordBoundary "FINITE_CONTINUOUS_BALL_MASS"

private def hatValue (x₀ : X) (r : ℝ) (x : X) : ℝ :=
  max 0 (1 - dist x x₀ / r)

private theorem hat_nonneg (x₀ : X) (r : ℝ) (x : X) : 0 ≤ hatValue x₀ r x :=
  le_max_left _ _

private theorem hat_le_one (x₀ : X) (r : ℝ) (hr : 0 < r) (x : X) :
    hatValue x₀ r x ≤ 1 :=
  max_le (by norm_num) (sub_le_self _ (div_nonneg dist_nonneg hr.le))

private def massProbe (x₀ : X) (r : ℝ) (hr : 0 < r) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨hatValue x₀ r, continuous_const.max
      (continuous_const.sub ((continuous_id.dist continuous_const).div_const r))⟩ 1
    (fun x y => by
      rw [Real.dist_eq, abs_le]
      change -(1 : ℝ) ≤ hatValue x₀ r x - hatValue x₀ r y ∧
        hatValue x₀ r x - hatValue x₀ r y ≤ 1
      constructor <;> linarith [hat_nonneg x₀ r x, hat_nonneg x₀ r y,
        hat_le_one x₀ r hr x, hat_le_one x₀ r hr y])

private theorem probe_integrable (μ : Measure X) [IsFiniteMeasure μ] (x₀ : X) (r : ℝ) (hr : 0 < r) :
    Integrable (fun x => massProbe x₀ r hr x) μ := by
  apply (integrable_const (1 : ℝ)).mono' ((massProbe x₀ r hr).continuous.measurable.aestronglyMeasurable)
  refine Eventually.of_forall fun x => ?_
  change ‖hatValue x₀ r x‖ ≤ 1
  rw [Real.norm_of_nonneg (hat_nonneg x₀ r x)]
  exact hat_le_one x₀ r hr x

private theorem eventual_mass (μ : ℕ → Measure X) (hμ : ∀ n, IsFiniteMeasure (μ n))
    (ν : Measure X) [IsFiniteMeasure ν]
    (hWeak : ∀ φ : X →ᵇ ℝ,
      Tendsto (fun n => ∫ x, φ x ∂(μ n)) atTop (𝓝 (∫ x, φ x ∂ν)))
    (x₀ : X) {α : ℝ} (hAtom : α < (ν {x₀}).toReal) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ n in atTop, α < ballMass (μ n) (x₀,r) := by
  let φ := massProbe x₀ r hr
  have hl : (ν {x₀}).toReal ≤ ∫ x, φ x ∂ν := by
    rw [← measure_indicator ν (measurableSet_singleton x₀)]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton x₀))
      (probe_integrable ν x₀ r hr) (fun x => ?_)
    by_cases hx : x = x₀
    · subst x
      change indicatorOne {x₀} x₀ ≤ hatValue x₀ r x₀
      simp [indicatorOne, hatValue]
    · change indicatorOne {x₀} x ≤ hatValue x₀ r x
      rw [indicatorOne, Set.indicator_of_notMem (show x ∉ ({x₀} : Set X) from hx)]
      exact hat_nonneg x₀ r x
  have hu (n : ℕ) : (∫ x, φ x ∂(μ n)) ≤ ballMass (μ n) (x₀,r) := by
    let _ : IsFiniteMeasure (μ n) := hμ n
    rw [ballMass, ← measure_indicator (μ n) Metric.isOpen_ball.measurableSet]
    refine integral_mono (probe_integrable (μ n) x₀ r hr)
      ((integrable_const (1 : ℝ)).indicator Metric.isOpen_ball.measurableSet) (fun x => ?_)
    change hatValue x₀ r x ≤ indicatorOne (Metric.ball x₀ r) x
    by_cases hx : x ∈ Metric.ball x₀ r
    · simpa [indicatorOne, hx] using hat_le_one x₀ r hr x
    · have hd : r ≤ dist x x₀ := le_of_not_gt (show ¬ dist x x₀ < r from hx)
      have hdiv : 1 ≤ dist x x₀ / r := (le_div_iff₀ hr).2 (by simpa using hd)
      simp [hatValue, indicatorOne, hx, sub_nonpos.mpr hdiv]
  exact ((hWeak φ).eventually (lt_mem_nhds (hAtom.trans_le hl))).mono
    fun n hn => hn.trans_le (hu n)

private theorem minimize_radius (μ : Measure X) (hm : Continuous (ballMass μ))
    (C : Set X) (x₀ : X) {α R : ℝ} (hC : IsCompact C) (hx₀ : x₀ ∈ C)
    (hα : 0 < α) (hR : 0 < R) (hBig : α < ballMass μ (x₀,R)) :
    ∃ y : X, ∃ r : ℝ, y ∈ C ∧ 0 < r ∧ r ≤ R ∧ ballMass μ (y,r) = α ∧
      (∀ z ∈ C, ballMass μ (z,r) ≤ α) ∧
      (∀ z ∈ C, ∀ t ∈ Set.Icc (0 : ℝ) R, α ≤ ballMass μ (z,t) → r ≤ t) := by
  let D : Set (X × ℝ) := (C ×ˢ Set.Icc 0 R) ∩ {p | α ≤ ballMass μ p}
  have hD : IsCompact D := (hC.prod isCompact_Icc).inter_right (isClosed_le continuous_const hm)
  have hNonempty : D.Nonempty := ⟨(x₀,R), ⟨hx₀, hR.le, le_rfl⟩, hBig.le⟩
  obtain ⟨p, hp, hMin⟩ := hD.exists_isMinOn hNonempty continuous_snd.continuousOn
  have hpC : p.1 ∈ C := hp.1.1
  have hpR : p.2 ∈ Set.Icc (0 : ℝ) R := hp.1.2
  have hpMass : α ≤ ballMass μ p := hp.2
  have hpPos : 0 < p.2 := by
    by_contra! h
    have heq : p.2 = 0 := le_antisymm h hpR.1
    exact (not_le_of_gt hα) (by simpa [ballMass, heq] using hpMass)
  have hLess (z : X) (hz : z ∈ C) : ballMass μ (z,p.2) ≤ α := by
    by_contra! hAbove
    have ho : IsOpen {t : ℝ | α < ballMass μ (z,t)} :=
      isOpen_lt continuous_const (hm.comp (continuous_const.prodMk continuous_id))
    obtain ⟨e, he, hBall⟩ := Metric.isOpen_iff.mp ho p.2 hAbove
    let d := min (p.2 / 2) (e / 2)
    have hd : 0 < d := lt_min (half_pos hpPos) (half_pos he)
    have hd₁ : d ≤ p.2 / 2 := min_le_left _ _
    have hd₂ : d ≤ e / 2 := min_le_right _ _
    let t := p.2 - d
    have ht : t < p.2 := by dsimp only [t]; linarith
    have ht₀ : 0 ≤ t := by dsimp only [t]; linarith
    have htBall : t ∈ Metric.ball p.2 e := by
      rw [Metric.mem_ball, Real.dist_eq]
      have eq : t - p.2 = -d := by dsimp only [t]; ring
      rw [eq, abs_neg, abs_of_pos hd]
      linarith
    have htMass : α < ballMass μ (z,t) := hBall htBall
    have htD : (z,t) ∈ D := ⟨⟨hz, ht₀, ht.le.trans hpR.2⟩, htMass.le⟩
    exact (not_le_of_gt ht) (hMin htD)
  exact ⟨p.1, p.2, hpC, hpPos, hpR.2, le_antisymm (hLess _ hpC) hpMass, hLess,
    fun z hz t ht hmass => hMin (show (z,t) ∈ D from ⟨⟨hz,ht⟩, hmass⟩)⟩

#eval recordBoundary "FIRST_MASS_RADIUS_COMPACT_MINIMUM"

theorem the_original_curvature_measures_have_their_first_positive_mass_radius :
∀ (e : ℕ → S4StereographicMetric.E4 → ℝ),
  (∀ n, Integrable (e n) (volume : Measure S4StereographicMetric.E4)) →
  (∀ n x, 0 ≤ e n x) →
  let μ := fun n => (volume : Measure S4StereographicMetric.E4).withDensity
    (fun x => ENNReal.ofReal (e n x));
  (∀ n, IsFiniteMeasure (μ n)) ∧
  (∀ n, Continuous fun z : S4StereographicMetric.E4 × ℝ =>
    (μ n (Metric.ball z.1 z.2)).toReal) ∧
  (∀ n (y : S4StereographicMetric.E4) (r : ℝ),
    μ n (Metric.closedBall y r) = μ n (Metric.ball y r)) ∧
  ∀ (ν : Measure S4StereographicMetric.E4), IsFiniteMeasure ν →
    (∀ φ : S4StereographicMetric.E4 →ᵇ ℝ,
      Tendsto (fun n => ∫ x, φ x ∂(μ n)) atTop (𝓝 (∫ x, φ x ∂ν))) →
    ∀ (C : Set S4StereographicMetric.E4) (x₀ : S4StereographicMetric.E4) (α R : ℝ),
      IsCompact C → x₀ ∈ C → 0 < α → α < (ν {x₀}).toReal → 0 < R →
      ∃ (N : ℕ) (y : ℕ → S4StereographicMetric.E4) (ρ : ℕ → ℝ),
        Tendsto ρ atTop (𝓝 0) ∧
        ∀ n, y n ∈ C ∧ 0 < ρ n ∧ ρ n ≤ R ∧
          μ (n + N) (Metric.ball (y n) (ρ n)) = ENNReal.ofReal α ∧
          μ (n + N) (Metric.closedBall (y n) (ρ n)) = ENNReal.ofReal α ∧
          (∫ x in Metric.ball (y n) (ρ n), e (n + N) x) = α ∧
          (∫ x in Metric.closedBall (y n) (ρ n), e (n + N) x) = α ∧
          ∀ z ∈ C, ∀ r ≤ ρ n, μ (n + N) (Metric.closedBall z r) ≤ ENNReal.ofReal α
:= by
  intro e hInt hNonneg μ
  have hFinite (n : ℕ) : IsFiniteMeasure (μ n) := by
    constructor
    change ((volume : Measure X).withDensity (fun x => ENNReal.ofReal (e n x))) univ < ⊤
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall (hNonneg n))).mp
      (hInt n).hasFiniteIntegral)
  have hSphere (n : ℕ) (y : X) (r : ℝ) : μ n (Metric.sphere y r) = 0 :=
    withDensity_absolutelyContinuous _ _ (Measure.addHaar_sphere (volume : Measure X) y r)
  have hCont (n : ℕ) : Continuous (ballMass (μ n)) := by
    let _ : IsFiniteMeasure (μ n) := hFinite n
    exact continuous_mass (μ n) (hSphere n)
  have hClosed (n : ℕ) (y : X) (r : ℝ) :
      μ n (Metric.closedBall y r) = μ n (Metric.ball y r) :=
    closed_mass_eq (μ n) (hSphere n y r)
  refine ⟨hFinite, hCont, hClosed, ?_⟩
  intro ν hν hWeak C x₀ α R hC hx₀ hα hAtom hR
  let _ : IsFiniteMeasure ν := hν
  have hEvent := eventual_mass μ hFinite ν hWeak x₀ hAtom
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hEvent R hR)
  have hChoose (n : ℕ) := minimize_radius (μ (n+N)) (hCont (n+N)) C x₀ hC hx₀ hα hR
    (hN (n+N) (by omega))
  choose y ρ hy hρpos hρR hEq hUpper hMin using hChoose
  have hρ : Tendsto ρ atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    let r := min R (ε / 2)
    have hr : 0 < r := lt_min hR (half_pos hε)
    have hrR : r ≤ R := min_le_left _ _
    have hrε : r < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
    filter_upwards [(tendsto_add_atTop_nat N).eventually (hEvent r hr)] with n hn
    have hn' : α ≤ ballMass (μ (n+N)) (x₀,r) := hn.le
    have hle : ρ n ≤ r := hMin n x₀ hx₀ r ⟨hr.le,hrR⟩ hn'
    rw [Real.dist_eq, sub_zero, abs_of_pos (hρpos n)]
    exact hle.trans_lt hrε
  refine ⟨N, y, ρ, hρ, ?_⟩
  intro n
  let _ : IsFiniteMeasure (μ (n+N)) := hFinite (n+N)
  have hBall : μ (n+N) (Metric.ball (y n) (ρ n)) = ENNReal.ofReal α := by
    rw [← hEq n]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hCball : μ (n+N) (Metric.closedBall (y n) (ρ n)) = ENNReal.ofReal α :=
    (hClosed _ _ _).trans hBall
  have massRewrite (D : Set X) (hD : MeasurableSet D) :
      (∫ x in D, e (n+N) x) = (μ (n+N) D).toReal := by
    change (∫ x in D, e (n+N) x ∂(volume : Measure X)) =
      (((volume : Measure X).withDensity (fun x => ENNReal.ofReal (e (n+N) x))) D).toReal
    rw [withDensity_apply _ hD]
    exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hNonneg (n+N)))
      (hInt (n+N)).aestronglyMeasurable.restrict
  refine ⟨hy n, hρpos n, hρR n, hBall, hCball, ?_, ?_, ?_⟩
  · rw [massRewrite _ Metric.isOpen_ball.measurableSet, hBall, ENNReal.toReal_ofReal hα.le]
  · rw [massRewrite _ Metric.isClosed_closedBall.measurableSet, hCball, ENNReal.toReal_ofReal hα.le]
  · intro z hz t ht
    have hle := measure_mono (μ := μ (n+N)) (Metric.closedBall_subset_closedBall (x := z) ht)
    refine hle.trans ?_
    rw [hClosed]
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μ (n+N)) (Metric.ball z (ρ n)))]
    exact ENNReal.ofReal_le_ofReal (hUpper n z hz)

#eval recordBoundary "SAME_OPEN_CLOSED_DENSITY_MASS_AND_ZERO_LIMIT"

end KnotHolonomy.ProofExecution20261113.OriginalCurvatureConcentrationSelectsItsFirstMassRadius

#eval IO.eprintln "B933:SOURCE_EOF:NOT_PASS"

