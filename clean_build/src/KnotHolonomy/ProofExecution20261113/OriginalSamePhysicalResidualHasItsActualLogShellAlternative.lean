import KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeCoreHasItsActualUnrescaledDefectMeasure
import KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorRadialCutsHaveTheirActualMovingWeakAnnuli
import KnotHolonomy.ProofExecution20261113.OriginalNativeLogAnnuliSupplyTheirActualGoodSpheres
import KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
import KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualAffineDensityIdentity.DensitySupport
import KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.JointSupport

noncomputable section


open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal

namespace KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative.AlignmentSupport
open KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeCoreHasItsActualUnrescaledDefectMeasure.WeakSupport
open private physical_bad_radii_are_countable from
  KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeCoreHasItsActualUnrescaledDefectMeasure
open private e239_set_limit from
  KnotHolonomy.ProofExecution20261113.OriginalBufferedSeparatorRadialCutsHaveTheirActualMovingWeakAnnuli

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 7000000

private theorem a_positive_interval_has_an_actual_boundary_null_radius
    (x₀ : E4) (μ : FiniteMeasure E4) (l u : ℝ) (hlu : l < u) :
    ∃ r ∈ Ioo l u, (μ : Measure E4) (frontier (Metric.ball x₀ r)) = 0 := by
  let bad := {r : ℝ | 0 < (μ : Measure E4) (Metric.sphere x₀ r)}
  have hc : bad.Countable := physical_bad_radii_are_countable x₀ μ
  have h : ∃ r ∈ Ioo l u, r ∉ bad := by
    by_contra! hh
    have hz : (volume : Measure ℝ) (Ioo l u) = 0 := (hc.mono (fun r hr => hh r hr)).measure_zero _
    rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hz
    linarith
  obtain ⟨r,hr,hg⟩ := h
  exact ⟨r,hr,measure_mono_null Metric.frontier_ball_subset_sphere (le_antisymm (le_of_not_gt hg) bot_le)⟩

private theorem any_positive_radii_shrinking_to_zero_read_the_actual_point_mass
    (η : FiniteMeasure E4) (x₀ : E4) (r : ℕ → ℝ) (hpos : ∀ n, 0 < r n)
    (h0 : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => ((η : Measure E4) (Metric.ball x₀ (r n))).toReal) atTop
      (𝓝 (((η : Measure E4) {x₀}).toReal)) := by
  let d : ℕ → ℝ := fun n => (1/2 : ℝ)^n
  have hD : Tendsto d atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hDP (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hDA : StrictAnti d := strictAnti_nat_of_succ_lt (fun n => by
    rw [show d (n+1) = d n * (1/2 : ℝ) by simp only [d,pow_succ]]
    linarith [hDP n])
  let B := fun n => Metric.ball x₀ (d n)
  have hBA : Antitone B := fun _ _ hn => Metric.ball_subset_ball (hDA.antitone hn)
  have hInt : (⋂ n, B n) = ({x₀} : Set E4) := by
    ext x
    constructor
    · intro hx
      apply Set.mem_singleton_iff.mpr
      by_contra hne
      obtain ⟨j,hj⟩ := (hD.eventually_lt_const (dist_pos.mpr hne)).exists
      exact (lt_asymm (Metric.mem_ball.mp (Set.mem_iInter.mp hx j))) hj
    · rintro rfl
      exact Set.mem_iInter.mpr (fun j => Metric.mem_ball_self (hDP j))
  have hEN : Tendsto (fun n => (η : Measure E4) (B n)) atTop (𝓝 ((η : Measure E4) {x₀})) := by
    rw [← hInt]
    exact tendsto_measure_iInter_atTop (fun _ => Metric.isOpen_ball.measurableSet.nullMeasurableSet)
      hBA ⟨0,measure_ne_top (η : Measure E4) _⟩
  have hReal := (ENNReal.continuousAt_toReal (measure_ne_top (η : Measure E4) _)).tendsto.comp hEN
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    exact Eventually.of_forall (fun n => ha.trans_le
      (ENNReal.toReal_mono (measure_ne_top (η : Measure E4) _)
        (measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_ball_self (hpos n))))))
  · intro a ha
    obtain ⟨j,hj⟩ := (hReal.eventually_lt_const ha).exists
    filter_upwards [h0.eventually_lt_const (hDP j)] with n hn
    exact (ENNReal.toReal_mono (measure_ne_top (η : Measure E4) _)
      (measure_mono (Metric.ball_subset_ball hn.le))).trans_lt hj

def ExpectedActualMovingCenterResidualAlignment : Prop :=
  ∀ (x₀ : E4) (U : Set E4) (m : ℕ → FiniteMeasure E4) (μ η : FiniteMeasure E4)
    (c : ℕ → E4) (a ρ : ℕ → ℝ),
    let C := fun n => Metric.closedBall (c n) (a n)
    let out := fun n => actualPhysicalRestrict (m n) (C n)ᶜ
    IsOpen U → x₀ ∈ U → (η : Measure E4) ≤ (μ : Measure E4) →
    (∀ n, 0 < a n) → Tendsto c atTop (𝓝 x₀) → Tendsto a atTop (𝓝 0) →
    StrictAnti ρ → (∀ n, 0 < ρ n) → Tendsto ρ atTop (𝓝 0) →
    (∀ n, (μ : Measure E4) (frontier (Metric.ball x₀ (ρ n))) = 0) →
    Tendsto out atTop (𝓝 η) →
    ∃ (offset : ℕ) (sel : ℕ → ℕ),
      let R := fun j => ρ (j + offset)
      let V := fun j => Metric.ball x₀ (R j)
      let W := fun j => Metric.ball (c (sel j)) (R j)
      StrictMono sel ∧ StrictAnti R ∧ Tendsto R atTop (𝓝 0) ∧
      (∀ j, 0 < a (sel j) ∧ a (sel j) < R j ∧ C (sel j) ⊆ W j ∧
        V j ⊆ U ∧ Metric.ball (c (sel j)) (Real.exp 1 * R j) ⊆ U) ∧
      Tendsto (fun j => dist (c (sel j)) x₀ / R j) atTop (𝓝 0) ∧
      Tendsto (fun j => a (sel j) / R j) atTop (𝓝 0) ∧
      Tendsto (fun j => ((out (sel j) : Measure E4) (V j)).toReal) atTop
        (𝓝 (((η : Measure E4) {x₀}).toReal)) ∧
      Tendsto (fun j => ((out (sel j) : Measure E4) (W j)).toReal) atTop
        (𝓝 (((η : Measure E4) {x₀}).toReal))

/-- The alignment deepens, rather than replacing, the actual residual subsequence.
The original fixed-center null radii are kept up to a fixed tail. -/
theorem the_same_actual_physical_residual_aligns_its_moving_center_at_null_radii :
    ExpectedActualMovingCenterResidualAlignment := by
  intro x₀ U m μ η c a ρ C out hU hxU hηle hAP hC0 hA0 hAnti hRP hR0 hNull hOut
  obtain ⟨d,hd,hUball⟩ := Metric.isOpen_iff.mp hU x₀ hxU
  let B := Real.exp 1 + 3
  have hBP : 0 < B := by dsimp [B]; positivity
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.1 (hR0.eventually_lt_const (div_pos hd hBP))
  let R := fun j : ℕ => ρ (j + k₀)
  have hR (j : ℕ) : 0 < R j := hRP _
  have hRA : StrictAnti R := fun _ _ h => hAnti (Nat.add_lt_add_right h _)
  have hRz : Tendsto R atTop (𝓝 0) :=
    hR0.comp (tendsto_add_atTop_nat k₀)
  have hRdom (j : ℕ) : R j * B < d := (lt_div_iff₀ hBP).1 (hk₀ (j+k₀) (by omega))
  obtain ⟨lo,hlo,hloNull⟩ : ∃ lo : ℕ → ℝ, (∀ j, lo j ∈ Ioo (R j/4) (R j/2)) ∧
      (∀ j, (μ : Measure E4) (frontier (Metric.ball x₀ (lo j))) = 0) := by
    choose lo hLo hN using fun j => a_positive_interval_has_an_actual_boundary_null_radius
      x₀ μ (R j/4) (R j/2) (by linarith [hR j])
    exact ⟨lo,hLo,hN⟩
  obtain ⟨hi,hhi,hhiNull⟩ : ∃ hi : ℕ → ℝ, (∀ j, hi j ∈ Ioo (2*R j) (3*R j)) ∧
      (∀ j, (μ : Measure E4) (frontier (Metric.ball x₀ (hi j))) = 0) := by
    choose hi hHi hN using fun j => a_positive_interval_has_an_actual_boundary_null_radius
      x₀ μ (2*R j) (3*R j) (by linarith [hR j])
    exact ⟨hi,hHi,hN⟩
  have hLoP (j : ℕ) : 0 < lo j := (by linarith [hR j] : 0 < R j / 4).trans (hlo j).1
  have hHiP (j : ℕ) : 0 < hi j := (by linarith [hR j] : 0 < 2*R j).trans (hhi j).1
  have shrink (x : ℕ → ℝ) (hp : ∀ j, 0 < x j) (hu : ∀ j, x j < 3 * R j) :
      Tendsto x atTop (𝓝 0) := by
    have h := hRz.const_mul (3 : ℝ)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(by simpa using h : Tendsto (fun j => 3*R j) atTop (𝓝 0)).eventually_lt_const hε]
      with j hj
    rw [Real.dist_eq,sub_zero,abs_of_pos (hp j)]
    exact (hu j).trans hj
  have hLoZ : Tendsto lo atTop (𝓝 0) :=
    shrink lo hLoP (fun j => (hlo j).2.trans (by linarith [hR j]))
  have hHiZ : Tendsto hi atTop (𝓝 0) := shrink hi hHiP (fun j => (hhi j).2)
  let V := fun j => Metric.ball x₀ (R j)
  let VL := fun j => Metric.ball x₀ (lo j)
  let VU := fun j => Metric.ball x₀ (hi j)
  have readFixed (S : Set E4) (hn : (μ : Measure E4) (frontier S) = 0) :
      Tendsto (fun n => ((out n : Measure E4) S).toReal) atTop (𝓝 (((η : Measure E4) S).toReal)) := by
    have hn' : (η : Measure E4) (frontier S) = 0 := le_antisymm ((hηle _).trans_eq hn) bot_le
    exact (ENNReal.continuousAt_toReal (measure_ne_top (η : Measure E4) S)).tendsto.comp
      (e239_set_limit hOut S hn')
  let δ := fun j : ℕ => (1/4 : ℝ) * (1/2 : ℝ)^j
  have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  have hδu (j : ℕ) : δ j ≤ 1/4 := by
    dsimp [δ]
    exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  have hδz : Tendsto δ atTop (𝓝 0) := by
    have hh : Tendsto (fun j : ℕ => (1/2 : ℝ)^j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [δ] using hh.const_mul (1/4 : ℝ)

  let mass := fun n S => ((out n : Measure E4) S).toReal
  have hE (j : ℕ) : ∀ᶠ n in atTop,
      dist (c n) x₀ < δ j * R j ∧ a n < δ j * R j ∧
      dist (mass n (VL j)) (((η : Measure E4) (VL j)).toReal) < δ j ∧
      dist (mass n (V j)) (((η : Measure E4) (V j)).toReal) < δ j ∧
      dist (mass n (VU j)) (((η : Measure E4) (VU j)).toReal) < δ j := by
    have hP : 0 < δ j * R j := mul_pos (hδ j) (hR j)
    filter_upwards [Metric.tendsto_nhds.mp hC0 _ hP,hA0.eventually_lt_const hP,
      Metric.tendsto_nhds.mp (readFixed (VL j) (hloNull j)) _ (hδ j),
      Metric.tendsto_nhds.mp (readFixed (V j) (hNull (j+k₀))) _ (hδ j),
      Metric.tendsto_nhds.mp (readFixed (VU j) (hhiNull j)) _ (hδ j)] with n hc ha hL hV hH
    exact ⟨hc,ha,hL,hV,hH⟩
  choose cut hCut using fun j => eventually_atTop.1 (hE j)
  let sel : ℕ → ℕ := Nat.rec (cut 0) (fun j k => max (k+1) (cut (j+1)))
  have hSel (j : ℕ) : cut j ≤ sel j := by cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_right _ _
  have hSM : StrictMono sel :=
    strictMono_nat_of_lt_succ (fun j => (Nat.lt_succ_self _).trans_le (le_max_left _ _))
  have outj (j : ℕ) := hCut j (sel j) (hSel j)
  let W := fun j => Metric.ball (c (sel j)) (R j)
  have hδQuarter (j : ℕ) : δ j * R j ≤ R j / 4 := by
    have h := mul_le_mul_of_nonneg_right (hδu j) (hR j).le
    simpa [div_eq_mul_inv,mul_comm] using h
  have hShift (j : ℕ) : dist (c (sel j)) x₀ < R j/4 :=
    (outj j).1.trans_le (hδQuarter j)
  have hSize (j : ℕ) : a (sel j) < R j :=
    (outj j).2.1.trans_le ((hδQuarter j).trans (by linarith [hR j]))
  have hLower (j : ℕ) : VL j ⊆ W j := by
    intro x hx
    have h1 := Metric.mem_ball.mp hx
    have h2 := hShift j
    rw [dist_comm] at h2
    exact Metric.mem_ball.mpr ((dist_triangle x x₀ (c (sel j))).trans_lt
      (by linarith [(hlo j).2,hR j]))
  have hUpper (j : ℕ) : W j ⊆ VU j := by
    intro x hx
    have h1 := Metric.mem_ball.mp hx
    exact Metric.mem_ball.mpr ((dist_triangle x (c (sel j)) x₀).trans_lt
      (by linarith [hShift j,(hhi j).1,hR j]))
  have hRexp (j : ℕ) : 0 ≤ Real.exp 1 * R j := (mul_pos (Real.exp_pos _) (hR j)).le
  have hEin (j : ℕ) : Metric.ball (c (sel j)) (Real.exp 1 * R j) ⊆ U := by
    intro x hx
    apply hUball
    have hb := hRdom j
    dsimp [B] at hb
    exact Metric.mem_ball.mpr ((dist_triangle x (c (sel j)) x₀).trans_lt
      (by nlinarith [Metric.mem_ball.mp hx,hShift j,hR j]))
  have hVin (j : ℕ) : V j ⊆ U := by
    apply (Metric.ball_subset_ball ?_).trans hUball
    have hb := hRdom j
    dsimp [B] at hb
    nlinarith [hRexp j,hR j]
  have convergeRatio (q : ℕ → ℝ) (hp : ∀ j, 0 ≤ q j)
      (hq : ∀ j, q j < δ j * R j) :
      Tendsto (fun j => q j / R j) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨?_,?_⟩
    · intro u hu
      exact Eventually.of_forall (fun j => hu.trans_le (div_nonneg (hp j) (hR j).le))
    · intro u hu
      exact (hδz.eventually_lt_const hu).mono (fun j hj => ((div_lt_iff₀ (hR j)).2 (hq j)).trans hj)
  have convertMass (K : ℕ → Set E4)
      (hFlat : Tendsto (fun j => ((η : Measure E4) (K j)).toReal) atTop
        (𝓝 (((η : Measure E4) {x₀}).toReal)))
      (hErr : ∀ j, dist (mass (sel j) (K j)) (((η : Measure E4) (K j)).toReal) < δ j) :
      Tendsto (fun j => mass (sel j) (K j)) atTop (𝓝 (((η : Measure E4) {x₀}).toReal)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hδz.eventually_lt_const (half_pos hε),Metric.tendsto_nhds.mp hFlat (ε/2) (half_pos hε)]
      with j hj hη
    exact (dist_triangle _ (((η : Measure E4) (K j)).toReal) _).trans_lt (by linarith [hErr j])
  have hL := convertMass VL
    (any_positive_radii_shrinking_to_zero_read_the_actual_point_mass η x₀ lo hLoP hLoZ) (fun j => (outj j).2.2.1)
  have hF := convertMass V
    (any_positive_radii_shrinking_to_zero_read_the_actual_point_mass η x₀ R hR hRz) (fun j => (outj j).2.2.2.1)
  have hH := convertMass VU
    (any_positive_radii_shrinking_to_zero_read_the_actual_point_mass η x₀ hi hHiP hHiZ) (fun j => (outj j).2.2.2.2)
  have hM : Tendsto (fun j => mass (sel j) (W j)) atTop (𝓝 (((η : Measure E4) {x₀}).toReal)) := by
    refine tendsto_order.2 ⟨?_,?_⟩
    · intro u hu
      exact (hL.eventually_const_lt hu).mono (fun j hj => hj.trans_le
        (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (hLower j))))
    · intro u hu
      exact (hH.eventually_lt_const hu).mono (fun j hj =>
        (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (hUpper j))).trans_lt hj)
  refine ⟨k₀,sel,hSM,hRA,hRz,?_,
    convergeRatio (fun j => dist (c (sel j)) x₀) (fun _ => dist_nonneg) (fun j => (outj j).1),
    convergeRatio (fun j => a (sel j)) (fun j => (hAP _).le) (fun j => (outj j).2.1),hF,hM⟩
  intro j
  exact ⟨hAP _,hSize j,(fun x hx => Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (hSize j))),
    hVin j,hEin j⟩

end KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative.AlignmentSupport




open Set Filter Function MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
open KnotHolonomy.Unknotting.KnotType (S3)
open KnotHolonomy.Dots.Development.SphereIntegration (sphereSurfaceMeasure)
open KnotHolonomy.ProofExecution20261113.OriginalNativeLogAnnuliSupplyTheirActualGoodSpheres

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative.ShellSupport
local notation "E4" => KnotHolonomy.Dots.Development.SphereIntegration.E4

def actualLogCoreRing (c : E4) (a R : ℝ) : Set E4 :=
  {x | Real.exp a < dist x c ∧ dist x c < R}

def actualClippedUnitLogShell (c : E4) (a R : ℝ) (k : ℕ) : Set E4 :=
  {x | Real.exp (a + (k : ℝ)) < dist x c ∧
    dist x c ≤ Real.exp (a + (k : ℝ) + 1) ∧ dist x c < R}

def actualFixedWidthLogWindow (c : E4) (a R u v : ℝ) : Set E4 :=
  actualLogCoreRing c a R ∩ {x | Real.exp u < dist x c ∧ dist x c < Real.exp v}

private theorem exp_nat_mono (a : ℝ) {i j : ℕ} (hij : i ≤ j) :
    Real.exp (a + (i : ℝ)) ≤ Real.exp (a + (j : ℝ)) :=
  Real.exp_le_exp.mpr (by
    have hcast : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    linarith)

private theorem exp_nat_succ (a : ℝ) (j : ℕ) :
    Real.exp (a + (j : ℝ) + 1) = Real.exp (a + ((j+1 : ℕ) : ℝ)) := by
  simp only [Nat.cast_add, Nat.cast_one, add_assoc]

private theorem actual_log_grid_has_cell (a y : ℝ) (m K : ℕ) (_hy : 0 < y)
    (hlo : Real.exp (a + (m : ℝ)) < y)
    (hhi : y ≤ Real.exp (a + ((m+K : ℕ) : ℝ))) :
    ∃ i : Fin K, Real.exp (a + ((m+i.val : ℕ) : ℝ)) < y ∧
      y ≤ Real.exp (a + ((m+i.val : ℕ) : ℝ) + 1) := by
  have hex : ∃ k : ℕ, y ≤ Real.exp (a + ((m+k : ℕ) : ℝ)) := ⟨K, hhi⟩
  let L := Nat.find hex
  have hLlo : L ≠ 0 := by
    intro h
    have hs := Nat.find_spec hex
    change y ≤ Real.exp (a + ((m+L : ℕ) : ℝ)) at hs
    rw [h, Nat.add_zero] at hs
    exact (not_le_of_gt hlo) hs
  have hLK : L ≤ K := Nat.find_min' hex hhi
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hLlo
  have hiK : i < K := by omega
  refine ⟨⟨i,hiK⟩, ?_, ?_⟩
  · by_contra! h
    have hiL : L ≤ i := Nat.find_min' hex h
    omega
  · have hs := Nat.find_spec hex
    change y ≤ Real.exp (a + ((m+L : ℕ) : ℝ)) at hs
    simpa only [hi, Nat.succ_eq_add_one, ← Nat.add_assoc, ← exp_nat_succ] using hs

private theorem actual_shell_measurable (c : E4) (a R : ℝ) (k : ℕ) :
    MeasurableSet (actualClippedUnitLogShell c a R k) := by
  change MeasurableSet
    ((fun x : E4 => dist x c) ⁻¹' (Ioi (Real.exp (a + (k : ℝ))) ∩
       (Iic (Real.exp (a + (k : ℝ) + 1)) ∩ Iio R)))
  exact (continuous_id.dist continuous_const).measurable
    (measurableSet_Ioi.inter (measurableSet_Iic.inter measurableSet_Iio))

private theorem actual_shell_inside_ring (c : E4) (a R : ℝ) (k : ℕ) :
    actualClippedUnitLogShell c a R k ⊆ actualLogCoreRing c a R := by
  intro x hx
  have hlow : Real.exp a ≤ Real.exp (a + (k : ℝ)) := by
    simpa only [Nat.cast_zero, add_zero] using
      (exp_nat_mono a (Nat.zero_le k))
  exact ⟨hlow.trans_lt hx.1, hx.2.2⟩

private theorem actual_shell_disjoint (c : E4) (a R : ℝ) :
    Pairwise (Disjoint on (actualClippedUnitLogShell c a R)) := by
  intro i j hij
  rcases (lt_or_gt_of_ne hij) with h | h
  · refine Set.disjoint_left.mpr ?_
    intro x hi hj
    have ht := exp_nat_mono a (show i+1 ≤ j by omega)
    rw [← exp_nat_succ] at ht
    exact (not_lt_of_ge (hi.2.1.trans ht)) hj.1
  · refine Set.disjoint_left.mpr ?_
    intro x hi hj
    have ht := exp_nat_mono a (show j+1 ≤ i by omega)
    rw [← exp_nat_succ] at ht
    exact (not_lt_of_ge (hj.2.1.trans ht)) hi.1

private theorem actual_window_is_covered_by_fixed_width_bins
    (c : E4) (a R : ℝ) (m q : ℕ) :
    actualFixedWidthLogWindow c a R (a+(m : ℝ)) (a+((m+q : ℕ) : ℝ)) ⊆
      ⋃ i : Fin q, actualClippedUnitLogShell c a R (m+i.val) := by
  intro x hx
  have hxlo := hx.2.1
  have hxhi := hx.2.2
  have hp := (Real.exp_pos (a+(m : ℝ))).trans hxlo
  obtain ⟨j,hj0,hj1⟩ :=
    actual_log_grid_has_cell a (dist x c) m q hp hxlo hxhi.le
  exact Set.mem_iUnion.mpr ⟨j, hj0, hj1, hx.1.2⟩

def ExpectedActualFiniteClippedUnitLogShells : Prop :=
  ∀ (c : E4) (a R : ℝ) (μ : Measure E4), Real.exp a < R →
    ∃ K : ℕ, 0 < K ∧
      Real.exp (a + ((K-1 : ℕ) : ℝ)) < R ∧ R ≤ Real.exp (a + (K : ℝ)) ∧
      (∀ j : ℕ, MeasurableSet (actualClippedUnitLogShell c a R j)) ∧
      Pairwise (Disjoint on (actualClippedUnitLogShell c a R)) ∧
      actualLogCoreRing c a R = ⋃ j : Fin K, actualClippedUnitLogShell c a R j.val ∧
      μ (actualLogCoreRing c a R) =
        ∑ j : Fin K, μ (actualClippedUnitLogShell c a R j.val) ∧
      let M := ⨆ j : Fin K, μ (actualClippedUnitLogShell c a R j.val)
      M ≤ μ (actualLogCoreRing c a R) ∧
      (∀ j : ℕ, μ (actualClippedUnitLogShell c a R j) ≤ M) ∧
      (∀ δ : ℝ≥0∞, δ < M →
        ∃ j : Fin K, δ < μ (actualClippedUnitLogShell c a R j.val)) ∧
      (∀ j : Fin (K-1),
        {x : E4 | ‖x-c‖ ∈ Ioo (Real.exp (a + (j.val : ℝ)))
            (Real.exp (a + (j.val : ℝ) + 1))} ⊆ actualClippedUnitLogShell c a R j.val) ∧
      ∀ (u v : ℝ) (q : ℕ), a ≤ u → u < v → v-u ≤ (q : ℝ) →
        μ (actualFixedWidthLogWindow c a R u v) ≤ ((q+1 : ℕ) : ℝ≥0∞) * M

theorem the_actual_physical_core_residual_has_its_finite_clipped_unit_log_shells :
    ExpectedActualFiniteClippedUnitLogShells := by
  intro c a R μ h
  have hR : 0 < R := (Real.exp_pos a).trans h
  have hex : ∃ k : ℕ, R ≤ Real.exp (a + (k : ℝ)) := by
    obtain ⟨k,hk⟩ := exists_nat_gt (Real.log R-a)
    refine ⟨k, ?_⟩
    rw [← Real.exp_log hR]
    exact Real.exp_le_exp.mpr (by linarith)
  let K := Nat.find hex
  have hK : 0 < K := by
    by_contra! hn
    have hs := Nat.find_spec hex
    change R ≤ Real.exp (a + (K : ℝ)) at hs
    rw [show K = 0 by omega, Nat.cast_zero, add_zero] at hs
    exact (not_le_of_gt h) hs
  have hhi : R ≤ Real.exp (a+(K : ℝ)) := Nat.find_spec hex
  have hlo (j : ℕ) (hj : j < K) : Real.exp (a+(j : ℝ)) < R := by
    by_contra! hz
    have hz' : K ≤ j := Nat.find_min' hex hz
    omega
  have hU : actualLogCoreRing c a R =
      ⋃ j : Fin K, actualClippedUnitLogShell c a R j.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj0,hj1⟩ := actual_log_grid_has_cell a (dist x c) 0 K
        ((Real.exp_pos a).trans hx.1)
        (by simpa using hx.1)
        (by simpa only [Nat.zero_add] using hx.2.le.trans hhi)
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      change Real.exp (a+(j.val : ℝ)) < dist x c ∧
        dist x c ≤ Real.exp (a+(j.val : ℝ)+1) ∧ dist x c < R
      simpa only [Nat.zero_add] using
        (show Real.exp (a+((0+j.val : ℕ) : ℝ)) < dist x c ∧
          dist x c ≤ Real.exp (a+((0+j.val : ℕ) : ℝ)+1) ∧ dist x c < R
          from ⟨hj0,hj1,hx.2⟩)
    · intro hx
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
      exact actual_shell_inside_ring c a R j.val hj
  have hD := actual_shell_disjoint c a R
  have hMs := actual_shell_measurable c a R
  let M := ⨆ j : Fin K, μ (actualClippedUnitLogShell c a R j.val)
  have hAll (j : ℕ) : μ (actualClippedUnitLogShell c a R j) ≤ M := by
    by_cases hj : j < K
    · exact le_iSup (fun i : Fin K => μ (actualClippedUnitLogShell c a R i.val)) ⟨j,hj⟩
    · have hz : actualClippedUnitLogShell c a R j = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact (not_lt_of_ge (hhi.trans (exp_nat_mono a (by omega)))) (hx.1.trans hx.2.2)
      simp [hz]
  refine ⟨K,hK,hlo (K-1) (by omega),hhi,hMs,hD,hU,?_,?_,hAll,?_,?_,?_⟩
  · have hd : Pairwise (Disjoint on (fun j : Fin K => actualClippedUnitLogShell c a R j.val)) := by
      intro i j hij
      exact hD (fun hv => hij (Fin.ext hv))
    rw [hU, measure_iUnion hd (fun j : Fin K => hMs j.val), tsum_fintype]
  · exact iSup_le (fun j => measure_mono (actual_shell_inside_ring c a R j.val))
  · intro δ hδ
    by_contra! hn
    exact (not_le_of_gt hδ) (iSup_le hn)
  · intro j x hx
    have hjK : j.val+1 < K := by have := j.isLt; omega
    have hEndj := hlo (j.val+1) hjK
    rw [← exp_nat_succ] at hEndj
    change ‖x-c‖ ∈ Ioo _ _ at hx
    rw [← dist_eq_norm] at hx
    exact ⟨hx.1, hx.2.le, hx.2.trans hEndj⟩
  · intro u v q hau huv hw
    let m : ℕ := Nat.floor (u-a)
    have hm0 : (m : ℝ) ≤ u-a := Nat.floor_le (sub_nonneg.mpr hau)
    have hm1 : u-a < (m : ℝ)+1 := Nat.lt_floor_add_one (u-a)
    have hcover : actualFixedWidthLogWindow c a R u v ⊆
      actualFixedWidthLogWindow c a R (a+(m : ℝ)) (a+((m+(q+1) : ℕ) : ℝ)) := by
      intro x hx
      refine ⟨hx.1, ?_, ?_⟩
      · exact (Real.exp_le_exp.mpr (by linarith)).trans_lt hx.2.1
      · apply hx.2.2.trans_le (Real.exp_le_exp.mpr ?_)
        push_cast
        linarith
    calc
      μ (actualFixedWidthLogWindow c a R u v) ≤
          μ (⋃ i : Fin (q+1), actualClippedUnitLogShell c a R (m+i.val)) :=
        measure_mono (hcover.trans (actual_window_is_covered_by_fixed_width_bins c a R m (q+1)))
      _ ≤ ∑' i : Fin (q+1), μ (actualClippedUnitLogShell c a R (m+i.val)) :=
        measure_iUnion_le _
      _ ≤ ((q+1 : ℕ) : ℝ≥0∞) * M := by
        rw [tsum_fintype]
        calc
          _ ≤ ∑ _i : Fin (q+1), M := Finset.sum_le_sum (fun i _ => hAll (m+i.val))
          _ = _ := by simp [nsmul_eq_mul]


def ExpectedActualCompleteUnitLogShellsSupplyNativeGoodTrace : Prop :=
  ∀ (c : E4) (a R : ℝ) (K : ℕ) (ρ : E4 → ℝ≥0∞) (M : ℝ≥0∞)
    (C : ℝ≥0) (trace : ℝ × S3 → ℝ≥0∞),
    (∀ j : Fin (K-1), Real.exp (a + (j.val : ℝ) + 1) < R) →
    (∀ j : ℕ, ((volume : Measure E4).withDensity ρ)
      (actualClippedUnitLogShell c a R j) ≤ M) →
    M ≠ ⊤ → Measurable ρ → Measurable trace →
    (∀ (s : ℝ) (p : S3), trace (s,p) ≤
      (C : ℝ≥0∞) * ENNReal.ofReal ((Real.exp s)^4) *
        ρ (c + Real.exp s • (p : E4))) →
    let slice := fun s : ℝ => ∫⁻ p : S3, trace (s,p) ∂sphereSurfaceMeasure
    Measurable slice ∧
    (∀ j : Fin (K-1),
      (∫⁻ s in Ioo (a + (j.val : ℝ)) (a + (j.val : ℝ)+1), slice s) ≤ (C : ℝ≥0∞) * M) ∧
    ∃ t : Fin (K-1) → ℝ,
      (∀ j, t j ∈ Ioo (a + (j.val : ℝ)) (a + (j.val : ℝ)+1)) ∧
      StrictMono t ∧ (∀ j, slice (t j) ≤ (C : ℝ≥0∞) * M) ∧
      (∀ i j, j.val = i.val + 1 →
        1 < Real.exp (t j) / Real.exp (t i) ∧ Real.exp (t j) / Real.exp (t i) < Real.exp 2)

theorem the_same_complete_unit_log_shells_supply_their_actual_good_native_traces :
    ExpectedActualCompleteUnitLogShellsSupplyNativeGoodTrace := by
  intro c a R K ρ M C trace hEnd hShell hM hρ hTrace hPointwise
  have hNative := the_same_native_log_annuli_supply_their_actual_good_spheres c ρ hρ
  have hAnn (j : Fin (K-1)) :
      (∫⁻ x in {x : E4 | ‖x-c‖ ∈ Ioo (Real.exp (a + (j.val : ℝ)))
          (Real.exp (a + (j.val : ℝ)+1))}, ρ x) ≤ (M.toNNReal : ℝ≥0∞) := by
    let U := {x : E4 | ‖x-c‖ ∈ Ioo (Real.exp (a + (j.val : ℝ)))
          (Real.exp (a + (j.val : ℝ)+1))}
    have hU : MeasurableSet U := (continuous_id.sub continuous_const).norm.measurable measurableSet_Ioo
    have hsub : U ⊆ actualClippedUnitLogShell c a R j.val := by
      intro x hx
      change ‖x-c‖ ∈ Ioo _ _ at hx
      rw [← dist_eq_norm] at hx
      exact ⟨hx.1,hx.2.le,hx.2.trans (hEnd j)⟩
    rw [ENNReal.coe_toNNReal hM]
    change (∫⁻ x in U, ρ x) ≤ M
    rw [← withDensity_apply _ hU]
    exact (measure_mono hsub).trans (hShell j.val)
  simpa only [ENNReal.coe_toNNReal hM] using
    hNative.2.2 a (K-1) M.toNNReal C trace hTrace hPointwise hAnn

end KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative.ShellSupport


open Set Filter MeasureTheory Function
open scoped Classical ENNReal NNReal Topology BigOperators
open KnotHolonomy.Unknotting.KnotType (S3)
open KnotHolonomy.Dots.Development.SphereIntegration (sphereSurfaceMeasure)

namespace KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative.PhysicalSupport
local notation "E4" => KnotHolonomy.Dots.Development.SphereIntegration.E4
open KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative.ShellSupport
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualAffineDensityIdentity.DensitySupport
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.JointSupport
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 7000000

def actualNormalizedUnitLogCell : Set E4 := {y | ‖y‖ ∈ Ioc 1 (Real.exp 1)}

private theorem actualNormalizedUnitLogCell_measurable : MeasurableSet actualNormalizedUnitLogCell :=
  continuous_norm.measurable measurableSet_Ioc

private theorem actualStageLogAffine_radius (c : E4) (s : ℝ) (hs : 0 < s) (p : E4) :
    dist (c + s • p) c = s * ‖p‖ := by
  rw [dist_eq_norm,show c + s • p - c = s • p by abel,norm_smul,Real.norm_eq_abs,abs_of_pos hs]

private theorem actual_positive_affine_unit_log_cell_image (c : E4) (s : ℝ) (hs : 0 < s) :
    (fun p : E4 => c+s • p) '' actualNormalizedUnitLogCell =
      {x | s < dist x c ∧ dist x c ≤ Real.exp 1 * s} := by
  let T := actualNativeMatchingAffine c s hs
  have hEquiv (p : E4) : p ∈ actualNormalizedUnitLogCell ↔
      s < dist (c+s • p) c ∧ dist (c+s • p) c ≤ Real.exp 1 * s := by
    change (1 < ‖p‖ ∧ ‖p‖ ≤ Real.exp 1) ↔ _
    have hL : s < s * ‖p‖ ↔ 1 < ‖p‖ := by
      constructor
      · intro h
        by_contra! hn
        exact (not_le_of_gt h) (by
          simpa only [mul_one] using (mul_le_mul_of_nonneg_left hn hs.le))
      · intro h
        simpa only [mul_one] using (mul_lt_mul_of_pos_left h hs)
    have hU : s * ‖p‖ ≤ s * Real.exp 1 ↔ ‖p‖ ≤ Real.exp 1 := by
      constructor
      · intro h
        by_contra! hn
        exact (not_lt_of_ge h) (mul_lt_mul_of_pos_left hn hs)
      · intro h
        exact mul_le_mul_of_nonneg_left h hs.le
    rw [actualStageLogAffine_radius c s hs,mul_comm (Real.exp 1) s,hL,hU]
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact (hEquiv p).mp hp
  · intro hx
    have hEq : c+s • T.symm x = x := T.apply_symm_apply x
    exact ⟨T.symm x,(hEquiv _).2 (by rw [hEq]; exact hx),hEq⟩

theorem the_same_positive_clipped_native_log_cell_is_bounded_by_its_raw_normalized_energy
    (c : E4) (a R : ℝ) (k : ℕ) (raw q : E4 → ℝ) (U : Set E4)
    (m : FiniteMeasure E4)
    (hq : Integrable q (volume : Measure E4)) (hp : ∀ x, 0 ≤ q x)
    (hm : (m : Measure E4) = (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (q x)))
    (hRaw : EqOn q raw U) (hU : Metric.ball c (Real.exp 1 * R) ⊆ U)
    (hsR : Real.exp (a + (k : ℝ)) < R) :
    let s := Real.exp (a + (k : ℝ))
    let Q := actualNormalizedUnitLogCell
    (m : Measure E4) (actualClippedUnitLogShell c a R k) ≤
      ENNReal.ofReal (∫ y in Q, s^4 * raw (c+s • y)) := by
  intro s Q
  have hs : 0 < s := Real.exp_pos _
  let V := (fun p : E4 => c+s • p) '' Q
  have hV : V = {x | s < dist x c ∧ dist x c ≤ Real.exp 1 * s} :=
    actual_positive_affine_unit_log_cell_image c s hs
  have hVm : MeasurableSet V := by
    rw [hV]
    exact (continuous_id.dist continuous_const).measurable
      (measurableSet_Ioi.inter measurableSet_Iic)
  have hShellV : actualClippedUnitLogShell c a R k ⊆ V := by
    rw [hV]
    intro x hx
    exact ⟨hx.1, hx.2.1.trans_eq (by
      change Real.exp (a+(k : ℝ)+1) = Real.exp 1 * Real.exp (a+(k : ℝ))
      rw [Real.exp_add,mul_comm])⟩
  have hVU : V ⊆ U := by
    intro x hx
    apply hU
    rw [hV] at hx
    exact Metric.mem_ball.mpr (hx.2.trans_lt (mul_lt_mul_of_pos_left hsR (Real.exp_pos 1)))
  have hVmass : (m : Measure E4) V = ENNReal.ofReal (∫ y in V, q y) := by
    change (m : Measure E4) = (nativeFiniteDensity q hq (Eventually.of_forall hp) : Measure E4) at hm
    rw [hm,nativeFiniteDensity_measure q hq (Eventually.of_forall hp) V hVm]
  have hEq : (∫ y in Q, s^4*q (c+s • y)) = ∫ y in Q, s^4*raw (c+s • y) := by
    exact setIntegral_congr_fun actualNormalizedUnitLogCell_measurable
      (fun y hy => congrArg (s^4 * ·) (hRaw (hVU ⟨y,hy,rfl⟩)))
  calc
    _ ≤ (m : Measure E4) V := measure_mono hShellV
    _ = ENNReal.ofReal (∫ y in V, q y) := hVmass
    _ = ENNReal.ofReal (∫ y in Q, s^4*q (c+s • y)) :=
      congrArg ENNReal.ofReal (actual_closed_native_rank_four_affine_volume_identity
        c s hs Q actualNormalizedUnitLogCell_measurable q)
    _ = _ := congrArg ENNReal.ofReal hEq

private theorem selected_positive_indices (P : ℕ → Prop) (h : ∃ᶠ j in atTop, P j) :
    ∃ sel : ℕ → ℕ, StrictMono sel ∧ ∀ j, P (sel j) := by
  have hex (i : ℕ) : ∃ j, i ≤ j ∧ P j := by
    by_contra! hn
    exact h (eventually_atTop.2 ⟨i,hn⟩)
  choose f hf hP using hex
  let sel : ℕ → ℕ := Nat.rec (f 0) (fun _ old => f (old+1))
  have hNext (j : ℕ) : sel (j+1) = f (sel j+1) := rfl
  refine ⟨sel,strictMono_nat_of_lt_succ ?_,?_⟩
  · intro j
    rw [hNext]
    exact (Nat.lt_succ_self _).trans_le (hf _)
  · intro j
    cases j with
    | zero => exact hP 0
    | succ j => rw [hNext]; exact hP _

private theorem actual_selected_log_indices_bounded_or_escape (k : ℕ → ℕ) :
    ∃ sel : ℕ → ℕ, StrictMono sel ∧
      ((∃ K : ℕ, ∀ j, k (sel j) ≤ K) ∨ Tendsto (k ∘ sel) atTop atTop) := by
  by_cases hh : Tendsto k atTop atTop
  · exact ⟨id,strictMono_id,Or.inr hh⟩
  · have hex : ∃ K : ℕ, ∃ᶠ j in atTop, k j ≤ K := by
      by_contra! hn
      apply hh
      refine tendsto_atTop.2 (fun K => ?_)
      exact (hn K).mono (fun _ h => h.le)
    obtain ⟨K,hK⟩ := hex
    obtain ⟨sel,hs,h⟩ := selected_positive_indices (fun j => k j ≤ K) hK
    exact ⟨sel,hs,Or.inl ⟨K,h⟩⟩

private theorem nonzero_frequent_max_mass_of_not_tendsto_zero (m : ℕ → ℝ≥0∞)
    (h : ¬ Tendsto (fun j => (m j).toReal) atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ j in atTop, ε ≤ (m j).toReal := by
  by_contra hn
  apply h
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  have hN : ¬ ∃ᶠ j in atTop, ε ≤ (m j).toReal := fun hh => hn ⟨ε,hε,hh⟩
  filter_upwards [not_frequently.1 hN] with j hj
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg] using lt_of_not_ge hj

def ActualRawLargeUnitLogShellBranch (raw : ℕ → E4 → ℝ) (m : ℕ → FiniteMeasure E4)
    (c : ℕ → E4) (r R : ℕ → ℝ) (K : ℕ → ℕ) : Prop :=
  ∃ (sel k : ℕ → ℕ) (ε : ℝ),
    let s := fun j => Real.exp (Real.log (r (sel j)) + (k j : ℝ))
    StrictMono sel ∧ 0 < ε ∧ (∀ j, k j < K (sel j)) ∧
    (∀ j, r (sel j) ≤ s j ∧ s j < R (sel j)) ∧ Tendsto s atTop (𝓝 0) ∧
    (∀ j, s j / r (sel j) = Real.exp (k j : ℝ)) ∧
    (∀ j, ENNReal.ofReal ε < (m (sel j) : Measure E4)
      (actualClippedUnitLogShell (c (sel j)) (Real.log (r (sel j))) (R (sel j)) (k j))) ∧
    (∀ j, ENNReal.ofReal ε <
      ENNReal.ofReal (∫ y in actualNormalizedUnitLogCell, (s j)^4 *
        raw (sel j) (c (sel j) + s j • y))) ∧
    ((∃ L : ℕ, ∀ j, s j / r (sel j) ≤ Real.exp (L : ℝ)) ∨
      Tendsto (fun j => s j / r (sel j)) atTop atTop)

def ActualUniformSmallFixedWidthLogShellBranch (m : ℕ → FiniteMeasure E4)
    (c : ℕ → E4) (r R : ℕ → ℝ) (M : ℕ → ℝ≥0∞) : Prop :=
  Tendsto (fun j => (M j).toReal) atTop (𝓝 0) ∧
  ∀ (q : ℕ) (u v : ℕ → ℝ),
    (∀ j, Real.log (r j) ≤ u j ∧ u j < v j ∧ v j-u j ≤ (q : ℝ)) →
    Tendsto (fun j => ((m j : Measure E4)
      (actualFixedWidthLogWindow (c j) (Real.log (r j)) (R j) (u j) (v j))).toReal)
      atTop (𝓝 0)

def ActualRawPhysicalLogShellDecision (U : Set E4) (raw cutoff : ℕ → E4 → ℝ)
    (m : ℕ → FiniteMeasure E4) (c : ℕ → E4) (r R : ℕ → ℝ) : Prop :=
  ∃ (K : ℕ → ℕ) (ρ : ℕ → E4 → ℝ≥0∞),
    let a := fun j => Real.log (r j)
    let M := fun j => ⨆ i : Fin (K j),
      (m j : Measure E4) (actualClippedUnitLogShell (c j) (a j) (R j) i.val)
    (∀ j, Measurable (ρ j) ∧ (ρ j =ᵐ[(volume : Measure E4)] fun x => ENNReal.ofReal (cutoff j x)) ∧
      (m j : Measure E4) = (volume : Measure E4).withDensity (ρ j)) ∧
    Tendsto K atTop atTop ∧
    (∀ j, 0 < K j ∧ Real.exp (a j+((K j-1 : ℕ) : ℝ)) < R j ∧
      R j ≤ Real.exp (a j+(K j : ℝ)) ∧ M j ≠ ⊤) ∧
    (∀ j, Pairwise (Disjoint on (actualClippedUnitLogShell (c j) (a j) (R j))) ∧
      Metric.ball (c j) (R j) \ Metric.closedBall (c j) (r j) =
        ⋃ i : Fin (K j), actualClippedUnitLogShell (c j) (a j) (R j) i.val ∧
      (m j : Measure E4) (Metric.ball (c j) (R j) \ Metric.closedBall (c j) (r j)) =
        ∑ i : Fin (K j), (m j : Measure E4)
          (actualClippedUnitLogShell (c j) (a j) (R j) i.val) ∧
      (∀ i : ℕ, actualClippedUnitLogShell (c j) (a j) (R j) i ⊆ U ∧ (m j : Measure E4) (actualClippedUnitLogShell (c j) (a j) (R j) i) =
        ENNReal.ofReal (∫ x in actualClippedUnitLogShell (c j) (a j) (R j) i, raw j x))) ∧
    (∀ (j : ℕ) (C : ℝ≥0) (trace : ℝ × S3 → ℝ≥0∞),
      Measurable trace →
      (∀ (s : ℝ) (p : S3), trace (s,p) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal ((Real.exp s)^4) *
          ρ j (c j + Real.exp s • (p : E4))) →
      let slice := fun s : ℝ => ∫⁻ p : S3, trace (s,p) ∂sphereSurfaceMeasure
      ∃ t : Fin (K j-1) → ℝ,
        (∀ i, t i ∈ Ioo (a j+(i.val : ℝ)) (a j+(i.val : ℝ)+1)) ∧
        StrictMono t ∧ (∀ i, slice (t i) ≤ (C : ℝ≥0∞) * M j) ∧
        (∀ i k, k.val = i.val+1 →
          1 < Real.exp (t k) / Real.exp (t i) ∧ Real.exp (t k) / Real.exp (t i) < Real.exp 2)) ∧
    (ActualUniformSmallFixedWidthLogShellBranch m c r R M ∨ ActualRawLargeUnitLogShellBranch raw m c r R K)

theorem the_original_raw_cutoff_has_its_actual_physical_log_shell_decision
    (U : Set E4) (raw cutoff : ℕ → E4 → ℝ) (m : ℕ → FiniteMeasure E4)
    (c : ℕ → E4) (r R : ℕ → ℝ)
    (hI : ∀ j, Integrable (cutoff j) (volume : Measure E4))
    (hP : ∀ j x, 0 ≤ cutoff j x)
    (hDen : ∀ j, (m j : Measure E4) = (volume : Measure E4).withDensity
      (fun x => ENNReal.ofReal (cutoff j x)))
    (hRaw : ∀ j, EqOn (cutoff j) (raw j) U)
    (hRadi : ∀ j, 0 < r j ∧ r j < R j ∧ Metric.ball (c j) (Real.exp 1 * R j) ⊆ U)
    (hRZ : Tendsto R atTop (𝓝 0)) (hDrift : Tendsto (fun j => r j / R j) atTop (𝓝 0)) :
    ActualRawPhysicalLogShellDecision U raw cutoff m c r R := by
  classical
  let a := fun j => Real.log (r j)
  have hExp (j) : Real.exp (a j) = r j := Real.exp_log (hRadi j).1
  have hK j := the_actual_physical_core_residual_has_its_finite_clipped_unit_log_shells
    (c j) (a j) (R j) (m j : Measure E4) ((hExp j).trans_lt (hRadi j).2.1)
  choose K hK0 hKL hKU hMeas hDJ hCover hSum hMle hVal hPos hComplete hWindow using hK
  let M := fun j => ⨆ i : Fin (K j), (m j : Measure E4)
    (actualClippedUnitLogShell (c j) (a j) (R j) i.val)
  have hFin (j) : M j ≠ ⊤ := ne_of_lt ((hMle j).trans_lt (measure_lt_top _ _))
  have hAEM (j) : AEMeasurable (fun x => ENNReal.ofReal (cutoff j x)) (volume : Measure E4) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hI j).aemeasurable
  let ρ := fun j => (hAEM j).mk (fun x => ENNReal.ofReal (cutoff j x))
  have hρ (j) : Measurable (ρ j) := (hAEM j).measurable_mk
  have hρa (j) : ρ j =ᵐ[(volume : Measure E4)] fun x => ENNReal.ofReal (cutoff j x) :=
    (hAEM j).ae_eq_mk.symm
  have hρm (j) : (m j : Measure E4) = (volume : Measure E4).withDensity (ρ j) :=
    (hDen j).trans (withDensity_congr_ae (hρa j).symm)
  have hRing (j) : actualLogCoreRing (c j) (a j) (R j) =
      Metric.ball (c j) (R j) \ Metric.closedBall (c j) (r j) := by
    ext x
    simp only [actualLogCoreRing,mem_setOf_eq,hExp,Set.mem_diff,Metric.mem_ball,
      Metric.mem_closedBall,not_le,and_comm]
  have hKInf : Tendsto K atTop atTop := by
    refine tendsto_atTop.2 (fun N => ?_)
    filter_upwards [hDrift.eventually_lt_const (Real.exp_pos (-(N : ℝ)))] with j hj
    by_contra! hbad
    have hR : 0 < R j := (hRadi j).1.trans (hRadi j).2.1
    have hExpM : Real.exp (K j : ℝ) ≤ Real.exp (N : ℝ) :=
      Real.exp_monotone (Nat.cast_le.mpr hbad.le)
    have hBound : R j ≤ r j * Real.exp (N : ℝ) := by
      have hk := hKU j
      rw [Real.exp_add,hExp] at hk
      exact hk.trans (mul_le_mul_of_nonneg_left hExpM (hRadi j).1.le)
    apply not_lt_of_ge _ hj
    apply (le_div_iff₀ hR).2
    rw [Real.exp_neg,inv_mul_eq_div]
    exact (div_le_iff₀ (Real.exp_pos _)).2 hBound
  refine ⟨K,ρ,fun j => ⟨hρ j,hρa j,hρm j⟩,hKInf,
    fun j => ⟨hK0 j,hKL j,hKU j,hFin j⟩,?_,?_,?_⟩
  · intro j
    refine ⟨hDJ j, (hRing j).symm.trans (hCover j), ?_,?_⟩
    · rw [← hRing j]
      exact hSum j
    · intro i
      let W := actualClippedUnitLogShell (c j) (a j) (R j) i
      have hW : MeasurableSet W := hMeas j i
      have hWU : W ⊆ U := by
        intro x hx
        apply (hRadi j).2.2
        have hR : 0 < R j := (hRadi j).1.trans (hRadi j).2.1
        have h : R j ≤ Real.exp 1 * R j := by
          have := Real.exp_monotone (show (0 : ℝ) ≤ 1 from zero_le_one)
          rw [Real.exp_zero] at this
          nlinarith
        exact Metric.mem_ball.mpr ((show dist x (c j) < R j from hx.2.2).trans_le h)
      have hm : (m j : Measure E4) = (nativeFiniteDensity (cutoff j) (hI j)
        (Eventually.of_forall (hP j)) : Measure E4) := hDen j
      refine ⟨hWU,?_⟩
      change (m j : Measure E4) W = ENNReal.ofReal (∫ x in W, raw j x)
      rw [hm,nativeFiniteDensity_measure (cutoff j) (hI j) (Eventually.of_forall (hP j)) W hW,
        setIntegral_congr_fun hW (fun x hx => hRaw j (hWU hx))]
  · intro j C trace hT hTp
    have hE (i : Fin (K j-1)) : Real.exp (a j+(i.val : ℝ)+1) < R j := by
      have hil : i.val+1 ≤ K j-1 := by have := i.isLt; omega
      have hcast : (i.val : ℝ)+1 ≤ ((K j-1 : ℕ) : ℝ) := by exact_mod_cast hil
      exact (Real.exp_le_exp.mpr (by linarith)).trans_lt (hKL j)
    have hTrace := the_same_complete_unit_log_shells_supply_their_actual_good_native_traces
      (c j) (a j) (R j) (K j) (ρ j) (M j) C trace hE
      (fun i => by rw [← hρm j]; exact hVal j i) (hFin j) (hρ j) hT hTp
    exact hTrace.2.2
  · by_cases hz : Tendsto (fun j => (M j).toReal) atTop (𝓝 0)
    · left
      refine ⟨hz,?_⟩
      intro q u v huv
      have hConst : Tendsto (fun _ : ℕ => ((q+1 : ℕ) : ℝ)) atTop (𝓝 ((q+1 : ℕ) : ℝ)) := tendsto_const_nhds
      have hbound := hConst.mul hz
      rw [mul_zero] at hbound
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
        (fun _ => ENNReal.toReal_nonneg) (fun j => ?_)
      have hh := hWindow j (u j) (v j) q (huv j).1 (huv j).2.1 (huv j).2.2
      have h : ((q+1 : ℕ) : ℝ≥0∞) * M j ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top (q+1)) (hFin j)
      simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast] using (ENNReal.toReal_mono h hh)
    · right
      obtain ⟨ε,hε,hMany⟩ := nonzero_frequent_max_mass_of_not_tendsto_zero M hz
      obtain ⟨j,hj,hE⟩ := selected_positive_indices (fun n => ε ≤ (M n).toReal) hMany
      have hδ (n) : ENNReal.ofReal (ε/2) < M (j n) := by
        rw [← ENNReal.ofReal_toReal (hFin (j n))]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hE n])).2 (by linarith [hE n])
      choose i hi using (fun n => hPos (j n) _ (hδ n))
      let k := fun n => (i n).val
      obtain ⟨τ,hτ,hB⟩ := actual_selected_log_indices_bounded_or_escape k
      let sel := j ∘ τ
      let kk := k ∘ τ
      let s := fun n => Real.exp (a (sel n)+(kk n : ℝ))
      have hrLo (n) : r (sel n) ≤ s n := by
        rw [← hExp (sel n)]
        exact Real.exp_monotone (le_add_of_nonneg_right (Nat.cast_nonneg _))
      have hrHi (n) : s n < R (sel n) := by
        have hil : kk n ≤ K (sel n)-1 := by have := (i (τ n)).isLt; simpa [sel,kk,k] using Nat.le_pred_of_lt this
        have hcast : (kk n : ℝ) ≤ ((K (sel n)-1 : ℕ) : ℝ) := Nat.cast_le.mpr hil
        exact (Real.exp_monotone (by linarith)).trans_lt (hKL (sel n))
      have hRatio (n) : s n / r (sel n) = Real.exp (kk n : ℝ) := by
        dsimp only [s]
        rw [Real.exp_add,hExp]
        exact mul_div_cancel_left₀ _ (hRadi _).1.ne'
      have hZero : Tendsto s atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (hRZ.comp (hj.comp hτ).tendsto_atTop) (fun _ => (Real.exp_pos _).le) (fun n => (hrHi n).le)
      refine ⟨sel,kk,ε/2,hj.comp hτ,half_pos hε,fun n => (i (τ n)).isLt,
        fun n => ⟨hrLo n,hrHi n⟩,hZero,hRatio,fun n => hi (τ n),?_,?_⟩
      · intro n
        exact (hi (τ n)).trans_le
          (the_same_positive_clipped_native_log_cell_is_bounded_by_its_raw_normalized_energy
            (c (sel n)) (a (sel n)) (R (sel n)) (kk n) (raw (sel n)) (cutoff (sel n))
            U (m (sel n)) (hI (sel n)) (hP (sel n)) (hDen (sel n)) (hRaw (sel n))
            (hRadi (sel n)).2.2 (hrHi n))
      · rcases hB with ⟨L,hL⟩ | hAt
        · exact Or.inl ⟨L,fun n => (hRatio n).trans_le
            (Real.exp_monotone (Nat.cast_le.mpr (hL n)))⟩
        · right
          have hh := Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop : Tendsto
            (fun k : ℕ => (k : ℝ)) atTop atTop).comp hAt)
          exact hh.congr (fun n => (hRatio n).symm)

end KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative.PhysicalSupport



namespace KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative
open Set Filter MeasureTheory Function Topology
open scoped ENNReal NNReal Classical
open KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry (E4)
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeCoreHasItsActualUnrescaledDefectMeasure.WeakSupport
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeCoreHasItsActualUnrescaledDefectMeasure.PlateauSupport
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.JointSupport
open AlignmentSupport PhysicalSupport ShellSupport

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 8000

def ActualSameReturnedWeakDefectLogShells (x₀ : E4) (U : Set E4)
    (raw cutoff : ℕ → E4 → ℝ) (m : ℕ → FiniteMeasure E4) (μ η : FiniteMeasure E4)
    (c : ℕ → E4) (r ρ : ℕ → ℝ) : Prop :=
  ∃ (offset : ℕ) (σ : ℕ → ℕ),
    let R := fun j => ρ (j+offset)
    let V := fun j => Metric.ball x₀ (R j)
    let W := fun j => Metric.ball (c (σ j)) (R j)
    let C := fun j => Metric.closedBall (c (σ j)) (r (σ j))
    StrictMono σ ∧ StrictAnti R ∧ Tendsto R atTop (𝓝 0) ∧
    (∀ j, 0 < r (σ j) ∧ r (σ j) < R j ∧ C j ⊆ W j ∧
      V j ⊆ U ∧ (μ : Measure E4) (frontier (V j)) = 0 ∧
      Metric.ball (c (σ j)) (Real.exp 1 * R j) ⊆ U) ∧
    Tendsto (c ∘ σ) atTop (𝓝 x₀) ∧
    Tendsto (fun j => dist (c (σ j)) x₀ / R j) atTop (𝓝 0) ∧
    Tendsto (fun j => r (σ j) / R j) atTop (𝓝 0) ∧
    Tendsto (fun j => ∫ x in V j \ C j, raw (σ j) x) atTop (𝓝 (((η : Measure E4) {x₀}).toReal)) ∧
    Tendsto (fun j => ∫ x in W j \ C j, raw (σ j) x) atTop (𝓝 (((η : Measure E4) {x₀}).toReal)) ∧
    ActualRawPhysicalLogShellDecision U (raw ∘ σ) (cutoff ∘ σ) (m ∘ σ) (c ∘ σ) (r ∘ σ) R

theorem the_same_returned_weak_defect_has_its_actual_fixed_and_moved_raw_log_shells
    (x₀ : E4) (U : Set E4) (raw q : ℕ → E4 → ℝ) (m : ℕ → FiniteMeasure E4) (μ η : FiniteMeasure E4)
    (c : ℕ → E4) (r ρ : ℕ → ℝ)
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hηle : (η : Measure E4) ≤ (μ : Measure E4))
    (hI : ∀ j, Integrable (q j) (volume : Measure E4)) (hP : ∀ j x, 0 ≤ q j x)
    (hDen : ∀ j, (m j : Measure E4) = (volume : Measure E4).withDensity
      (fun x => ENNReal.ofReal (q j x)))
    (hRaw : ∀ j, EqOn (q j) (raw j) U)
    (hRP : ∀ j, 0 < r j) (hCZ : Tendsto c atTop (𝓝 x₀)) (hRZ : Tendsto r atTop (𝓝 0))
    (hAnti : StrictAnti ρ) (hpos : ∀ j, 0 < ρ j) (hZ : Tendsto ρ atTop (𝓝 0))
    (hNull : ∀ j, (μ : Measure E4) (frontier (Metric.ball x₀ (ρ j))) = 0)
    (hW : Tendsto (fun j => actualPhysicalRestrict (m j) (Metric.closedBall (c j) (r j))ᶜ)
      atTop (𝓝 η)) :
    ActualSameReturnedWeakDefectLogShells x₀ U raw q m μ η c r ρ := by
  classical
  obtain ⟨offset,σ,hσ,hAntiR,hZr,hSel,hDist,hSmall,hF,hM⟩ :=
    the_same_actual_physical_residual_aligns_its_moving_center_at_null_radii
      x₀ U m μ η c r ρ hU hx₀ hηle hRP hCZ hRZ hAnti hpos hZ hNull hW
  let R := fun j => ρ (j+offset)
  have hExp : (1 : ℝ) ≤ Real.exp 1 := by
    simpa only [Real.exp_zero] using (Real.exp_monotone (show (0 : ℝ) ≤ 1 from zero_le_one))
  have hMIn (j) : Metric.ball (c (σ j)) (R j) ⊆ U := by
    have hr : 0 ≤ R j := (hpos _).le
    have hR : R j ≤ Real.exp 1 * R j := by nlinarith
    exact (Metric.ball_subset_ball hR).trans (hSel j).2.2.2.2
  have hInt (j : ℕ) (V : Set E4) (hV : MeasurableSet V) (hVU : V ⊆ U) :
      ((actualPhysicalRestrict (m (σ j)) (Metric.closedBall (c (σ j)) (r (σ j)))ᶜ :
        FiniteMeasure E4) : Measure E4) V =
      ENNReal.ofReal (∫ x in V \ Metric.closedBall (c (σ j)) (r (σ j)), raw (σ j) x) := by
    let C := Metric.closedBall (c (σ j)) (r (σ j))
    have hEq : (∫ x in V \ C, q (σ j) x) = ∫ x in V \ C, raw (σ j) x :=
      setIntegral_congr_fun (hV.diff Metric.isClosed_closedBall.measurableSet) (fun x hx => hRaw _ (hVU hx.1))
    have hm :(m (σ j) : Measure E4) =
      (nativeFiniteDensity (q (σ j)) (hI (σ j)) (Eventually.of_forall (hP (σ j))) : Measure E4) := hDen (σ j)
    change ((m (σ j) : Measure E4).restrict Cᶜ) V = _
    rw [Measure.restrict_apply hV,hm,← hEq]
    exact nativeFiniteDensity_measure _ _ _ _ (hV.diff Metric.isClosed_closedBall.measurableSet)
  have hIntR (j : ℕ) (V : Set E4) (hV : MeasurableSet V) (hVU : V ⊆ U) :
      (((actualPhysicalRestrict (m (σ j)) (Metric.closedBall (c (σ j)) (r (σ j)))ᶜ :
        FiniteMeasure E4) : Measure E4) V).toReal =
      ∫ x in V \ Metric.closedBall (c (σ j)) (r (σ j)), raw (σ j) x := by
    have hnon : 0 ≤ ∫ x in V \ Metric.closedBall (c (σ j)) (r (σ j)), raw (σ j) x := by
      apply setIntegral_nonneg (hV.diff Metric.isClosed_closedBall.measurableSet)
      intro x hx
      rw [← hRaw _ (hVU hx.1)]
      exact hP _ _
    exact (congrArg ENNReal.toReal (hInt j V hV hVU)).trans (ENNReal.toReal_ofReal hnon)
  refine ⟨offset,σ,hσ,hAntiR,hZr,?_,hCZ.comp hσ.tendsto_atTop,hDist,hSmall,?_,?_,?_⟩
  · intro j
    rcases hSel j with ⟨h0,h1,h2,h3,h4⟩
    exact ⟨h0,h1,h2,h3,hNull _,h4⟩
  · exact hF.congr (fun j => hIntR j _ Metric.isOpen_ball.measurableSet (hSel j).2.2.2.1)
  · exact hM.congr (fun j => hIntR j _ Metric.isOpen_ball.measurableSet (hMIn j))
  · exact the_original_raw_cutoff_has_its_actual_physical_log_shell_decision U
      (raw ∘ σ) (q ∘ σ) (m ∘ σ) (c ∘ σ) (r ∘ σ) R
      (fun j => hI (σ j)) (fun j => hP (σ j)) (fun j => hDen (σ j)) (fun j => hRaw (σ j))
      (fun j => ⟨(hSel j).1,(hSel j).2.1,(hSel j).2.2.2.2⟩) hZr hSmall
end KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative


namespace KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeCoreHasItsActualUnrescaledDefectMeasure
open AlignmentSupport PhysicalSupport ShellSupport
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeCoreAndEscapeHaveTheirActualRoundMass
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeCoreHasItsActualUnrescaledDefectMeasure.WeakSupport
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeCoreHasItsActualUnrescaledDefectMeasure.PlateauSupport
universe v
open _root_.KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity the_actual_native_curvature_cutoff_keeps_its_own_energy)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalNativeDeckEquivarianceCarriesItsActualOrbitMass
  (the_same_actual_native_weak_deck_source_keeps_every_physical_image_mass)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions (DeckGroup)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalSelectedWindowDeckOrbitsHaveTheirActualPhysicalSectorMass (NativeAction originalDeckRows originalStrictSector)
open _root_.KnotHolonomy.ProofExecution20261113.OriginalMaximalNativeCyclicAtlasHasItsActualFullLiftEnergy.TransportSupport
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPuncturedNativeAtlasesAttainTheirActualSharpMaximum
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPuncturedNativeAtlasesAttainTheirActualSharpMaximum.PunctureSupport
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPuncturedMaximalDeckAtlasEventuallyCapturesItsActualCandidates
open _root_.KnotHolonomy.ProofExecution20261113.OriginalPuncturedMaximalDeckAtlasEventuallyCapturesItsActualCandidates.CaptureSupport
open _root_.KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualAffineDensityIdentity.DensitySupport
open private spatialRotationIso finiteDeckCircle from
  KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions

open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualAffineDensityIdentity
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.CapturedSupport

open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.JointSupport
open KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry (S4 chartZero)
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualAffineDensityIdentity.DensitySupport
open KnotHolonomy.ProofExecution20261113.OriginalCapturedNativeOrbitLimitsHaveTheirActualFiniteAtomicDefects.CapturedSupport



def ActualNestedSameNativeRawAnnulusExteriorAndLogShells
    (x₀ : E4) (U : Set E4) (raw q : ℕ → E4 → ℝ) (m : ℕ → FiniteMeasure E4) (center : ℕ → E4) (radius : ℕ → ℝ)
    (μ η : FiniteMeasure E4) : Prop :=
  let C := fun j => Metric.closedBall (center j) (radius j)
  ∃ (r : ℕ → ℝ) (sel : ℕ → ℕ),
    let V := fun j => Metric.ball x₀ (r j)
    StrictAnti r ∧ Tendsto r atTop (𝓝 0) ∧ StrictMono sel ∧
    (∀ j, 0 < r j ∧ V j ⊆ U ∧ (μ : Measure E4) (frontier (V j)) = 0 ∧ C (sel j) ⊆ V j) ∧
    Tendsto (fun j => ∫ x in V j \ C (sel j), raw (sel j) x)
      atTop (𝓝 (((η : Measure E4) {x₀}).toReal)) ∧
    Tendsto (fun j => ∫ x in (V j)ᶜ, q (sel j) x)
      atTop (𝓝 (((η : Measure E4) ({x₀} : Set E4)ᶜ).toReal)) ∧
    ActualSameReturnedWeakDefectLogShells x₀ U raw q m μ η center radius r

def ActualOriginalUnrescaledCutoffWeakDefectWithPhysicalLogShells (K U : Set E4) (x₀ : E4)
    (raw cutoff : ℕ → E4 → ℝ) (center : ℕ → E4) (radius : ℕ → ℝ) (c escape : ℝ) : Prop :=
  let C := fun j => Metric.closedBall (center j) (radius j)
  ∃ (m : ℕ → FiniteMeasure E4) (sel : ℕ → ℕ) (μ η : FiniteMeasure E4),
    let atom := ENNReal.ofReal c • Measure.dirac x₀
    (∀ n, (m n : Measure E4) =
      (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (cutoff n x))) ∧
    StrictMono sel ∧ 0 ≤ c ∧ 0 ≤ escape ∧
    (μ : Measure E4) = (η : Measure E4) + atom ∧
    atom ≤ (μ : Measure E4) ∧ (η : Measure E4) = (μ : Measure E4) - atom ∧
    (μ : Measure E4) Kᶜ = 0 ∧ (η : Measure E4) Kᶜ = 0 ∧
    ((η : Measure E4) univ).toReal = escape ∧ ((μ : Measure E4) univ).toReal = c + escape ∧
    Tendsto (m ∘ sel) atTop (𝓝 μ) ∧
    Tendsto (fun n => actualPhysicalRestrict (m (sel n)) (C (sel n))) atTop
      (𝓝 (actualPhysicalPointAtom x₀ c)) ∧
    Tendsto (fun n => actualPhysicalRestrict (m (sel n)) (C (sel n))ᶜ) atTop (𝓝 η) ∧
    (∀ φ : BoundedContinuousFunction E4 ℝ,
      Tendsto (fun n =>
        ∫ x, φ x ∂(((volume : Measure E4).withDensity
          (fun x => ENNReal.ofReal (raw (sel n) x))).restrict (C (sel n))))
          atTop (𝓝 (c * φ x₀))) ∧
    ActualBoundaryNullNativePlateauReading x₀ U (raw ∘ sel) (cutoff ∘ sel) (C ∘ sel) μ η c ∧
    ActualNestedSameNativeRawAnnulusExteriorAndLogShells x₀ U (raw ∘ sel) (cutoff ∘ sel)
      (m ∘ sel) (center ∘ sel) (radius ∘ sel) μ η

def NativeMatchedCoreAndExteriorRecoveryWithPhysicalLogShells
    (roundEnergy : ℝ) (x₀ : E4) (K U : Set E4)
    (raw cutoff : ℕ → E4 → ℝ)
    (c₀ c₁ : ℕ → E4) (s₀ s₁ : ℕ → ℝ)
    (z : ℕ → E4) (r : ℕ → ℝ) (z₀ : E4) (r₀ : ℝ)
    (m₀ m₁ : ℕ → FiniteMeasure E4) (κ : ℕ → ℕ) (S₀ S₁ : FiniteMeasure S4)
    (L₀ L₁ : FiniteMeasure E4) (P : Finset E4) (ι : ℕ → ℕ) (d : ℕ → ℝ) : Prop :=
  let T := fun n (x : E4) => z n + r n • x
  let T₀ := fun x : E4 => z₀ + r₀ • x
  let ψ₀ := fun n (x : E4) => c₀ n + s₀ n • x
  let ψ₁ := fun n (x : E4) => c₁ n + s₁ n • x
  let atomNew := ∑ p ∈ P, ((L₁ : Measure E4) {p}).toReal
  let atomOld := ∑ p ∈ P, ((L₀ : Measure E4) {T₀ p}).toReal
  let escape := ((S₁ : Measure S4) {omittedRoundPoint}).toReal
  let full := ((S₁ : Measure S4) univ).toReal
  ∃ Tbar : S4 ≃ₜ S4,
    (∀ x, Tbar (chartZero x) = chartZero (T₀ x)) ∧
    Tbar omittedRoundPoint = omittedRoundPoint ∧
    Measure.map Tbar (S₁ : Measure S4) = (S₀ : Measure S4) ∧
    ((S₀ : Measure S4) {omittedRoundPoint} = (S₁ : Measure S4) {omittedRoundPoint}) ∧
    (∀ p, p ∈ P.image T₀ ↔ 0 < (L₀ : Measure E4) {p}) ∧
    atomOld = atomNew ∧
    ((L₀ : Measure E4) univ).toReal = roundEnergy + atomOld ∧
    ((L₁ : Measure E4) univ).toReal = roundEnergy + atomNew ∧
    ((S₀ : Measure S4) univ).toReal = roundEnergy + atomOld + escape ∧
    full = roundEnergy + atomNew + escape ∧
    ∃ (R : ℕ → ℝ) (sel : ℕ → ℕ),
      let a := fun k => κ (ι (sel k))
      let newMask := fun k => Metric.closedBall (0 : E4) (R k)
      let oldMask := fun k => T (a k) '' newMask k
      let radius := fun k => s₁ (a k) * R k
      let phys := fun k => Metric.closedBall (c₁ (a k)) (radius k)
      let atomBase := fun k => ⋃ p ∈ P,
        Metric.closedBall (c₁ (a k) + s₁ (a k) • p) (s₁ (a k) * d (sel k))
      StrictMono R ∧ Tendsto R atTop atTop ∧ StrictMono sel ∧
      (∀ k, 0 < R k ∧ (L₁ : Measure E4) (Metric.sphere (0 : E4) (R k)) = 0 ∧
        (L₀ : Measure E4) (T₀ '' Metric.sphere (0 : E4) (R k)) = 0) ∧
      (∀ k, 0 < radius k ∧ phys k ⊆ U ∧ atomBase k ⊆ phys k) ∧
      Tendsto radius atTop (𝓝 0) ∧ Tendsto (fun k => c₁ (a k)) atTop (𝓝 x₀) ∧
      (∀ k,
        ψ₁ (a k) '' newMask k = phys k ∧ ψ₀ (a k) '' oldMask k = phys k ∧
        ψ₁ (a k) '' (newMask k)ᶜ = (phys k)ᶜ ∧
        ψ₀ (a k) '' (oldMask k)ᶜ = (phys k)ᶜ ∧
        (m₀ (a k) : Measure E4) (oldMask k) = (m₁ (a k) : Measure E4) (newMask k) ∧
        (m₀ (a k) : Measure E4) (oldMask k)ᶜ = (m₁ (a k) : Measure E4) (newMask k)ᶜ ∧
        ((m₁ (a k) : Measure E4) (newMask k)).toReal = ∫ x in phys k, raw (a k) x ∧
        ((m₁ (a k) : Measure E4) (newMask k)ᶜ).toReal = ∫ x in (phys k)ᶜ, cutoff (a k) x) ∧
      Tendsto (fun k => ∫ x in phys k, raw (a k) x) atTop (𝓝 (roundEnergy + atomNew)) ∧
      Tendsto (fun k => ∫ x in (phys k)ᶜ, cutoff (a k) x) atTop (𝓝 escape) ∧
      Tendsto (fun k => ∫ x, cutoff (a k) x) atTop (𝓝 full) ∧
      ActualOriginalUnrescaledCutoffWeakDefectWithPhysicalLogShells K U x₀ (raw ∘ a) (cutoff ∘ a) (c₁ ∘ a) radius
        (roundEnergy + atomNew) escape

def NativeSaturatedAtomOrbitBudgetWithPhysicalLogShells
    (ν V' : ℕ) [NeZero ν] (E : ℝ) (x₀ : E4)
    (G : NativeAction ν) (K U : Set E4) (raw : ℕ → E4 → ℝ)
    (c : Fin V' → ℕ → E4) (s : ℕ → ℝ) (j₀ : Fin V')
    (move : Fin V' → DeckGroup ν) (deck : DeckGroup ν → Fin V' ≃ Fin V')
    (roundEnergy : ℝ) (cutoff : ℕ → E4 → ℝ) (c₀ : ℕ → E4) (s₀ : ℕ → ℝ)
    (z : ℕ → E4) (r : ℕ → ℝ) (z₀ : E4) (r₀ : ℝ)
    (m₀ m₁ : ℕ → FiniteMeasure E4) (κ : ℕ → ℕ) (S₀ S₁ : FiniteMeasure S4)
    (L₀ L₁ : FiniteMeasure E4) : Prop :=
  let T₀ := fun p : E4 => z₀ + r₀ • p
  ∃ P : Finset E4,
    (∀ p : E4, p ∈ P ↔ 0 < (L₁ : Measure E4) {p}) ∧
    (∀ γ : DeckGroup ν, deck γ j₀ = j₀ → G γ '' (P : Set E4) = P) ∧
    (∀ p, p ∈ P → (L₁ : Measure E4) {p} = (L₀ : Measure E4) {T₀ p}) ∧
    ∃ (ι : ℕ → ℕ) (d : ℕ → ℝ),
      let a := κ ∘ ι
      let packet := fun n (j : Fin V') =>
        ⋃ p ∈ P, Metric.closedBall (c j (a n) + s (a n) • G (move j) p) (s (a n) * d n)
      let basePacket := fun n =>
        ⋃ p ∈ P, Metric.closedBall (c j₀ (a n) + s (a n) • p) (s (a n) * d n)
      let Q := fun n => ⋃ γ : DeckGroup ν, G γ '' basePacket n
      let S := originalStrictSector ν G
      let total := ∑ p ∈ P, ((L₁ : Measure E4) {p}).toReal
      let totalOld := ∑ p ∈ P, ((L₀ : Measure E4) {T₀ p}).toReal
      StrictMono ι ∧ Tendsto d atTop (𝓝 0) ∧
      Tendsto (fun n => s (a n) * d n) atTop (𝓝 0) ∧
      (∀ n, 0 < d n ∧ d n ≤ 1) ∧
      (∀ n j, packet n j = G (move j) '' basePacket n) ∧
      (∀ n, Q n = ⋃ j, packet n j) ∧
      (∀ n γ x, G γ x ∈ Q n ↔ x ∈ Q n) ∧
      (∀ᶠ n in atTop, Q n ⊆ U ∧ Pairwise (fun i j : Fin V' => Disjoint (packet n i) (packet n j))) ∧
      (∀ R : ℝ, 0 < R → ∀ᶠ n in atTop, Q n ⊆ Metric.ball x₀ R) ∧
      (∀ n j, MeasurableSet (packet n j)) ∧
      (∀ᶠ n in atTop, ∀ j, (∫ y in packet n j, raw (a n) y) = ∫ y in basePacket n, raw (a n) y) ∧
      Tendsto (fun n => ∫ y in basePacket n, raw (a n) y) atTop (𝓝 total) ∧
      Tendsto (fun n => ∫ y in Q n, raw (a n) y) atTop (𝓝 ((V' : ℝ) * total)) ∧
      Tendsto (fun n => ∫ y in S ∩ Q n, raw (a n) y) atTop (𝓝 ((V' : ℝ) / (ν : ℝ) * total)) ∧
      totalOld = total ∧ (V' : ℝ) * total ≤ E ∧
      (V' : ℝ) / (ν : ℝ) * total ≤ E / (ν : ℝ) ∧
      NativeMatchedCoreAndExteriorRecoveryWithPhysicalLogShells roundEnergy x₀ K U raw cutoff c₀ (c j₀) s₀ s
        z r z₀ r₀ m₀ m₁ κ S₀ S₁ L₀ L₁ P ι d

def SameOriginalB2823PacketWithItsPhysicalLogShells
    (ν V' : ℕ) [NeZero ν] (E : ℝ) (x₀ : E4)
    (G : NativeAction ν) (K U : Set E4) (roundEnergy : ℝ) (raw cutoff : ℕ → E4 → ℝ)
    (c₀ : ℕ → E4) (c : Fin V' → ℕ → E4) (s₀ s : ℕ → ℝ)
    (j₀ : Fin V') (move : Fin V' → DeckGroup ν) (deck : DeckGroup ν → Fin V' ≃ Fin V')
    (z : ℕ → E4) (r : ℕ → ℝ) (z₀ : E4) (r₀ : ℝ)
    (u w : ℕ → E4 → ℝ) (fOld fNew : E4 → ℝ)
    (oldHoles newHoles : Finset E4) : Prop :=
  let T := fun n (p : E4) => z n + r n • p
  let T₀ := fun (p : E4) => z₀ + r₀ • p
  let diagDensity := fun (f : E4 → ℝ) => (volume : Measure E4).withDensity (fun x => ENNReal.ofReal (f x))
  ∃ (m₀ m₁ : ℕ → FiniteMeasure E4) (κ : ℕ → ℕ) (S₀ S₁ : FiniteMeasure S4)
     (L₀ L₁ : FiniteMeasure E4),
    StrictMono κ ∧
    (∀ n, (m₀ n : Measure E4) = diagDensity (u n) ∧ (m₁ n : Measure E4) = diagDensity (w n)) ∧
    (∀ n, (m₀ n).mass = (m₁ n).mass ∧ (m₁ n).mass ≤ Real.toNNReal E) ∧
    Tendsto (fun n => (m₀ (κ n)).map chartZero) atTop (𝓝 S₀) ∧
    Tendsto (fun n => (m₁ (κ n)).map chartZero) atTop (𝓝 S₁) ∧
    S₀.mass = S₁.mass ∧ S₀.mass ≤ Real.toNNReal E ∧
    L₀ = nativeFiniteRead S₀ ∧ L₁ = nativeFiniteRead S₁ ∧
    ((S₀ : Measure S4) univ = (L₀ : Measure E4) univ + (S₀ : Measure S4) {omittedRoundPoint}) ∧
    ((S₁ : Measure S4) univ = (L₁ : Measure E4) univ + (S₁ : Measure S4) {omittedRoundPoint}) ∧
    NativeLocalMassBounds (m₀ ∘ κ) L₀ ∧ NativeLocalMassBounds (m₁ ∘ κ) L₁ ∧
    (L₀ : Measure E4) = diagDensity fOld + Measure.sum
      (fun p : (oldHoles : Set E4) => ((L₀ : Measure E4) {p.1}) • Measure.dirac p.1) ∧
    (L₁ : Measure E4) = diagDensity fNew + Measure.sum
      (fun p : (newHoles : Set E4) => ((L₁ : Measure E4) {p.1}) • Measure.dirac p.1) ∧
    (∀ p : E4, (0 < (L₁ : Measure E4) {p} ↔ 0 < (L₀ : Measure E4) {T₀ p}) ∧
      (L₁ : Measure E4) {p} = (L₀ : Measure E4) {T₀ p} ∧
      (0 < (L₁ : Measure E4) {p} → p ∈ newHoles ∧ T₀ p ∈ oldHoles)) ∧
    (L₁ : Measure E4) = (L₀ : Measure E4).map (fun p => r₀⁻¹ • (p-z₀)) ∧
    NativePhysicalAtomWindows raw U c₀ (c j₀) s₀ s T T₀ m₀ m₁ L₀ L₁ κ ∧
    NativeSaturatedAtomOrbitBudgetWithPhysicalLogShells ν V' E x₀ G K U raw c s j₀ move deck
      roundEnergy cutoff c₀ s₀ z r z₀ r₀ m₀ m₁ κ S₀ S₁ L₀ L₁


def ExpectedOriginalB2826SameResidualLogShellAlternative : Prop :=
  ∀ (ν ell : ℕ) [NeZero ν] (E : ℝ) (x₀ : E4) (K₀ O U : Set E4)
    (θ : E4 → ℝ) (g : MetricField)
    (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
    (sourceIndex : ℕ → ℕ),
    let raw := fun n => nativeObservedEnergyDensity g (A n) (J n)
    let density := fun n => nativeCutoffEnergyDensity K₀ θ g (A n) (J n)
    let D := fun (k : ℤ) (x : E4) => x₀ + integerDeck ν k (x-x₀)
    let Rot := fun k => (integerRotationEntry ν k : Matrix (Fin 4) (Fin 4) ℝ)
    0 < ν → 0 ≤ E → IsCompact K₀ → IsOpen O → IsOpen U → x₀ ∈ U → U ⊆ O → O ⊆ K₀ →
    Continuous θ → (∀ x ∈ K₀, 0 ≤ θ x ∧ θ x ≤ 1) → (∀ x ∈ U, θ x = 1) →
    (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
    (∀ x ∈ K₀, (g x).PosDef) →
    (∀ n, OriginalNativeAffineWeakRows K₀ O (A n) (J n)) →
    (∀ n i, MemLp (A n i) 4 ((volume : Measure E4).restrict K₀)) →
    (∀ k x, x ∈ U ∩ D k ⁻¹' U → ∀ i j : Fin 4,
      g (D k x) i j = ∑ p : Fin 4, ∑ q : Fin 4, Rot k i p * g x p q * Rot k j q) →
    (∀ n (k : ℤ) i, A n i =ᵐ[((volume : Measure E4).restrict U)] fun x =>
      ∑ j : Fin 4, Rot k j i • actualAd (integerLift ν ell k)⁻¹ (A n j (D k x))) →
    (∀ n, (∫ x in K₀, raw n x) ≤ E) →
    ∃ (N : ℕ) (σ : ℕ → ℕ) (roundEnergy : Fin N → ℝ) (axis : Fin N → Bool)
      (center : Fin N → ℕ → E4) (radius : Fin N → ℕ → ℝ) (bad : Fin N → Finset E4)
      (L : ℕ) (physical : Fin L → Fin N) (rep : Fin N → Fin L)
      (upCenter : Fin L → ℕ → E4) (upRadius : Fin L → ℕ → ℝ)
      (deckIndex : DeckGroup ν → Fin L ≃ Fin L)
      (fOld : Fin N → E4 → ℝ) (qOld : Fin N → ℕ → E4 → ℝ)
      (moveOld : Fin L → DeckGroup ν),
      let G : NativeAction ν := fun γ => spatialRotationIso (finiteDeckCircle ν γ)
      NativePuncturedAtlasFamily.{v} density sourceIndex N σ roundEnergy axis center radius bad ∧
      FixedActualPuncturedOrbitLiftRows ν x₀ N L axis center radius physical rep upCenter upRadius deckIndex ∧
      OriginalSharpRowsOnThisFixedNativeLift.{v} ν E U raw density sourceIndex σ N L
        roundEnergy axis center radius bad physical rep upCenter upRadius deckIndex ∧
      (∀ (M : ℕ) (τ : ℕ → ℕ) (otherEnergy : Fin M → ℝ) (otherAxis : Fin M → Bool)
        (otherCenter : Fin M → ℕ → E4) (otherRadius : Fin M → ℕ → ℝ) (otherBad : Fin M → Finset E4),
        NativePuncturedAtlasFamily.{v} density sourceIndex M τ otherEnergy otherAxis otherCenter otherRadius otherBad →
        ActualPuncturedAtlasOrbits ν x₀ M otherAxis otherCenter otherRadius → M ≤ N) ∧
      EveryFurtherOriginalCandidateHasCommonCapture.{v} ν L x₀ U raw density sourceIndex σ upCenter upRadius ∧
      (∀ i, NativeRoundPuncturedRead.{v} density sourceIndex σ (center i) (radius i)
         (roundEnergy i) (bad i) (fOld i) (qOld i)) ∧
      (∀ i : Fin L, deckIndex (moveOld i) (rep (physical i)) = i) ∧
      ∀ (ρ : ℕ → ℕ), StrictMono ρ →
        ∀ (eNew : ℝ) (aNew : Bool) (cNew : ℕ → E4) (rNew : ℕ → ℝ) (newBad : Finset E4)
          (V' : ℕ) (newPhysical : Fin V' → Fin 1) (newRep : Fin 1 → Fin V')
          (newUpCenter : Fin V' → ℕ → E4) (newUpRadius : Fin V' → ℕ → ℝ)
          (newDeckIndex : DeckGroup ν → Fin V' ≃ Fin V'),
        NativePuncturedAtlasFamily.{v} density sourceIndex 1 (σ ∘ ρ)
          (fun _ => eNew) (fun _ => aNew) (fun _ => cNew) (fun _ => rNew) (fun _ => newBad) →
        FixedActualPuncturedOrbitLiftRows ν x₀ 1 V' (fun _ => aNew) (fun _ => cNew) (fun _ => rNew)
          newPhysical newRep newUpCenter newUpRadius newDeckIndex →
        ∃ (fNew : E4 → ℝ) (qNew : ℕ → E4 → ℝ) (moveNew : Fin V' → DeckGroup ν),
          NativeRoundPuncturedRead.{v} density sourceIndex (σ ∘ ρ) cNew rNew eNew newBad fNew qNew ∧
          (∀ j, newDeckIndex (moveNew j) (newRep (newPhysical j)) = j) ∧
          (∀ j : Fin V', ∃ (i : Fin L) (τ : ℕ → ℕ) (z₀ : E4) (r₀ : ℝ),
            let z := fun n => (upRadius i (ρ (τ n)))⁻¹ •
              (newUpCenter j (τ n) - upCenter i (ρ (τ n)))
            let r := fun n => newUpRadius j (τ n) / upRadius i (ρ (τ n))
            let T := fun n (x : E4) => z n + r n • x
            let T₀ := fun (x : E4) => z₀ + r₀ • x
            let ψ₀ := fun n (x : E4) => upCenter i (ρ (τ n)) + upRadius i (ρ (τ n)) • x
            let ψ₁ := fun n (x : E4) => newUpCenter j (τ n) + newUpRadius j (τ n) • x
            let u := fun n x => (upRadius i (ρ (τ n)))^4 *
              density (sourceIndex (σ (ρ (τ n)))) (ψ₀ n x)
            let w := fun n x => (newUpRadius j (τ n))^4 *
              density (sourceIndex (σ (ρ (τ n)))) (ψ₁ n x)
            let f := fun x => fOld (physical i) ((G (moveOld i)).symm x)
            let gNew := fun x => fNew ((G (moveNew j)).symm x)
            let oldHoles := (bad (physical i)).image (G (moveOld i))
            let newHoles := newBad.image (G (moveNew j))
            StrictMono τ ∧ 0 < r₀ ∧ Tendsto z atTop (𝓝 z₀) ∧ Tendsto r atTop (𝓝 r₀) ∧
            (∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) R,
                dist (T n x) (T₀ x) < ε) ∧
            (∀ n x, ψ₁ n x = ψ₀ n (T n x) ∧ w n x = (r n)^4 * u n (T n x)) ∧
            (∀ R : ℝ, ∀ᶠ n in atTop, ∀ x ∈ Metric.closedBall (0 : E4) R,
              ψ₁ n x ∈ U ∧ ψ₀ n (T n x) ∈ U ∧
              (newUpRadius j (τ n))^4 * raw (sourceIndex (σ (ρ (τ n)))) (ψ₁ n x) =
                (r n)^4 * ((upRadius i (ρ (τ n)))^4 *
                  raw (sourceIndex (σ (ρ (τ n)))) (ψ₀ n (T n x)))) ∧
            OffFiniteNativeMassConvergence oldHoles u f ∧
            OffFiniteNativeMassConvergence newHoles w gNew ∧
            (∀ K : Set E4, IsCompact K → Disjoint K ((newHoles : Set E4) ∪ T₀ ⁻¹' (oldHoles : Set E4)) →
              (∫ x in K, gNew x) = ∫ y in T₀ '' K, f y) ∧
            gNew =ᵐ[(volume : Measure E4)] (fun x => r₀^4 * f (T₀ x)) ∧
            (∫ x, gNew x ∂(volume : Measure E4)) = (∫ y, f y ∂(volume : Measure E4)) ∧
            eNew = roundEnergy (physical i) ∧
            ActualOriginalCapturedAtomicDefect E (fun n => raw (sourceIndex (σ (ρ (τ n))))) U
              (fun n => upCenter i (ρ (τ n))) (fun n => newUpCenter j (τ n))
              (fun n => upRadius i (ρ (τ n))) (fun n => newUpRadius j (τ n))
              z r z₀ r₀ u w f gNew oldHoles newHoles) ∧
          let j := newRep 0
          ∃ (i : Fin L) (τ : ℕ → ℕ) (z₀ : E4) (r₀ : ℝ)
            (F : Fin V' ≃ {k : Fin L // physical k = physical i}),
            let z := fun n => (upRadius i (ρ (τ n)))⁻¹ •
              (newUpCenter j (τ n) - upCenter i (ρ (τ n)))
            let r := fun n => newUpRadius j (τ n) / upRadius i (ρ (τ n))
            let ψ₀ := fun n (p : E4) => upCenter i (ρ (τ n)) + upRadius i (ρ (τ n)) • p
            let ψ₁ := fun n (p : E4) => newUpCenter j (τ n) + newUpRadius j (τ n) • p
            let stage := fun n => sourceIndex (σ (ρ (τ n)))
            let u := fun n p => (upRadius i (ρ (τ n)))^4 * density (stage n) (ψ₀ n p)
            let w := fun n p => (newUpRadius j (τ n))^4 * density (stage n) (ψ₁ n p)
            let f := fun p => fOld (physical i) ((G (moveOld i)).symm p)
            let gNew := fun p => fNew ((G (moveNew j)).symm p)
            let oldHoles := (bad (physical i)).image (G (moveOld i))
            let newHoles := newBad.image (G (moveNew j))
            StrictMono τ ∧ 0 < r₀ ∧ Tendsto z atTop (𝓝 z₀) ∧ Tendsto r atTop (𝓝 r₀) ∧
            (F j).1 = i ∧
            (∀ k γ, (F (newDeckIndex γ k)).1 = deckIndex γ (F k).1) ∧
            (∀ k, ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, ActualNativeComparability C
              (upCenter (F k).1 (ρ (τ n))) (newUpCenter k (τ n))
              (upRadius (F k).1 (ρ (τ n))) (newUpRadius k (τ n))) ∧
            (∀ k h, (∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, ActualNativeComparability C
              (upCenter h (ρ (τ n))) (newUpCenter k (τ n))
              (upRadius h (ρ (τ n))) (newUpRadius k (τ n))) → h = (F k).1) ∧
            V' = (if aNew then 1 else ν) ∧
            V' = (if axis (physical i) then 1 else ν) ∧
            (∀ k, Tendsto (fun n => newUpRadius k (τ n) / upRadius (F k).1 (ρ (τ n))) atTop (𝓝 r₀) ∧
              Tendsto (fun n => (upRadius (F k).1 (ρ (τ n)))⁻¹ •
                (newUpCenter k (τ n)-upCenter (F k).1 (ρ (τ n)))) atTop (𝓝 (G (moveNew k) z₀))) ∧
            eNew = roundEnergy (physical i) ∧
            SameOriginalB2823PacketWithItsPhysicalLogShells ν V' E x₀ G K₀ U eNew
              (raw ∘ stage) (density ∘ stage) (upCenter i ∘ ρ ∘ τ) (fun k => newUpCenter k ∘ τ)
              (upRadius i ∘ ρ ∘ τ) (newUpRadius j ∘ τ) j moveNew newDeckIndex
              z r z₀ r₀ u w f gNew oldHoles newHoles



private theorem attach_log_shells_to_the_same_original_returned_physical_radius
    (M : ℝ) (x₀ : E4) (K U : Set E4) (raw cutoff : ℕ → E4 → ℝ)
    (c₀ c₁ : ℕ → E4) (s₀ s₁ : ℕ → ℝ)
    (z : ℕ → E4) (r : ℕ → ℝ) (z₀ : E4) (r₀ : ℝ)
    (m₀ m₁ : ℕ → FiniteMeasure E4) (κ : ℕ → ℕ) (S₀ S₁ : FiniteMeasure S4)
    (L₀ L₁ : FiniteMeasure E4) (P : Finset E4) (ι : ℕ → ℕ) (d : ℕ → ℝ)
    (hU : IsOpen U) (hxU : x₀ ∈ U)
    (hI : ∀ n, Integrable (cutoff n) (volume : Measure E4))
    (hPos : ∀ n x, 0 ≤ cutoff n x) (hRaw : ∀ n, EqOn (cutoff n) (raw n) U)
    (h : NativeMatchedCoreAndExteriorRecoveryWithUnrescaledDefect M x₀ K U raw cutoff c₀ c₁ s₀ s₁
      z r z₀ r₀ m₀ m₁ κ S₀ S₁ L₀ L₁ P ι d) :
    NativeMatchedCoreAndExteriorRecoveryWithPhysicalLogShells M x₀ K U raw cutoff c₀ c₁ s₀ s₁
      z r z₀ r₀ m₀ m₁ κ S₀ S₁ L₀ L₁ P ι d := by
  obtain ⟨Tbar,hT,hTpo,hMap,hP,hPosOld,hSum,hCore₀,hCore₁,hFull₀,hFull₁,
    R,sel,hR,hRAtTop,hSel,hNull,hIn,hSmall,hCenter,hMasks,hRawCore,hEscape,hFull,hDef⟩ := h
  refine ⟨Tbar,hT,hTpo,hMap,hP,hPosOld,hSum,hCore₀,hCore₁,hFull₀,hFull₁,
    R,sel,hR,hRAtTop,hSel,hNull,hIn,hSmall,hCenter,hMasks,hRawCore,hEscape,hFull,?_⟩
  obtain ⟨m,χ,μ,η,hDen,hχ,hc,hesc,hμ,hDom,hDiff,hμK,hηK,hηmass,hμmass,hWhole,
    hCore,hOut,hTests,hFixed,hNest⟩ := hDef
  refine ⟨m,χ,μ,η,hDen,hχ,hc,hesc,hμ,hDom,hDiff,hμK,hηK,hηmass,hμmass,hWhole,
    hCore,hOut,hTests,hFixed,?_⟩
  obtain ⟨ρ,innerSel,hAnti,hZ,hInnerSel,hρF,hAn,hExt⟩ := hNest
  refine ⟨ρ,innerSel,hAnti,hZ,hInnerSel,hρF,hAn,hExt,?_⟩
  have hηle : (η : Measure E4) ≤ (μ : Measure E4) := by
    refine Measure.le_iff.2 (fun W _ => ?_)
    rw [hμ,Measure.add_apply]
    exact le_add_of_nonneg_right (show (0 : ℝ≥0∞) ≤ (ENNReal.ofReal _ • Measure.dirac x₀ : Measure E4) W from bot_le)
  let base := fun n => κ (ι (sel n))
  let dPhys := fun n => s₁ (base n) * R n
  exact the_same_returned_weak_defect_has_its_actual_fixed_and_moved_raw_log_shells
    x₀ U (raw ∘ base ∘ χ) (cutoff ∘ base ∘ χ) (m ∘ χ) μ η (c₁ ∘ base ∘ χ) (dPhys ∘ χ) ρ
    hU hxU hηle (fun n => hI (base (χ n))) (fun n => hPos (base (χ n)))
    (fun n => hDen (χ n)) (fun n => hRaw (base (χ n))) (fun n => (hIn (χ n)).1)
    (hCenter.comp hχ.tendsto_atTop) (hSmall.comp hχ.tendsto_atTop)
    hAnti (fun j => (hρF j).1) hZ (fun j => (hρF j).2.2.1) hOut

set_option maxHeartbeats 24000000 in
theorem the_exact_captured_original_residual_has_its_actual_physical_log_shell_alternative :
    ExpectedOriginalB2826SameResidualLogShellAlternative.{v} := by
  classical
  intro ν ell hνinst E x₀ K₀ O U θ g A J sourceIndex raw density D Rot
    hν hE hK hO hU hx₀ hUO hOK hθ hθRange hθOne hMetric hMetricPos hRows hA hGMetric hGA hBudget
  have main :=
    @the_same_captured_unrescaled_physical_cutoff_has_its_actual_point_and_residual_weak_measures.{v}
      ν ell hνinst E x₀ K₀ O U θ g A J sourceIndex
      hν hE hK hO hU hx₀ hUO hOK hθ hθRange hθOne hMetric hMetricPos hRows hA hGMetric hGA hBudget
  obtain ⟨N,σ,energy,axis,center,radius,bad,L,physical,rep,upCenter,upRadius,deckIndex,
    fOld,qOld,moveOld,hFam,hLift,hSharp,hMax,hCapture,hOldProfile,hOldMove,hFurther⟩ := main
  have hCut n := the_actual_native_curvature_cutoff_keeps_its_own_energy K₀ U θ g (A n) (J n)
    hK (hUO.trans hOK) hθ hθRange hθOne hMetric hMetricPos (hA n) (hRows n).2.1
  refine ⟨N,σ,energy,axis,center,radius,bad,L,physical,rep,upCenter,upRadius,deckIndex,
    fOld,qOld,moveOld,hFam,hLift,hSharp,hMax,hCapture,hOldProfile,hOldMove,?_⟩
  intro ρ hρ eNew aNew cNew rNew newBad V' newPhysical newRep
    newUpCenter newUpRadius newDeckIndex hCandidate hNewLift
  obtain ⟨fNew,qNew,moveNew,hNewProfile,hNewMove,hMatch,hAnchored⟩ :=
    hFurther ρ hρ eNew aNew cNew rNew newBad V' newPhysical newRep
      newUpCenter newUpRadius newDeckIndex hCandidate hNewLift
  refine ⟨fNew,qNew,moveNew,hNewProfile,hNewMove,hMatch,?_⟩
  let j := newRep 0
  obtain ⟨i,τ,z₀,r₀,F,hτ,hR₀,hz,hr,hAnchor,hEquiv,hCmp,hUnique,hNV,hOV,hAll,hEnergy,hPair⟩ :=
    hAnchored
  refine ⟨i,τ,z₀,r₀,F,hτ,hR₀,hz,hr,hAnchor,hEquiv,hCmp,hUnique,hNV,hOV,hAll,hEnergy,?_⟩
  let stage := fun n => sourceIndex (σ (ρ (τ n)))
  let c₀ := upCenter i ∘ ρ ∘ τ
  let s₀ := upRadius i ∘ ρ ∘ τ
  let c₁ := newUpCenter j ∘ τ
  let s₁ := newUpRadius j ∘ τ
  obtain ⟨m₀,m₁,κ,S₀,S₁,L₀,L₁,hκ,hStage,hM,hWeak₀,hWeak₁,hS,hSBound,hRead₀,hRead₁,
    hPole₀,hPole₁,hLoc₀,hLoc₁,hDF₀,hDF₁,hAtoms,hMap,hWindows,hSector⟩ := hPair
  obtain ⟨P,hP,hPStable,hAtomSame,ι,d,hι,hd,hPhys,hSize,hImg,hUnion,hSat,hIn,
    hSmall,hWinMeas,hWinEd,hBaseLim,hUpLim,hSectorLim,hOldSum,hUB,hLB,hRec⟩ := hSector
  have extProof := attach_log_shells_to_the_same_original_returned_physical_radius
      eNew x₀ K₀ U (raw ∘ stage) (density ∘ stage)
      c₀ c₁ s₀ s₁ (fun n => (s₀ n)⁻¹ • (c₁ n-c₀ n)) (fun n => s₁ n / s₀ n) z₀ r₀
      m₀ m₁ κ S₀ S₁ L₀ L₁ P ι d
      hU hx₀ (fun n => (hCut (stage n)).2.1) (fun n => (hCut (stage n)).2.2.1)
      (fun n => (hCut (stage n)).2.2.2.2.1) hRec
  refine ⟨m₀,m₁,κ,S₀,S₁,L₀,L₁,hκ,hStage,hM,hWeak₀,hWeak₁,hS,hSBound,hRead₀,hRead₁,
    hPole₀,hPole₁,hLoc₀,hLoc₁,hDF₀,hDF₁,hAtoms,hMap,hWindows,?_⟩
  exact ⟨P,hP,hPStable,hAtomSame,ι,d,hι,hd,hPhys,hSize,hImg,hUnion,hSat,hIn,hSmall,hWinMeas,hWinEd,
    hBaseLim,hUpLim,hSectorLim,hOldSum,hUB,hLB,extProof⟩

end KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative
