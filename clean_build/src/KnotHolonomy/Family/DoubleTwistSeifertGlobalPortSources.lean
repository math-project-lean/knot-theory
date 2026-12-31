import KnotHolonomy.Family.DoubleTwistSeifertGlobalFilling
import KnotHolonomy.Geometry.SmoothPlaneAngleLift

/-!
# Actual full cap sources of the global Seifert disk

The four literal cap pieces are retained on their entire closed physical-y
intervals.  Their actual two-sided source germs, including the final wrap,
produce genuine padded open intervals.  The radial disk collar and explicit
normal coordinates supply the actual nonzero pair for the frozen angle lift.
No rotation, graph-strip, shear, band or surface conclusion is assumed.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace KnotHolonomy.Family.DoubleTwistSeifertGlobalPortSources
open SmoothTwistBox DoubleTwistSeifertPermutation DoubleTwistSeifertSourcePieces
open DoubleTwistSeifertCircles DoubleTwistSeifertGlobalBridgeCut DoubleTwistSeifertGlobalFilling
open DoubleTwistCrossingIndex
open KnotHolonomy.Geometry OrientedCrossingSmoothing OrientedSmoothingClockOrder
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.DiagramEquivalence

/-- Literal incoming dart of each of the four global cap pieces. -/
def portDart (m : ℕ) (hm : 0 < m) (a : Fin 4) : CrossingDart m :=
  sourceSuccessor m (globalCycleDart m hm a)

def portIndex (a : Fin 4) : Fin 8 := finProdFinEquiv (a, (1 : Fin 2))
def portRadius (m : ℕ) (hm : 0 < m) (a : Fin 4) : ℝ := targetRadius m (portDart m hm a).1.2
def portDirection (m : ℕ) (hm : 0 < m) (a : Fin 4) : ℝ := capSourceDirection m (portDart m hm a).1

def portInterval (m : ℕ) (hm : 0 < m) (a : Fin 4) : Set ℝ :=
  Icc (-(3 * portRadius m hm a / 2)) (3 * portRadius m hm a / 2)

def portParameter (m : ℕ) (hm : 0 < m) (a : Fin 4) (y : ℝ) : ℝ := y / portDirection m hm a

def portClock (m : ℕ) (hm : 0 < m) (a : Fin 4) (y : ℝ) : ℝ :=
  (data m hm).clock (portIndex a).val + capArcClock m (portDart m hm a) (portParameter m hm a y)

def portAngle (m : ℕ) (hm : 0 < m) (a : Fin 4) (y : ℝ) : ℝ := omega m hm * portClock m hm a y

def portSource (m : ℕ) (hm : 0 < m) (a : Fin 4) (y : ℝ) : Circle := Circle.exp (portAngle m hm a y)

def portX (m : ℕ) (hm : 0 < m) (a : Fin 4) (y : ℝ) : ℝ :=
  actualCap m (portDart m hm a).1 (capForIncoming m (portDart m hm a).1 (portDart m hm a).2) y 0

def portY (m : ℕ) (hm : 0 < m) (a : Fin 4) : ℝ := physicalTranslation m (portDart m hm a).1.1 1

def portGraph (m : ℕ) (hm : 0 < m) (a : Fin 4) (y : ℝ) : Space :=
  ![portX m hm a y, portY m hm a + y, 0]

theorem portRadius_pos (m : ℕ) (hm : 0 < m) (a : Fin 4) : 0 < portRadius m hm a := targetRadius_pos _ _
theorem portDirection_ne_zero (m : ℕ) (hm : 0 < m) (a : Fin 4) : portDirection m hm a ≠ 0 := capSourceDirection_ne_zero _ _

@[simp] theorem data_port_arc (m : ℕ) (hm : 0 < m) (a : Fin 4) :
    (data m hm).arc (portIndex a) = normalizedCapArc m (portDart m hm a) :=
  data_cap_arc m hm a

@[simp] theorem data_port_length (m : ℕ) (hm : 0 < m) (a : Fin 4) :
    (data m hm).length (portIndex a) = capArcLength m (portDart m hm a) :=
  data_cap_length m hm a

private theorem periodic_raw_germ (D : FiniteRegularArcCircle.Data 8 E2) (x : ℝ)
    (hx : x ∈ Ico 0 D.period) : D.periodicCurve =ᶠ[𝓝 x] D.rawCurve := by
  obtain ⟨δ, hδ, hs⟩ := D.rawCurve_seam
  exact PeriodicCircleCurve.periodize_eventuallyEq_raw D.period_pos hδ hs hx

private theorem circle_piece_halfopen_germ (D : FiniteRegularArcCircle.Data 8 E2)
    (i : Fin 8) (s : ℝ) (hs : s ∈ Ico 0 (D.length i)) :
    (fun u => D.circleCurve (Circle.exp (2 * Real.pi / D.period * (D.clock i.val + u)))) =ᶠ[𝓝 s] D.arc i := by
  have hp : D.clock i.val + s ∈ Ico (D.clock i.val) (D.clock (i.val + 1)) := by
    rw [D.clock_succ, D.lengthAt_eq i.val i.isLt]
    constructor <;> linarith [hs.1, hs.2]
  have hI : D.clock i.val + s ∈ Ico 0 D.period :=
    ⟨(D.arc_clock_mem i s ⟨hs.1, hs.2.le⟩).1,
      hp.2.trans_le (D.clock_mono (by omega))⟩
  have hT : Tendsto (fun u : ℝ => D.clock i.val + u) (𝓝 s) (𝓝 (D.clock i.val + s)) :=
    (continuousAt_const.add continuousAt_id).tendsto
  filter_upwards [(periodic_raw_germ D _ hI).comp_tendsto hT,
    (D.rawCurve_eventuallyEq_piece i _ hp).comp_tendsto hT] with u hu hv
  dsimp only [Function.comp_def] at hu hv
  rw [D.circleCurve_scaled_exp, hu, hv]
  simp only [FiniteRegularArcCircle.Data.piece, D.arcAt_eq i.val i.isLt, add_sub_cancel_left]

private theorem circle_step (D : FiniteRegularArcCircle.Data 8 E2) (i : Fin 8) (u : ℝ) :
    D.circleCurve (Circle.exp (2 * Real.pi / D.period * (D.clock i.val + D.length i + u))) =
    D.circleCurve (Circle.exp (2 * Real.pi / D.period * (D.clock (finRotate 8 i).val + u))) := by
  by_cases hi : i.val + 1 < 8
  · rw [FiniteRegularArcCircle.Data.next_of_lt i.val hi]
    have hc : D.clock i.val + D.length i = D.clock (i.val + 1) := by
      rw [D.clock_succ, D.lengthAt_eq i.val i.isLt]
    rw [hc]
  · have he : i = D.last := Fin.ext (by have h := i.isLt; dsimp [FiniteRegularArcCircle.Data.last]; omega)
    subst i
    rw [D.next_last, D.circleCurve_scaled_exp, D.circleCurve_scaled_exp]
    change D.periodicCurve (D.clock 7 + D.length D.last + u) = D.periodicCurve (0 + u)
    rw [← D.period_last]
    simpa only [zero_add, add_zero, add_comm] using D.periodicCurve_periodic u

/-- The closed-piece germ really includes both endpoints and ordinal seven's wrap. -/
private theorem circle_piece_closed_germ (D : FiniteRegularArcCircle.Data 8 E2)
    (i : Fin 8) (s : ℝ) (hs : s ∈ Icc 0 (D.length i)) :
    (fun u => D.circleCurve (Circle.exp (2 * Real.pi / D.period * (D.clock i.val + u)))) =ᶠ[𝓝 s] D.arc i := by
  by_cases hlt : s < D.length i
  · exact circle_piece_halfopen_germ D i s ⟨hs.1, hlt⟩
  · have he : s = D.length i := le_antisymm hs.2 (le_of_not_gt hlt)
    subst s
    have h0 := circle_piece_halfopen_germ D (finRotate 8 i) 0 ⟨le_rfl, D.length_pos _⟩
    have hcenter : (fun u => D.circleCurve (Circle.exp (2 * Real.pi / D.period * (D.clock i.val + D.length i + u)))) =ᶠ[𝓝 0]
        (fun u => D.arc i (D.length i + u)) := by
      filter_upwards [h0, D.seam i] with u hu hv
      rw [circle_step]
      exact hu.trans hv.symm
    have ht : Tendsto (fun u : ℝ => u - D.length i) (𝓝 (D.length i)) (𝓝 0) := by
      have hc : Continuous (fun u : ℝ => u - D.length i) := by fun_prop
      simpa only [sub_self] using (hc.continuousAt (x := D.length i)).tendsto
    filter_upwards [hcenter.comp_tendsto ht] with u hu
    have harg : D.clock i.val + D.length i + (u - D.length i) = D.clock i.val + u := by ring
    simpa only [Function.comp_def, harg, add_sub_cancel] using hu

/-- Physical-y source parameters cover the entire actual closed cap interval. -/
theorem portParameter_mem (m : ℕ) (hm : 0 < m) (a : Fin 4) (y : ℝ)
    (hy : y ∈ portInterval m hm a) :
    portParameter m hm a y ∈ Icc (-portalTime m (portDart m hm a).1) (portalTime m (portDart m hm a).1) := by
  have hσ := abs_pos.mpr (portDirection_ne_zero m hm a)
  have hY : |y| ≤ 3 * portRadius m hm a / 2 := abs_le.mpr hy
  apply abs_le.mp
  rw [portParameter, abs_div]
  apply (div_le_iff₀ hσ).mpr
  have hp := portalTime_scaled_abs m (portDart m hm a).1
  rw [abs_mul, abs_of_pos (portalTime_pos m (portDart m hm a).1)] at hp
  change |portDirection m hm a| * portalTime m (portDart m hm a).1 = 3 * portRadius m hm a / 2 at hp
  rw [mul_comm, hp]
  exact hY

@[simp] theorem capArc_portParameter (m : ℕ) (hm : 0 < m) (a : Fin 4) (y : ℝ) :
    capArc m (portDart m hm a) (portParameter m hm a y) =
      actualCap m (portDart m hm a).1 (capForIncoming m (portDart m hm a).1 (portDart m hm a).2) y := by
  change actualCap _ _ _ (portDirection m hm a * (y / portDirection m hm a)) = _
  rw [mul_div_cancel₀ _ (portDirection_ne_zero m hm a)]

/-- Exact full closed port equality, with the original actual source parameter. -/
theorem portSource_closed_eq (m : ℕ) (hm : 0 < m) (a : Fin 4) (y : ℝ)
    (hy : y ∈ portInterval m hm a) :
    spatialCurve m hm (portSource m hm a y) = portGraph m hm a y := by
  have ht := portParameter_mem m hm a y hy
  have hC := capArcClock_strictMono m (portDart m hm a)
  have hs : capArcClock m (portDart m hm a) (portParameter m hm a y) ∈ Icc 0 ((data m hm).length (portIndex a)) := by
    rw [data_port_length]
    constructor
    · simpa only [capArcClock_base] using hC.monotone ht.1
    · exact hC.monotone ht.2
  have hp := circle_piece m hm (portIndex a) _ hs
  erw [data_port_arc m hm a, normalizedCapArc_clock] at hp
  change actualSeifertCircle m hm none (portSource m hm a y) =
    capArc m (portDart m hm a) (portParameter m hm a y) at hp
  rw [capArc_portParameter] at hp
  ext i
  fin_cases i
  · exact congrFun hp 0
  · exact congrFun hp 1
  · rfl

/-- Each full closed cap point has its genuine two-sided source germ. -/
theorem portSource_germ_eq (m : ℕ) (hm : 0 < m) (a : Fin 4) (y : ℝ)
    (hy : y ∈ portInterval m hm a) :
    (fun w => spatialCurve m hm (portSource m hm a w)) =ᶠ[𝓝 y] portGraph m hm a := by
  have ht := portParameter_mem m hm a y hy
  have hC := capArcClock_strictMono m (portDart m hm a)
  have hs : capArcClock m (portDart m hm a) (portParameter m hm a y) ∈ Icc 0 ((data m hm).length (portIndex a)) := by
    rw [data_port_length]
    constructor
    · simpa only [capArcClock_base] using hC.monotone ht.1
    · exact hC.monotone ht.2
  have h := circle_piece_closed_germ (data m hm) (portIndex a) _ hs
  have hc : Continuous (fun w : ℝ => capArcClock m (portDart m hm a) (portParameter m hm a w)) :=
    (capArcClock m (portDart m hm a)).toHomeomorph.continuous.comp (by unfold portParameter; fun_prop)
  filter_upwards [h.comp_tendsto (hc.continuousAt (x := y)).tendsto] with w hw
  dsimp only [Function.comp_def] at hw
  have hp := congrArg planeCoordinatesDiffeomorph hw
  erw [data_port_arc m hm a, normalizedCapArc_clock] at hp
  change actualSeifertCircle m hm none (portSource m hm a w) = capArc m (portDart m hm a) (portParameter m hm a w) at hp
  rw [capArc_portParameter] at hp
  ext i
  fin_cases i
  · exact congrFun hp 0
  · exact congrFun hp 1
  · rfl

/-- An actual padded interval contains the entire closed physical cap. -/
theorem exists_port_padding (m : ℕ) (hm : 0 < m) (a : Fin 4) :
    ∃ δ : ℝ, 0 < δ ∧ δ < portRadius m hm a / 2 ∧
      ∀ y ∈ Ioo (-(3 * portRadius m hm a / 2) - δ) (3 * portRadius m hm a / 2 + δ),
        spatialCurve m hm (portSource m hm a y) = portGraph m hm a y := by
  let R := portRadius m hm a
  have hR : 0 < R := portRadius_pos m hm a
  have hL : -(3 * R / 2) ∈ portInterval m hm a := ⟨le_rfl, by dsimp [R]; linarith [portRadius_pos m hm a]⟩
  have hU : 3 * R / 2 ∈ portInterval m hm a := ⟨by dsimp [R]; linarith [portRadius_pos m hm a], le_rfl⟩
  obtain ⟨δL, hδL, hL'⟩ := Metric.eventually_nhds_iff.mp (portSource_germ_eq m hm a _ hL)
  obtain ⟨δU, hδU, hU'⟩ := Metric.eventually_nhds_iff.mp (portSource_germ_eq m hm a _ hU)
  let δ := min δL (min δU (R / 4))
  have hd : 0 < δ := lt_min hδL (lt_min hδU (by positivity))
  have hdL : δ ≤ δL := min_le_left _ _
  have hdU : δ ≤ δU := (min_le_right _ _).trans (min_le_left _ _)
  have hdR : δ ≤ R / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hd, by dsimp [R] at *; linarith, ?_⟩
  intro y hy
  by_cases hl : y < -(3 * R / 2)
  · apply hL'
    rw [Real.dist_eq]
    apply abs_lt.mpr
    constructor <;> linarith [hy.1]
  · by_cases hu : 3 * R / 2 < y
    · apply hU'
      rw [Real.dist_eq]
      apply abs_lt.mpr
      constructor <;> linarith [hy.2]
    · exact portSource_closed_eq m hm a y ⟨le_of_not_gt hl, le_of_not_gt hu⟩

/-- Chosen only from the proved actual source padding. -/
def paddingRadius (m : ℕ) (hm : 0 < m) (a : Fin 4) : ℝ :=
  (exists_port_padding m hm a).choose

def portLower (m : ℕ) (hm : 0 < m) (a : Fin 4) : ℝ :=
  -(3 * portRadius m hm a / 2) - paddingRadius m hm a

def portUpper (m : ℕ) (hm : 0 < m) (a : Fin 4) : ℝ :=
  3 * portRadius m hm a / 2 + paddingRadius m hm a

def portNeighborhood (m : ℕ) (hm : 0 < m) (a : Fin 4) : Set ℝ :=
  Ioo (portLower m hm a) (portUpper m hm a)

theorem paddingRadius_pos (m : ℕ) (hm : 0 < m) (a : Fin 4) : 0 < paddingRadius m hm a :=
  (exists_port_padding m hm a).choose_spec.1

theorem paddingRadius_lt (m : ℕ) (hm : 0 < m) (a : Fin 4) : paddingRadius m hm a < portRadius m hm a / 2 :=
  (exists_port_padding m hm a).choose_spec.2.1

theorem portNeighborhood_isOpen (m : ℕ) (hm : 0 < m) (a : Fin 4) : IsOpen (portNeighborhood m hm a) := isOpen_Ioo

theorem portInterval_subset_neighborhood (m : ℕ) (hm : 0 < m) (a : Fin 4) :
    portInterval m hm a ⊆ portNeighborhood m hm a := by
  intro y hy
  have hd := paddingRadius_pos m hm a
  constructor <;> dsimp [portLower, portUpper] <;> linarith [hy.1, hy.2]

theorem portNeighborhood_subset_radius (m : ℕ) (hm : 0 < m) (a : Fin 4) :
    portNeighborhood m hm a ⊆ Ioo (-2 * portRadius m hm a) (2 * portRadius m hm a) := by
  intro y hy
  have hd := paddingRadius_lt m hm a
  dsimp [portNeighborhood, portLower, portUpper] at hy
  constructor <;> linarith [hy.1, hy.2]

theorem zero_mem_portNeighborhood (m : ℕ) (hm : 0 < m) (a : Fin 4) : 0 ∈ portNeighborhood m hm a := by
  apply portInterval_subset_neighborhood
  constructor <;> linarith [portRadius_pos m hm a]

/-- Actual equality on one padded open interval, including both end germs. -/
theorem portSource_eq (m : ℕ) (hm : 0 < m) (a : Fin 4) (y : ℝ) (hy : y ∈ portNeighborhood m hm a) :
    spatialCurve m hm (portSource m hm a y) = portGraph m hm a y :=
  (exists_port_padding m hm a).choose_spec.2.2 y hy

/-- The literal y-coordinate proves injection on the whole padded interval. -/
theorem portSource_injOn (m : ℕ) (hm : 0 < m) (a : Fin 4) : InjOn (portSource m hm a) (portNeighborhood m hm a) := by
  intro y hy w hw he
  have h := congrArg (fun z => spatialCurve m hm z 1) he
  rw [portSource_eq m hm a y hy, portSource_eq m hm a w hw] at h
  change portY m hm a + y = portY m hm a + w at h
  exact add_left_cancel h

theorem capClock_deriv_pos (m : ℕ) (hm : 0 < m) (a : Fin 4) (y : ℝ) :
    0 < deriv (capArcClock m (portDart m hm a) : ℝ → ℝ) y :=
  RegularArcClock.arcClock_deriv_pos _ _ _ _ _ y

theorem portAngle_smooth (m : ℕ) (hm : 0 < m) (a : Fin 4) : ContDiff ℝ ∞ (portAngle m hm a) :=
  contDiff_const.mul (contDiff_const.add ((capArcClock m (portDart m hm a)).contMDiff.contDiff.comp
    (contDiff_id.div_const _)))

def angularSpeed (m : ℕ) (hm : 0 < m) (a : Fin 4) (y : ℝ) : ℝ :=
  omega m hm * deriv (capArcClock m (portDart m hm a) : ℝ → ℝ) (portParameter m hm a y) / portDirection m hm a

theorem portAngle_hasDerivAt (m : ℕ) (hm : 0 < m) (a : Fin 4) (y : ℝ) :
    HasDerivAt (portAngle m hm a) (angularSpeed m hm a y) y := by
  have hC := (((capArcClock m (portDart m hm a)).contMDiff.contDiff).differentiable (by simp)
    (portParameter m hm a y)).hasDerivAt
  have h := (hasDerivAt_const y ((data m hm).clock (portIndex a).val)).add
    (hC.comp y ((hasDerivAt_id y).div_const (portDirection m hm a)))
  convert! h.const_mul (omega m hm) using 1
  dsimp [angularSpeed]
  ring

theorem angularSpeed_ne_zero (m : ℕ) (hm : 0 < m) (a : Fin 4) (y : ℝ) : angularSpeed m hm a y ≠ 0 :=
  div_ne_zero (mul_ne_zero (omega_pos m hm).ne' (capClock_deriv_pos m hm a _).ne') (portDirection_ne_zero m hm a)

/-- Literal Euclidean boundary coordinates of the actual circle source. -/
theorem circlePoint_portSource (m : ℕ) (hm : 0 < m) (a : Fin 4) (y : ℝ) :
    circlePoint (portSource m hm a y) = Real.cos (portAngle m hm a y) • basis2 0 + Real.sin (portAngle m hm a y) • basis2 1 := by
  ext i
  fin_cases i
  · simp [circlePoint, KnotBoundaryTorus.circleCoordinates_eq_re_im, portSource, basis2]
  · simp [circlePoint, KnotBoundaryTorus.circleCoordinates_eq_re_im, portSource, basis2]

/-- Actual radial source collar; v is the inward radius coordinate. -/
def sourceCollar (m : ℕ) (hm : 0 < m) (a : Fin 4) (p : ℝ × ℝ) : E2 :=
  (1 - p.2) • circlePoint (portSource m hm a p.1)

theorem sourceCollar_smooth (m : ℕ) (hm : 0 < m) (a : Fin 4) : ContDiff ℝ ∞ (sourceCollar m hm a) := by
  have hA : ContDiff ℝ ∞ (fun p : ℝ × ℝ => portAngle m hm a p.1) :=
    (portAngle_smooth m hm a).comp contDiff_fst
  have hp : ContDiff ℝ ∞ (fun p : ℝ × ℝ => circlePoint (portSource m hm a p.1)) := by
    simp_rw [circlePoint_portSource]
    exact (hA.cos.smul contDiff_const).add (hA.sin.smul contDiff_const)
  exact (contDiff_const.sub contDiff_snd).smul hp

@[simp] theorem sourceCollar_zero (m : ℕ) (hm : 0 < m) (a : Fin 4) (y : ℝ) :
    sourceCollar m hm a (y, 0) = circlePoint (portSource m hm a y) := by simp [sourceCollar]

theorem sourceCollar_norm (m : ℕ) (hm : 0 < m) (a : Fin 4) (p : ℝ × ℝ) :
    ‖sourceCollar m hm a p‖ = |1 - p.2| := by simp [sourceCollar, norm_smul]

/-- Explicit open-extension margin, fixed by the actual Mobius parameter. -/
def collarMargin (m : ℕ) (hm : 0 < m) : ℝ :=
  (1 - |boostCos m hm|) / (2 * (1 + |boostCos m hm|))

def collarStrip (m : ℕ) (hm : 0 < m) : Set (ℝ × ℝ) :=
  {p | |p.2| < collarMargin m hm}

theorem collarMargin_pos (m : ℕ) (hm : 0 < m) : 0 < collarMargin m hm := by
  have hk := CircleMobius.parameter_abs_lt _ _ (boost_coordinates_sq m hm) (boostSin_pos m hm)
  exact div_pos (sub_pos.mpr hk) (by positivity)

theorem collarMargin_le_half (m : ℕ) (hm : 0 < m) : collarMargin m hm ≤ 1 / 2 := by
  unfold collarMargin
  apply (div_le_iff₀ (by positivity : 0 < 2 * (1 + |boostCos m hm|))).mpr
  nlinarith [abs_nonneg (boostCos m hm)]

theorem collarStrip_isOpen (m : ℕ) (hm : 0 < m) : IsOpen (collarStrip m hm) := by
  exact isOpen_lt (continuous_snd.abs) continuous_const

theorem sourceCollar_radius_pos (m : ℕ) (hm : 0 < m) (p : ℝ × ℝ) (hp : p ∈ collarStrip m hm) : 0 < 1 - p.2 := by
  change |p.2| < collarMargin m hm at hp
  have h := (abs_lt.mp hp).2
  linarith [collarMargin_le_half m hm]

theorem sourceCollar_mem_extensionDomain (m : ℕ) (hm : 0 < m) (a : Fin 4) (p : ℝ × ℝ)
    (hp : p ∈ collarStrip m hm) : sourceCollar m hm a p ∈ extensionDomain m hm := by
  let c := boostCos m hm
  let q := DiskMobius.rotation (Circle.exp (-beta m hm)) (sourceCollar m hm a p)
  have hc : |c| < 1 := CircleMobius.parameter_abs_lt _ _ (boost_coordinates_sq m hm) (boostSin_pos m hm)
  have hmarg : collarMargin m hm * (1 + |c|) = (1 - |c|) / 2 := by
    dsimp [collarMargin, c]
    field_simp
  have hn : ‖q‖ < 1 + collarMargin m hm := by
    dsimp [q]
    rw [DiskMobius.rotation_norm, sourceCollar_norm, abs_of_pos (sourceCollar_radius_pos m hm p hp)]
    change |p.2| < collarMargin m hm at hp
    linarith [(abs_lt.mp hp).1]
  have hcoord : |q 0| ≤ ‖q‖ := by simpa using PiLp.norm_apply_le q (0 : Fin 2)
  have hmul : |c * q 0| < 1 := by
    rw [abs_mul]
    have hle : |c| * |q 0| ≤ |c| * (1 + collarMargin m hm) :=
      mul_le_mul_of_nonneg_left (hcoord.trans hn.le) (abs_nonneg c)
    nlinarith [abs_nonneg c, collarMargin_pos m hm]
  change 0 < 1 - c * q 0
  linarith [le_abs_self (c * q 0)]

theorem sourceCollar_mem_closedD2_iff (m : ℕ) (hm : 0 < m) (a : Fin 4) (p : ℝ × ℝ)
    (hp : p ∈ collarStrip m hm) : sourceCollar m hm a p ∈ closedD2 ↔ 0 ≤ p.2 := by
  rw [show sourceCollar m hm a p ∈ closedD2 ↔ ‖sourceCollar m hm a p‖ ≤ 1 by simp [closedD2]]
  rw [sourceCollar_norm, abs_of_pos (sourceCollar_radius_pos m hm p hp)]
  constructor <;> intro h <;> linarith

theorem sourceCollar_mem_interiorD2_iff (m : ℕ) (hm : 0 < m) (a : Fin 4) (p : ℝ × ℝ)
    (hp : p ∈ collarStrip m hm) : sourceCollar m hm a p ∈ interiorD2 ↔ 0 < p.2 := by
  rw [show sourceCollar m hm a p ∈ interiorD2 ↔ ‖sourceCollar m hm a p‖ < 1 by simp [interiorD2]]
  rw [sourceCollar_norm, abs_of_pos (sourceCollar_radius_pos m hm p hp)]
  constructor <;> intro h <;> linarith

/-- The actual polar differential, in fixed real product coordinates. -/
theorem sourceCollar_fderiv_apply (m : ℕ) (hm : 0 < m) (a : Fin 4) (p w : ℝ × ℝ) :
    fderiv ℝ (sourceCollar m hm a) p w =
      (-(1 - p.2) * angularSpeed m hm a p.1 * Real.sin (portAngle m hm a p.1) * w.1 -
        w.2 * Real.cos (portAngle m hm a p.1)) • basis2 0 +
      ((1 - p.2) * angularSpeed m hm a p.1 * Real.cos (portAngle m hm a p.1) * w.1 -
        w.2 * Real.sin (portAngle m hm a p.1)) • basis2 1 := by
  let g : ℝ → E2 := fun y => Real.cos (portAngle m hm a y) • basis2 0 + Real.sin (portAngle m hm a y) • basis2 1
  have hA := portAngle_hasDerivAt m hm a p.1
  have hg := (hA.cos.smul_const (basis2 0)).add (hA.sin.smul_const (basis2 1))
  have hfg := hg.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have hs := (hasFDerivAt_const (1 : ℝ) p).sub (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have h := hs.smul hfg
  have hfun : (fun q : ℝ × ℝ => (1 - q.2) • g q.1) = sourceCollar m hm a := by
    funext q
    simp only [sourceCollar, circlePoint_portSource, g]
  change HasFDerivAt (fun q : ℝ × ℝ => (1 - q.2) • g q.1) _ p at h
  rw [hfun] at h
  rw [h.fderiv]
  ext i
  fin_cases i <;> simp [ContinuousLinearMap.fst, ContinuousLinearMap.snd, basis2] <;> ring

/-- Rank two on the full two-sided collar, from nonzero actual angular speed. -/
theorem sourceCollar_fderiv_injective (m : ℕ) (hm : 0 < m) (a : Fin 4) (p : ℝ × ℝ)
    (hp : p ∈ collarStrip m hm) : Injective (fderiv ℝ (sourceCollar m hm a) p) := by
  have hker : ∀ w : ℝ × ℝ, fderiv ℝ (sourceCollar m hm a) p w = 0 → w = 0 := by
    intro w hw
    rw [sourceCollar_fderiv_apply] at hw
    have h0 := congrArg (fun z : E2 => z 0) hw
    have h1 := congrArg (fun z : E2 => z 1) hw
    simp [basis2] at h0 h1
    have htrig := Real.sin_sq_add_cos_sq (portAngle m hm a p.1)
    have hw2 : w.2 = 0 := by
      have he : -w.2 * (Real.sin (portAngle m hm a p.1) ^ 2 + Real.cos (portAngle m hm a p.1) ^ 2) = 0 := by
        linear_combination Real.cos (portAngle m hm a p.1) * h0 + Real.sin (portAngle m hm a p.1) * h1
      rw [htrig, mul_one] at he
      linarith
    have he : (1 - p.2) * angularSpeed m hm a p.1 * w.1 = 0 := by
      rw [hw2] at h0 h1
      have hex : (1 - p.2) * angularSpeed m hm a p.1 * w.1 *
          (Real.sin (portAngle m hm a p.1) ^ 2 + Real.cos (portAngle m hm a p.1) ^ 2) = 0 := by
        linear_combination -Real.sin (portAngle m hm a p.1) * h0 + Real.cos (portAngle m hm a p.1) * h1
      simpa only [htrig, mul_one] using hex
    have hw1 : w.1 = 0 := (mul_eq_zero.mp he).resolve_left
      (mul_ne_zero (sourceCollar_radius_pos m hm p hp).ne' (angularSpeed_ne_zero m hm a p.1))
    exact Prod.ext hw1 hw2
  intro v w hvw
  apply sub_eq_zero.mp
  apply hker
  rw [map_sub, hvw, sub_self]
/-- Literal port normal coordinates; the sign is an actual strandSign. -/
def frame (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (p : Space) : Space :=
  ![portX m hm a (p 0) + strandSign side * p 1, portY m hm a + p 0, p 2]

def frameInverse (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (p : Space) : Space :=
  ![p 1 - portY m hm a, strandSign side * (p 0 - portX m hm a (p 1 - portY m hm a)), p 2]

theorem portX_smooth (m : ℕ) (hm : 0 < m) (a : Fin 4) : ContDiff ℝ ∞ (portX m hm a) :=
  contDiff_pi.mp (actualCap_smooth m _ _) 0

theorem frame_smooth (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) : ContDiff ℝ ∞ (frame m hm a side) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [frame]
  · exact ((portX_smooth m hm a).comp (contDiff_apply ℝ ℝ 0)).add (contDiff_const.mul (contDiff_apply ℝ ℝ 1))
  · exact contDiff_const.add (contDiff_apply ℝ ℝ 0)
  · exact contDiff_apply ℝ ℝ 2

theorem frameInverse_smooth (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) : ContDiff ℝ ∞ (frameInverse m hm a side) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [frameInverse]
  · exact (contDiff_apply ℝ ℝ 1).sub contDiff_const
  · exact contDiff_const.mul ((contDiff_apply ℝ ℝ 0).sub ((portX_smooth m hm a).comp ((contDiff_apply ℝ ℝ 1).sub contDiff_const)))
  · exact contDiff_apply ℝ ℝ 2

@[simp] theorem frame_frameInverse (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (p : Space) :
    frame m hm a side (frameInverse m hm a side p) = p := by
  fin_cases side <;> ext i <;> fin_cases i <;> simp [frame, frameInverse, strandSign]
@[simp] theorem frameInverse_frame (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (p : Space) :
    frameInverse m hm a side (frame m hm a side p) = p := by
  fin_cases side <;> ext i <;> fin_cases i <;> simp [frame, frameInverse, strandSign]
theorem frameInverse_fderiv_injective (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (p : Space) :
    Injective (fderiv ℝ (frameInverse m hm a side) p) := by
  have hf := (frame_smooth m hm a side).differentiable (by simp) (frameInverse m hm a side p)
  have hi := (frameInverse_smooth m hm a side).differentiable (by simp) p
  have h := hf.hasFDerivAt.comp p hi.hasFDerivAt
  have he : (fun q => frame m hm a side (frameInverse m hm a side q)) = id := by funext q; exact frame_frameInverse m hm a side q
  change HasFDerivAt (fun q => frame m hm a side (frameInverse m hm a side q)) _ p at h
  rw [he] at h
  have hL := h.unique (hasFDerivAt_id p)
  intro v w hvw
  have hz := congrArg (fderiv ℝ (frame m hm a side) (frameInverse m hm a side p)) hvw
  change ((fderiv ℝ (frame m hm a side) (frameInverse m hm a side p)).comp (fderiv ℝ (frameInverse m hm a side) p)) v =
    ((fderiv ℝ (frame m hm a side) (frameInverse m hm a side p)).comp (fderiv ℝ (frameInverse m hm a side) p)) w at hz
  rw [hL] at hz
  exact hz

/-- The actual filled collar, written in the explicit port coordinates. -/
def coordinateSurface (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (p : ℝ × ℝ) : Space :=
  frameInverse m hm a side (ambientFilling m hm (sourceCollar m hm a p))

def coordinateDomain (m : ℕ) (hm : 0 < m) (a : Fin 4) : Set (ℝ × ℝ) :=
  sourceCollar m hm a ⁻¹' extensionDomain m hm

theorem coordinateDomain_isOpen (m : ℕ) (hm : 0 < m) (a : Fin 4) : IsOpen (coordinateDomain m hm a) :=
  (extensionDomain_isOpen m hm).preimage (sourceCollar_smooth m hm a).continuous

theorem collarStrip_subset_coordinateDomain (m : ℕ) (hm : 0 < m) (a : Fin 4) :
    collarStrip m hm ⊆ coordinateDomain m hm a := fun p hp => sourceCollar_mem_extensionDomain m hm a p hp

theorem coordinateSurface_smooth_on_domain (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) :
    ContDiffOn ℝ ∞ (coordinateSurface m hm a side) (coordinateDomain m hm a) :=
  (frameInverse_smooth m hm a side).comp_contDiffOn
    ((ambientFilling_smooth_on_domain m hm).comp (sourceCollar_smooth m hm a).contDiffOn (fun _ hp => hp))

theorem coordinateSurface_fderiv_injective (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (p : ℝ × ℝ)
    (hp : p ∈ collarStrip m hm) : Injective (fderiv ℝ (coordinateSurface m hm a side) p) := by
  have hc := (sourceCollar_smooth m hm a).differentiable (by simp) p
  have hpU := sourceCollar_mem_extensionDomain m hm a p hp
  have hF := ((ambientFilling_smooth_on_domain m hm).contDiffAt ((extensionDomain_isOpen m hm).mem_nhds hpU)).differentiableAt (by simp)
  have hQ := (frameInverse_smooth m hm a side).differentiable (by simp) (ambientFilling m hm (sourceCollar m hm a p))
  change Injective (fderiv ℝ (frameInverse m hm a side ∘ (ambientFilling m hm ∘ sourceCollar m hm a)) p)
  rw [fderiv_comp p hQ (hF.comp p hc), fderiv_comp p hF hc]
  exact (frameInverse_fderiv_injective m hm a side _).comp
    ((ambientFilling_fderiv_injective m hm _ hpU).comp (sourceCollar_fderiv_injective m hm a p hp))

/-- Literal actual boundary equality on the whole padded cap. -/
theorem coordinateSurface_boundary (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (y : ℝ)
    (hy : y ∈ portNeighborhood m hm a) : coordinateSurface m hm a side (y, 0) = ![y, 0, 0] := by
  have hB : ambientFilling m hm (circlePoint (portSource m hm a y)) = spatialCurve m hm (portSource m hm a y) :=
    diskFilling_boundary m hm _
  rw [coordinateSurface, sourceCollar_zero, hB, portSource_eq m hm a y hy]
  simp [frameInverse, portGraph]

/-- The first derivative column is computed from actual identical boundary germs. -/
theorem coordinateSurface_fderiv_y (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (y : ℝ)
    (hy : y ∈ portNeighborhood m hm a) : fderiv ℝ (coordinateSurface m hm a side) (y, 0) (1, 0) = ![1, 0, 0] := by
  have hp : (y, (0 : ℝ)) ∈ collarStrip m hm := by change |(0 : ℝ)| < collarMargin m hm; simpa using collarMargin_pos m hm
  have hf := ((coordinateSurface_smooth_on_domain m hm a side).contDiffAt
    ((coordinateDomain_isOpen m hm a).mem_nhds (collarStrip_subset_coordinateDomain m hm a hp))).differentiableAt (by simp)
  have hpath := (hasDerivAt_id y).prodMk (hasDerivAt_const y (0 : ℝ))
  have hc := hf.hasFDerivAt.comp_hasDerivAt y hpath
  have he : (fun w => coordinateSurface m hm a side (w, 0)) =ᶠ[𝓝 y] (fun w => ![w, 0, 0]) := by
    filter_upwards [(portNeighborhood_isOpen m hm a).mem_nhds hy] with w hw
    exact coordinateSurface_boundary m hm a side w hw
  have hline : HasDerivAt (fun w : ℝ => (![w, 0, 0] : Space)) ![1, 0, 0] y := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa using! hasDerivAt_id y
    · simpa using hasDerivAt_const y (0 : ℝ)
    · simpa using hasDerivAt_const y (0 : ℝ)
  exact hc.unique (hline.congr_of_eventuallyEq he)

/-- The actual radial derivative column in port coordinates. -/
def radialColumn (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (y : ℝ) : Space :=
  fderiv ℝ (coordinateSurface m hm a side) (y, 0) (0, 1)

/-- Projection of the actual radial derivative to the fixed normal plane. -/
def normalPair (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (y : ℝ) : E2 :=
  radialColumn m hm a side y 1 • basis2 0 + radialColumn m hm a side y 2 • basis2 1

@[simp] theorem normalPair_zero_coordinate (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (y : ℝ) :
    normalPair m hm a side y 0 = radialColumn m hm a side y 1 := by simp [normalPair, basis2]

@[simp] theorem normalPair_one_coordinate (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (y : ℝ) :
    normalPair m hm a side y 1 = radialColumn m hm a side y 2 := by simp [normalPair, basis2]

theorem normalPair_ne_zero (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (y : ℝ)
    (hy : y ∈ portNeighborhood m hm a) : normalPair m hm a side y ≠ 0 := by
  intro he
  have ha := congrArg (fun z : E2 => z 0) he
  have hb := congrArg (fun z : E2 => z 1) he
  simp only [normalPair_zero_coordinate, normalPair_one_coordinate, PiLp.zero_apply] at ha hb
  have hp : (y, (0 : ℝ)) ∈ collarStrip m hm := by change |(0 : ℝ)| < collarMargin m hm; simpa using collarMargin_pos m hm
  have hcol : fderiv ℝ (coordinateSurface m hm a side) (y, 0) (0, 1) =
      fderiv ℝ (coordinateSurface m hm a side) (y, 0) (radialColumn m hm a side y 0, 0) := by
    have hv : (radialColumn m hm a side y 0, (0 : ℝ)) = radialColumn m hm a side y 0 • ((1, 0) : ℝ × ℝ) := by simp
    rw [hv, map_smul, coordinateSurface_fderiv_y m hm a side y hy]
    change radialColumn m hm a side y = radialColumn m hm a side y 0 • ![1, 0, 0]
    ext i
    fin_cases i
    · simp
    · simpa using ha
    · simpa using hb
  have heq := coordinateSurface_fderiv_injective m hm a side (y, 0) hp hcol
  have hz := congrArg Prod.snd heq
  norm_num at hz

theorem radialColumn_smooth (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) :
    ContDiff ℝ ∞ (radialColumn m hm a side) := by
  have hD := (coordinateSurface_smooth_on_domain m hm a side).fderiv_of_isOpen
    (coordinateDomain_isOpen m hm a) (m := ∞) (by simp)
  have hmaps : MapsTo (fun y : ℝ => (y, (0 : ℝ))) univ (coordinateDomain m hm a) := by
    intro y _
    apply collarStrip_subset_coordinateDomain m hm a
    change |(0 : ℝ)| < collarMargin m hm
    simpa using collarMargin_pos m hm
  have hline : ContDiff ℝ ∞ (fun y : ℝ => (y, (0 : ℝ))) := contDiff_id.prodMk contDiff_const
  rw [← contDiffOn_univ]
  exact (hD.comp hline.contDiffOn hmaps).clm_apply contDiffOn_const

theorem normalPair_smooth (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) :
    ContDiff ℝ ∞ (normalPair m hm a side) :=
  ((contDiff_apply ℝ ℝ 1).comp (radialColumn_smooth m hm a side)).smul contDiff_const |>.add
    (((contDiff_apply ℝ ℝ 2).comp (radialColumn_smooth m hm a side)).smul contDiff_const)

/-- The frozen angle theorem is instantiated with the actual nonzero pair. -/
theorem exists_port_normal_angle (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ (portNeighborhood m hm a) ∧
      θ 0 = Complex.arg (SmoothPlaneAngleLift.complexCoordinates (normalPair m hm a side 0)) ∧
      ∀ y ∈ portNeighborhood m hm a,
        Real.cos (θ y) = normalPair m hm a side y 0 / ‖normalPair m hm a side y‖ ∧
        Real.sin (θ y) = normalPair m hm a side y 1 / ‖normalPair m hm a side y‖ ∧
        HasDerivAt θ (SmoothPlaneAngleLift.angularVelocity (normalPair m hm a side) y) y :=
  SmoothPlaneAngleLift.exists_smooth_angle_lift _ _ _ _ (normalPair_smooth m hm a side).contDiffOn
    (normalPair_ne_zero m hm a side) (zero_mem_portNeighborhood m hm a)

/-- An actual selected smooth angle, with no assumed rotation certificate. -/
def normalAngle (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) : ℝ → ℝ :=
  (exists_port_normal_angle m hm a side).choose

theorem normalAngle_smooth (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) :
    ContDiffOn ℝ ∞ (normalAngle m hm a side) (portNeighborhood m hm a) :=
  (exists_port_normal_angle m hm a side).choose_spec.1

theorem normalAngle_initial (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) :
    normalAngle m hm a side 0 = Complex.arg (SmoothPlaneAngleLift.complexCoordinates (normalPair m hm a side 0)) :=
  (exists_port_normal_angle m hm a side).choose_spec.2.1

theorem normalAngle_cos (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (y : ℝ)
    (hy : y ∈ portNeighborhood m hm a) :
    Real.cos (normalAngle m hm a side y) = normalPair m hm a side y 0 / ‖normalPair m hm a side y‖ :=
  ((exists_port_normal_angle m hm a side).choose_spec.2.2 y hy).1

theorem normalAngle_sin (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (y : ℝ)
    (hy : y ∈ portNeighborhood m hm a) :
    Real.sin (normalAngle m hm a side y) = normalPair m hm a side y 1 / ‖normalPair m hm a side y‖ :=
  ((exists_port_normal_angle m hm a side).choose_spec.2.2 y hy).2.1

theorem normalAngle_hasDerivAt (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (y : ℝ)
    (hy : y ∈ portNeighborhood m hm a) :
    HasDerivAt (normalAngle m hm a side) (SmoothPlaneAngleLift.angularVelocity (normalPair m hm a side) y) y :=
  ((exists_port_normal_angle m hm a side).choose_spec.2.2 y hy).2.2

/-- Actual normalization on the entire padded port, with the fixed normal order. -/
theorem normalAngle_rotates_pair (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (y : ℝ)
    (hy : y ∈ portNeighborhood m hm a) :
    DiskMobius.rotation (Circle.exp (-normalAngle m hm a side y)) (normalPair m hm a side y) =
      Real.sqrt ((normalPair m hm a side y 0) ^ 2 + (normalPair m hm a side y 1) ^ 2) • basis2 0 :=
  SmoothPlaneAngleLift.angle_rotation_normalizes _ (normalPair_ne_zero m hm a side y hy) _
    (normalAngle_cos m hm a side y hy) (normalAngle_sin m hm a side y hy)

/-- The cap direction determines the sign of its actual angular clock. -/
theorem portDirection_mul_angularSpeed_pos (m : ℕ) (hm : 0 < m) (a : Fin 4) (y : ℝ) :
    0 < portDirection m hm a * angularSpeed m hm a y := by
  have he : portDirection m hm a * angularSpeed m hm a y =
      omega m hm * deriv (capArcClock m (portDart m hm a) : ℝ → ℝ) (portParameter m hm a y) := by
    unfold angularSpeed
    field_simp [portDirection_ne_zero m hm a]
  rw [he]
  exact mul_pos (omega_pos m hm) (capClock_deriv_pos m hm a _)

/-- Actual source domain retaining every point of the full padded cap. -/
def portCollarDomain (m : ℕ) (hm : 0 < m) (a : Fin 4) : Set (ℝ × ℝ) :=
  portNeighborhood m hm a ×ˢ Ioo (-collarMargin m hm) (collarMargin m hm)

theorem portCollarDomain_isOpen (m : ℕ) (hm : 0 < m) (a : Fin 4) : IsOpen (portCollarDomain m hm a) :=
  (portNeighborhood_isOpen m hm a).prod isOpen_Ioo

theorem portCollarDomain_subset_strip (m : ℕ) (hm : 0 < m) (a : Fin 4) :
    portCollarDomain m hm a ⊆ collarStrip m hm := fun _ hp => abs_lt.mpr hp.2

/-- The whole padded collar is injective, by radius and actual source injection. -/
theorem sourceCollar_injOn (m : ℕ) (hm : 0 < m) (a : Fin 4) :
    InjOn (sourceCollar m hm a) (portCollarDomain m hm a) := by
  intro p hp q hq he
  have hps := portCollarDomain_subset_strip m hm a hp
  have hqs := portCollarDomain_subset_strip m hm a hq
  have hn := congrArg norm he
  rw [sourceCollar_norm, sourceCollar_norm,
    abs_of_pos (sourceCollar_radius_pos m hm p hps), abs_of_pos (sourceCollar_radius_pos m hm q hqs)] at hn
  have hv : p.2 = q.2 := by linarith
  have hsm : (1 - p.2) • circlePoint (portSource m hm a p.1) = (1 - p.2) • circlePoint (portSource m hm a q.1) := by
    simpa only [sourceCollar, hv] using he
  have hc : circlePoint (portSource m hm a p.1) = circlePoint (portSource m hm a q.1) :=
    smul_right_injective E2 (sourceCollar_radius_pos m hm p hps).ne' hsm
  have hs := KnotBoundaryTorus.circleCoordinates_injective hc
  exact Prod.ext (portSource_injOn m hm a hp.1 hq.1 hs) hv

/-- Slot seven is the actual final cap, whose padded germ uses the wrap seam. -/
@[simp] theorem portIndex_three : portIndex 3 = (7 : Fin 8) := rfl

/-- Nonzero normal pair on the entire original closed cap, with either actual sign. -/
theorem fullCap_normalPair_ne_zero (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (y : ℝ)
    (hy : y ∈ portInterval m hm a) : normalPair m hm a side y ≠ 0 :=
  normalPair_ne_zero m hm a side y (portInterval_subset_neighborhood m hm a hy)

/-- Actual angle normalization retains the whole closed attachment interval. -/
theorem fullCap_normalAngle_rotates_pair (m : ℕ) (hm : 0 < m) (a : Fin 4) (side : Fin 2) (y : ℝ)
    (hy : y ∈ portInterval m hm a) :
    DiskMobius.rotation (Circle.exp (-normalAngle m hm a side y)) (normalPair m hm a side y) =
      Real.sqrt ((normalPair m hm a side y 0) ^ 2 + (normalPair m hm a side y 1) ^ 2) • basis2 0 :=
  normalAngle_rotates_pair m hm a side y (portInterval_subset_neighborhood m hm a hy)

end KnotHolonomy.Family.DoubleTwistSeifertGlobalPortSources