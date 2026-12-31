import KnotHolonomy.ProofExecution20261018.Task0302Cap02

/-! Bounded actual first-boundary clock coverage and its original-normal
regional Gauss consumers. No whole-circle range replacement is used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.BoundaryCover
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap TargetSeifertPairing
open KnotHolonomy.Geometry KnotHolonomy.Family
open KnotHolonomy.Unknotting.DiagramEquivalence
open OrientedCrossingSmoothing OrientedSmoothingClockOrder
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface
open DoubleTwistSeifertCircles DoubleTwistSeifertSourcePieces DoubleTwistSeifertPermutation
open DoubleTwistSeifertGlobalBridgeCut DoubleTwistSeifertGlobalFilling
open DoubleTwistSeifertGlobalPortSources DoubleTwistSeifertCarrierEndTrimming
open DoubleTwistSeifertNegativeBowl DoubleTwistSeifertOuterPlanarCarrier
open CapShearRemoval BoundaryGauss BowlConnector StemRemoval
variable (m : ℕ) (hm : 0 < m)

private def covered (w : PositiveCarrier m hm) : Prop :=
  (fun j : Fin 2 => (w : DoubleTwistSeifertPositiveBandSurface.Space) j.castSucc) ∈
    outerOldImage m hm 1 ∪ outerOldImage m hm 2 ∨
  ∃ a : Fin 4, (a = 0 ∨ a = 1 ∨ a = 2) ∧ ∃ y : ℝ,
    y ∈ Icc (-3 * endRadius m hm a / 2) (3 * endRadius m hm a / 2) ∧
    w = bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm a y))

private theorem boundary_projection (z : Circle) :
    (fun j : Fin 2 => (bowlInclusion m hm (bowlBoundaryCircle m hm z) :
      DoubleTwistSeifertPositiveBandSurface.Space) j.castSucc) = actualSeifertCircle m hm none z := by
  change PlanarLift.projection (bowlBoundaryCircle m hm z :
    DoubleTwistSeifertNegativeBowl.Space) = _
  rw [bowlBoundaryCircle_ambient, PlanarLift.projection_lift]

private theorem piece_coordinates (i : Fin 8) (v : ℝ)
    (hv : v ∈ Icc 0 ((data m hm).length i)) :
    actualSeifertCircle m hm none
      (Circle.exp (omega m hm * ((data m hm).clock i.val + v))) =
    EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2) ((data m hm).arc i v) := by
  have he := congrArg (fun q : EuclideanSpace ℝ (Fin 2) =>
      EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2) q)
    ((data m hm).circleCurve_scaled_exp_arc i v hv)
  simpa only [actualSeifertCircle, Function.comp_apply, euclideanCircle,
    planeCoordinatesDiffeomorph_apply, omega] using he

private theorem old_piece_covered (a : Fin 4) (ha : a = 1 ∨ a = 2)
    (v : ℝ) (hv : v ∈ Icc 0 ((data m hm).length (finProdFinEquiv (a, (0 : Fin 2))))) :
    covered m hm (bowlInclusion m hm (bowlBoundaryCircle m hm
      (Circle.exp (omega m hm * ((data m hm).clock (finProdFinEquiv (a, (0 : Fin 2))).val + v))))) := by
  have he := piece_coordinates m hm (finProdFinEquiv (a, (0 : Fin 2))) v hv
  rw [data_old_arc] at he
  have hvold : v ∈ Icc 0 (oldArcLength m (globalCycleDart m hm a)) := by
    simpa only [data_old_length] using hv
  have hmem : actualSeifertCircle m hm none
      (Circle.exp (omega m hm * ((data m hm).clock (finProdFinEquiv (a, (0 : Fin 2))).val + v))) ∈
      oldArc m (globalCycleDart m hm a) '' Icc 0 1 := by
    rw [← normalizedOldArc_coordinate_image]
    exact ⟨v, hvold, he.symm⟩
  unfold covered
  left
  rw [boundary_projection]
  rcases ha with rfl | rfl
  · exact Or.inl hmem
  · exact Or.inr hmem

private theorem cap_piece_covered (a : Fin 4) (ha : a = 0 ∨ a = 1 ∨ a = 2)
    (v : ℝ) (hv : v ∈ Icc 0 ((data m hm).length (portIndex a))) :
    covered m hm (bowlInclusion m hm (bowlBoundaryCircle m hm
      (Circle.exp (omega m hm * ((data m hm).clock (portIndex a).val + v))))) := by
  let z := Circle.exp (omega m hm * ((data m hm).clock (portIndex a).val + v))
  have he := piece_coordinates m hm (portIndex a) v hv
  rw [data_port_arc] at he
  have hvcap : v ∈ Icc 0 (capArcLength m (portDart m hm a)) := by
    simpa only [data_port_length] using hv
  have hmem : actualSeifertCircle m hm none z ∈
      capArc m (portDart m hm a) ''
        Icc (-portalTime m (portDart m hm a).1) (portalTime m (portDart m hm a).1) := by
    rw [← normalizedCapArc_coordinate_image]
    exact ⟨v, hvcap, he.symm⟩
  obtain ⟨t, ht, htpoint⟩ := hmem
  let y := portDirection m hm a * t
  have hscale : |portDirection m hm a| * portalTime m (portDart m hm a).1 =
      3 * endRadius m hm a / 2 := by
    have hp := portalTime_scaled_abs m (portDart m hm a).1
    rw [abs_mul, abs_of_pos (portalTime_pos m (portDart m hm a).1)] at hp
    exact hp
  have habs : |y| ≤ 3 * endRadius m hm a / 2 := by
    change |portDirection m hm a * t| ≤ _
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (abs_nonneg _)).trans_eq hscale
  have hy : y ∈ Icc (-3 * endRadius m hm a / 2) (3 * endRadius m hm a / 2) := by
    have hh := abs_le.mp habs
    constructor <;> linarith [hh.1, hh.2]
  have hinterval : y ∈ portInterval m hm a := by
    change -(3 * endRadius m hm a / 2) ≤ y ∧ y ≤ 3 * endRadius m hm a / 2
    exact abs_le.mp habs
  have hparam : portParameter m hm a y = t := by
    change (portDirection m hm a * t) / portDirection m hm a = t
    exact (div_eq_iff (portDirection_ne_zero m hm a)).2 (mul_comm _ _)
  have hgraph : PlanarLift.projection (portGraph m hm a y) =
      actualCap m (portDart m hm a).1
        (capForIncoming m (portDart m hm a).1 (portDart m hm a).2) y := by
    ext j
    fin_cases j <;> rfl
  have hport : actualSeifertCircle m hm none (portSource m hm a y) =
      actualCap m (portDart m hm a).1
        (capForIncoming m (portDart m hm a).1 (portDart m hm a).2) y := by
    have hp := (congrArg PlanarLift.projection (portSource_closed_eq m hm a y hinterval)).trans hgraph
    simpa only [spatialCurve, PlanarLift.projection_lift] using hp
  have hsame : actualSeifertCircle m hm none z =
      actualSeifertCircle m hm none (portSource m hm a y) := by
    calc
      _ = capArc m (portDart m hm a) t := htpoint.symm
      _ = capArc m (portDart m hm a) (portParameter m hm a y) := by rw [hparam]
      _ = actualCap m (portDart m hm a).1
          (capForIncoming m (portDart m hm a).1 (portDart m hm a).2) y := capArc_portParameter m hm a y
      _ = actualSeifertCircle m hm none (portSource m hm a y) := hport.symm
  unfold covered
  right
  refine ⟨a, ha, y, hy, ?_⟩
  apply Subtype.ext
  change (bowlBoundaryCircle m hm z : DoubleTwistSeifertNegativeBowl.Space) =
    (bowlBoundaryCircle m hm (portSource m hm a y) : DoubleTwistSeifertNegativeBowl.Space)
  rw [bowlBoundaryCircle_ambient, bowlBoundaryCircle_ambient]
  change ![(actualSeifertCircle m hm none z) 0, (actualSeifertCircle m hm none z) 1, 0] =
    ![(actualSeifertCircle m hm none (portSource m hm a y)) 0,
      (actualSeifertCircle m hm none (portSource m hm a y)) 1, 0]
  rw [hsame]

private theorem clock_piece_covered (i : Fin 8)
    (hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) (τ : ℝ)
    (hτ : τ ∈ Icc ((data m hm).clock i.val) ((data m hm).clock (i.val + 1))) :
    covered m hm (bowlInclusion m hm (bowlBoundaryCircle m hm (Circle.exp (omega m hm * τ)))) := by
  let v := τ - (data m hm).clock i.val
  have hc : (data m hm).clock (i.val + 1) = (data m hm).clock i.val + (data m hm).length i := by
    rw [(data m hm).clock_succ, (data m hm).lengthAt_eq i.val i.isLt]
  have hv : v ∈ Icc 0 ((data m hm).length i) := by
    dsimp only [v]
    constructor <;> linarith [hτ.1, hτ.2, hc]
  have he : τ = (data m hm).clock i.val + v := by dsimp only [v]; ring
  rw [he]
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact cap_piece_covered m hm 0 (Or.inl rfl) v hv
  · exact old_piece_covered m hm 1 (Or.inl rfl) v hv
  · exact cap_piece_covered m hm 1 (Or.inr (Or.inl rfl)) v hv
  · exact old_piece_covered m hm 2 (Or.inr rfl) v hv
  · exact cap_piece_covered m hm 2 (Or.inr (Or.inr rfl)) v hv

private theorem bounded_clock_covered (τ : ℝ)
    (hτ : τ ∈ Icc ((data m hm).clock 1) ((data m hm).clock 4) ∨
      τ ∈ Icc ((data m hm).clock 3) ((data m hm).clock 6)) :
    covered m hm (bowlInclusion m hm (bowlBoundaryCircle m hm (Circle.exp (omega m hm * τ)))) := by
  rcases hτ with hτ | hτ
  · by_cases h2 : τ ≤ (data m hm).clock 2
    · exact clock_piece_covered m hm 1 (Or.inl rfl) τ ⟨hτ.1, h2⟩
    · by_cases h3 : τ ≤ (data m hm).clock 3
      · exact clock_piece_covered m hm 2 (Or.inr (Or.inl rfl)) τ ⟨(lt_of_not_ge h2).le, h3⟩
      · exact clock_piece_covered m hm 3 (Or.inr (Or.inr (Or.inl rfl))) τ ⟨(lt_of_not_ge h3).le, hτ.2⟩
  · by_cases h4 : τ ≤ (data m hm).clock 4
    · exact clock_piece_covered m hm 3 (Or.inr (Or.inr (Or.inl rfl))) τ ⟨hτ.1, h4⟩
    · by_cases h5 : τ ≤ (data m hm).clock 5
      · exact clock_piece_covered m hm 4 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) τ ⟨(lt_of_not_ge h4).le, h5⟩
      · exact clock_piece_covered m hm 5 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) τ ⟨(lt_of_not_ge h5).le, hτ.2⟩

private theorem portClock_bounds (a : Fin 4) :
    portClock m hm a 0 ∈ Icc ((data m hm).clock (portIndex a).val)
      ((data m hm).clock ((portIndex a).val + 1)) := by
  have hP := portalTime_pos m (portDart m hm a).1
  have hC := (capArcClock_strictMono m (portDart m hm a)).monotone
  have hlo : 0 ≤ capArcClock m (portDart m hm a) 0 := by
    simpa only [capArcClock_base] using hC (show -portalTime m (portDart m hm a).1 ≤ 0 by linarith)
  have hhi : capArcClock m (portDart m hm a) 0 ≤ capArcLength m (portDart m hm a) := hC hP.le
  have hc := (data m hm).clock_succ (portIndex a).val
  rw [(data m hm).lengthAt_eq (portIndex a).val (portIndex a).isLt, data_port_length] at hc
  unfold portClock
  simp only [portParameter, zero_div]
  constructor <;> linarith

private theorem affine_boundary_covered (a b : Fin 4)
    (hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) (u : unitInterval) :
    covered m hm (bowlInclusion m hm (bowlBoundaryCircle m hm (Circle.exp
      ((1 - (u : ℝ)) * portAngle m hm a 0 + (u : ℝ) * portAngle m hm b 0)))) := by
  have harg : (1 - (u : ℝ)) * portAngle m hm a 0 + (u : ℝ) * portAngle m hm b 0 =
      omega m hm * ((1 - (u : ℝ)) * portClock m hm a 0 + (u : ℝ) * portClock m hm b 0) := by
    unfold portAngle
    ring
  rw [harg]
  have h0 := portClock_bounds m hm 0
  have h1 := portClock_bounds m hm 1
  have h2 := portClock_bounds m hm 2
  change (data m hm).clock 1 ≤ portClock m hm 0 0 ∧ portClock m hm 0 0 ≤ (data m hm).clock 2 at h0
  change (data m hm).clock 3 ≤ portClock m hm 1 0 ∧ portClock m hm 1 0 ≤ (data m hm).clock 4 at h1
  change (data m hm).clock 5 ≤ portClock m hm 2 0 ∧ portClock m hm 2 0 ≤ (data m hm).clock 6 at h2
  have hcomb (l r : ℝ) (hlr : l ≤ r) : (1 - (u : ℝ)) * l + (u : ℝ) * r ∈ Icc l r := by
    constructor
    · nlinarith [mul_nonneg u.property.1 (sub_nonneg.mpr hlr)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr u.property.2) (sub_nonneg.mpr hlr)]
  apply bounded_clock_covered m hm
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h01 := h0.2.trans (((data m hm).clock_mono (show 2 ≤ 3 by decide)).trans h1.1)
    have hu := hcomb _ _ h01
    exact Or.inl ⟨h0.1.trans hu.1, hu.2.trans h1.2⟩
  · have h12 := h1.2.trans (((data m hm).clock_mono (show 4 ≤ 5 by decide)).trans h2.1)
    have hu := hcomb _ _ h12
    exact Or.inr ⟨h1.1.trans hu.1, hu.2.trans h2.2⟩

/-- The actual closed boundary clocks of the physical-one loop lie in exactly
these proved regional suppliers; the original two affine clock ranges are retained. -/
theorem boundaryCoreLoop_physicalOne_boundary_cover (s : unitInterval) (hs : boundaryClock s) :
    let w := boundaryCoreLoop m hm (Fin.rev (0 : Fin 2)) s
    (fun j : Fin 2 => (w : DoubleTwistSeifertPositiveBandSurface.Space) j.castSucc) ∈
      outerOldImage m hm 1 ∪ outerOldImage m hm 2 ∨
    ∃ a : Fin 4, (a = 0 ∨ a = 1 ∨ a = 2) ∧ ∃ y : ℝ,
      y ∈ Icc (-3 * endRadius m hm a / 2) (3 * endRadius m hm a / 2) ∧
      w = bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm a y)) := by
  change covered m hm (boundaryCoreLoop m hm 1 s)
  have h00 : physicalEnd (0 : Fin 2) 0 = 1 := by norm_num [physicalEnd, firstCapIndex, lastCapIndex]
  have h10 : physicalEnd (1 : Fin 2) 0 = 2 := by norm_num [physicalEnd, firstCapIndex, lastCapIndex]
  have h11 : physicalEnd (1 : Fin 2) 1 = 0 := by norm_num [physicalEnd, firstCapIndex, lastCapIndex]
  let A := (boundaryArc m hm 0 0 1 0).map (bowlInclusion m hm).continuous
  let C := physicalCorePath m hm 1
  let B := (boundaryArc m hm 1 1 0 0).map (bowlInclusion m hm).continuous
  rcases hs with hs | hs
  · let u : unitInterval := ⟨2 * (s : ℝ), by constructor <;> linarith [s.property.1]⟩
    have he : boundaryCoreLoop m hm 1 s = A u := by
      calc
        _ = (A.trans (C.trans B)).extend (s : ℝ) := ((A.trans (C.trans B)).extend_extends' s).symm
        _ = A.extend (2 * (s : ℝ)) := Path.extend_trans_of_le_half A (C.trans B) hs
        _ = A u := Path.extend_apply A u.property
    rw [he]
    change covered m hm (bowlInclusion m hm (bowlBoundaryCircle m hm (Circle.exp
      ((1 - (u : ℝ)) * portAngle m hm (physicalEnd 0 0) 0 +
        (u : ℝ) * portAngle m hm (physicalEnd 1 0) 0))))
    rw [h00, h10]
    exact affine_boundary_covered m hm 1 2 (Or.inr ⟨rfl, rfl⟩) u
  · let u : unitInterval := ⟨4 * (s : ℝ) - 3, by constructor <;> linarith [s.property.2]⟩
    have he : boundaryCoreLoop m hm 1 s = B u := by
      calc
        _ = (A.trans (C.trans B)).extend (s : ℝ) := ((A.trans (C.trans B)).extend_extends' s).symm
        _ = (C.trans B).extend (2 * (s : ℝ) - 1) :=
          Path.extend_trans_of_half_le A (C.trans B) (by linarith)
        _ = B.extend (2 * (2 * (s : ℝ) - 1) - 1) :=
          Path.extend_trans_of_half_le C B (by linarith)
        _ = B.extend (4 * (s : ℝ) - 3) := by congr 1; ring
        _ = B u := Path.extend_apply B u.property
    rw [he]
    change covered m hm (bowlInclusion m hm (bowlBoundaryCircle m hm (Circle.exp
      ((1 - (u : ℝ)) * portAngle m hm (physicalEnd 1 1) 0 +
        (u : ℝ) * portAngle m hm (physicalEnd 0 0) 0))))
    rw [h11, h00]
    exact affine_boundary_covered m hm 0 1 (Or.inl ⟨rfl, rfl⟩) u

/-- Combine the existing all-small regional consumers at one actual admissible
threshold, with no regional premise remaining in the original residual strip. -/
theorem exists_boundaryClock_actualGauss_avoid :
    ∃ δ : ℝ, ∃ hδ : δ ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm),
      ∃ hδle : δ ≤ 1, ∀ ε (hε : ε ∈ Ioo 0 δ) (s t : unitInterval),
        boundaryClock s → (t : ℝ) ∈ Ioo (1 / 2) (3 / 4) →
        (capShearGaussMap m hm ε ⟨hε.1, lt_trans hε.2 hδ.2⟩
          (le_trans hε.2.le hδle) 1 (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle)) :
          TargetLinkingGaussMap.E3) ≠ r3ToE3 ![0, 0, 1] := by
  obtain ⟨δ1, hδ1, hδ1le, hcap1⟩ := Cap1Collar.exists_cap1_collar_actualGauss_avoid m hm
  obtain ⟨δold, hδold, hδoldle, hold⟩ := OldPerturbation.exists_old_region_actualGauss_avoid m hm
  obtain ⟨δ02, hδ02, hδ02le, hcap02⟩ := Cap02.exists_cap_zero_two_actualGauss_avoid m hm
  let δ := min δ1 (min δold δ02)
  have hδ : δ ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm) :=
    ⟨lt_min hδ1.1 (lt_min hδold.1 hδ02.1), lt_of_le_of_lt (min_le_left _ _) hδ1.2⟩
  have hδle : δ ≤ 1 := (min_le_left _ _).trans hδ1le
  refine ⟨δ, hδ, hδle, ?_⟩
  intro ε hε s t hs ht
  have hε1 : ε ∈ Ioo 0 δ1 := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  have hεold : ε ∈ Ioo 0 δold :=
    ⟨hε.1, lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hε02 : ε ∈ Ioo 0 δ02 :=
    ⟨hε.1, lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_right _ _))⟩
  rcases boundaryCoreLoop_physicalOne_boundary_cover m hm s hs with hw | ⟨a, ha, y, hy, he⟩
  · exact hold ε hεold s t hw ht
  · rcases ha with rfl | rfl | rfl
    · exact hcap02 ε hε02 s t 0 (Or.inl rfl) y hy he ht
    · exact hcap1 ε hε1 s t y hy he ht
    · exact hcap02 ε hε02 s t 2 (Or.inr rfl) y hy he ht

#check boundaryCoreLoop_physicalOne_boundary_cover
#check exists_boundaryClock_actualGauss_avoid
#print axioms boundaryCoreLoop_physicalOne_boundary_cover
#print axioms exists_boundaryClock_actualGauss_avoid
#print boundaryCoreLoop_physicalOne_boundary_cover
#print exists_boundaryClock_actualGauss_avoid
end KnotHolonomy.ProofExecution20261018.Task0302.BoundaryCover
