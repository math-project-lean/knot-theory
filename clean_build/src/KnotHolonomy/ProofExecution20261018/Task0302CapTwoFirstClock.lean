import KnotHolonomy.ProofExecution20261018.Task0302CapTwoGaussBridge

/-! Actual FIRST suffix clocks on the full closed cap2 and a unique coordinate pair
with actual ordered time1 Gauss north witnesses. Clock witnesses are not counted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.CapTwoFirstClock
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface
open DoubleTwistSeifertGlobalPortSources DoubleTwistSeifertGlobalBridgeCut
open DoubleTwistSeifertCircles DoubleTwistSeifertCarrierEndTrimming
open BowlConnector StemRemoval OffDiagonalTenShear CapTwoGaussBridge
variable (m : ℕ) (hm : 0 < m)

private theorem portClock_mem_slot (a : Fin 4) (y : ℝ)
    (hy : y ∈ portInterval m hm a) :
    portClock m hm a y ∈ Icc ((data m hm).clock (portIndex a).val)
      ((data m hm).clock ((portIndex a).val + 1)) := by
  have ht := portParameter_mem m hm a y hy
  have hC := (capArcClock_strictMono m (portDart m hm a)).monotone
  have hlo : 0 ≤ capArcClock m (portDart m hm a) (portParameter m hm a y) := by
    simpa only [capArcClock_base] using hC ht.1
  have hhi : capArcClock m (portDart m hm a) (portParameter m hm a y) ≤
      capArcLength m (portDart m hm a) := hC ht.2
  have hc := (data m hm).clock_succ (portIndex a).val
  rw [(data m hm).lengthAt_eq (portIndex a).val (portIndex a).isLt, data_port_length] at hc
  unfold portClock
  constructor <;> linarith

private theorem physicalZero_suffix_clock (a s : unitInterval)
    (hs : (s : ℝ) = (3 + (a : ℝ)) / 4) :
    boundaryCoreLoop m hm 0 s =
      ((boundaryArc m hm 0 1 0 0).map (bowlInclusion m hm).continuous) a := by
  let A := (boundaryArc m hm 0 0 (0 : Fin 2) 0).map (bowlInclusion m hm).continuous
  let C := physicalCorePath m hm 0
  let B := (boundaryArc m hm 0 1 0 0).map (bowlInclusion m hm).continuous
  have hslo : (3 : ℝ) / 4 ≤ (s : ℝ) := by rw [hs]; linarith [a.property.1]
  change boundaryCoreLoop m hm 0 s = B a
  calc
    _ = (A.trans (C.trans B)).extend (s : ℝ) :=
      ((A.trans (C.trans B)).extend_extends' s).symm
    _ = (C.trans B).extend (2 * (s : ℝ) - 1) :=
      Path.extend_trans_of_half_le A (C.trans B) (by linarith)
    _ = B.extend (2 * (2 * (s : ℝ) - 1) - 1) :=
      Path.extend_trans_of_half_le C B (by linarith)
    _ = B.extend (a : ℝ) := by congr 1; rw [hs]; ring
    _ = B a := B.extend_extends' a

/-- The original port3-to-port1 suffix supplies FIRST clocks over the full closed cap2. -/
theorem exists_capTwo_first_loop_clock (y : ℝ)
    (hy : y ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2)) :
    ∃ s : unitInterval,
      (s : ℝ) = (3 + (portClock m hm 3 0 - portClock m hm 2 y) /
        (portClock m hm 3 0 - portClock m hm 1 0)) / 4 ∧
      (s : ℝ) ∈ Ioo ((3 : ℝ) / 4) 1 ∧
      boundaryCoreLoop m hm 0 s = bowlInclusion m hm
        (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
          (portSource m hm 2 y)) ∧
      TargetLinkingGaussMap.closedLoopMap (boundaryCoreLoop m hm 0)
        ((s : ℝ) : TargetLinkingGaussMap.LoopCircle) = bowlInclusion m hm
          (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
            (portSource m hm 2 y)) := by
  have hz (a : Fin 4) : (0 : ℝ) ∈ portInterval m hm a := by
    change -(3 * portRadius m hm a / 2) ≤ 0 ∧ 0 ≤ 3 * portRadius m hm a / 2
    constructor <;> linarith [portRadius_pos m hm a]
  have hyport : y ∈ portInterval m hm 2 := by
    simpa only [portInterval, endRadius, neg_mul, neg_div] using hy
  have h1 := portClock_mem_slot m hm 1 0 (hz 1)
  have h2 := portClock_mem_slot m hm 2 y hyport
  have h3 := portClock_mem_slot m hm 3 0 (hz 3)
  change (data m hm).clock 3 ≤ portClock m hm 1 0 ∧
    portClock m hm 1 0 ≤ (data m hm).clock 4 at h1
  change (data m hm).clock 5 ≤ portClock m hm 2 y ∧
    portClock m hm 2 y ≤ (data m hm).clock 6 at h2
  change (data m hm).clock 7 ≤ portClock m hm 3 0 ∧
    portClock m hm 3 0 ≤ (data m hm).clock 8 at h3
  have h45 := (data m hm).clock_strict (by norm_num : 4 < 5) (by norm_num : 5 ≤ 8)
  have h67 := (data m hm).clock_strict (by norm_num : 6 < 7) (by norm_num : 7 ≤ 8)
  let T1 := portClock m hm 1 0
  let T3 := portClock m hm 3 0
  let Y := portClock m hm 2 y
  have hlow : T1 < Y := h1.2.trans_lt (h45.trans_le h2.1)
  have hhigh : Y < T3 := h2.2.trans_lt (h67.trans_le h3.1)
  have hden : 0 < T3 - T1 := by linarith
  let α : ℝ := (T3 - Y) / (T3 - T1)
  have hα : α ∈ Ioo 0 1 := by
    constructor
    · exact div_pos (sub_pos.mpr hhigh) hden
    · exact (div_lt_one hden).mpr (by linarith)
  let a : unitInterval := ⟨α, ⟨hα.1.le, hα.2.le⟩⟩
  let s : unitInterval := ⟨(3 + α) / 4, by constructor <;> linarith [hα.1, hα.2]⟩
  have hs : (s : ℝ) = (3 + (a : ℝ)) / 4 := rfl
  have hmul : α * (T3 - T1) = T3 - Y := by
    dsimp only [α]
    exact div_mul_cancel₀ _ (ne_of_gt hden)
  have haffine : (1 - α) * T3 + α * T1 = Y := by
    calc
      _ = T3 - α * (T3 - T1) := by ring
      _ = Y := by rw [hmul]; ring
  have hangle : (1 - (a : ℝ)) * portAngle m hm 3 0 +
      (a : ℝ) * portAngle m hm 1 0 = portAngle m hm 2 y := by
    simp only [portAngle]
    change (1 - α) * (DoubleTwistSeifertGlobalFilling.omega m hm * T3) +
      α * (DoubleTwistSeifertGlobalFilling.omega m hm * T1) =
        DoubleTwistSeifertGlobalFilling.omega m hm * Y
    calc
      _ = DoubleTwistSeifertGlobalFilling.omega m hm * ((1 - α) * T3 + α * T1) := by ring
      _ = _ := by rw [haffine]
  have he3 : physicalEnd (0 : Fin 2) 1 = (3 : Fin 4) := rfl
  have he1 : physicalEnd (0 : Fin 2) 0 = (1 : Fin 4) := rfl
  have hArc : ((boundaryArc m hm 0 1 0 0).map (bowlInclusion m hm).continuous) a =
      bowlInclusion m hm
        (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
          (portSource m hm 2 y)) := by
    change bowlInclusion m hm
      (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
        (Circle.exp ((1 - (a : ℝ)) * portAngle m hm (physicalEnd 0 1) 0 +
          (a : ℝ) * portAngle m hm (physicalEnd 0 0) 0))) = _
    simp only [he3, he1, hangle, portSource]
  have hA := (physicalZero_suffix_clock m hm a s hs).trans hArc
  refine ⟨s, rfl, ⟨?_, ?_⟩, hA, ?_⟩
  · change (3 : ℝ) / 4 < (3 + α) / 4
    linarith [hα.1]
  · change (3 + α) / 4 < (1 : ℝ)
    linarith [hα.2]
  · rw [TargetLinkingGaussMap.closedLoopMap_apply, hA]

/-- Exactly one cap2-coordinate pair has actual ordered north witnesses.
This counts neither clock witnesses nor the whole torus fibre. -/
theorem exists_unique_capTwo_north_coordinate_pair : ∃ δ : ℝ, 0 < δ ∧
    ∀ (ε : ℝ) (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (hεle : ε ≤ 1), ε < δ →
      ∃! q : ℝ × unitInterval,
        q.1 ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2) ∧
        ∃ s v : unitInterval,
          boundaryCoreLoop m hm 0 s = bowlInclusion m hm
            (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
              (portSource m hm 2 q.1)) ∧
          (v : ℝ) = ((q.2 : ℝ) + 2) / 4 ∧
          (offDiagonalTenGaussMap m hm ε hε hεle (1 : unitInterval)
            (((s : ℝ) : TargetLinkingGaussMap.LoopCircle),
              ((v : ℝ) : TargetLinkingGaussMap.LoopCircle)) : TargetLinkingGaussMap.E3) =
                WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) := by
  obtain ⟨δ, hδ, hpair⟩ := CapTwoHorizontalPair.exists_unique_capTwo_horizontal_pair m hm
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hεle hεlt
  let p : ℝ → DoubleTwistSeifertPositiveBandSurface.Space := fun y =>
    KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
      (bowlInclusion m hm (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
        (portSource m hm 2 y)))
  let c : unitInterval → DoubleTwistSeifertPositiveBandSurface.Space := fun t =>
    portTwoShearRemoval m hm 1 (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space)
  let P : ℝ × unitInterval → Prop := fun q =>
    q.1 ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2) ∧
      p q.1 0 = c q.2 0 ∧ p q.1 1 = c q.2 1
  let G : ℝ × unitInterval → Prop := fun q =>
    q.1 ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2) ∧
    ∃ s v : unitInterval,
      boundaryCoreLoop m hm 0 s = bowlInclusion m hm
        (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
          (portSource m hm 2 q.1)) ∧
      (v : ℝ) = ((q.2 : ℝ) + 2) / 4 ∧
      (offDiagonalTenGaussMap m hm ε hε hεle (1 : unitInterval)
        (((s : ℝ) : TargetLinkingGaussMap.LoopCircle),
          ((v : ℝ) : TargetLinkingGaussMap.LoopCircle)) : TargetLinkingGaussMap.E3) =
            WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ)
  change ∃! q : ℝ × unitInterval, G q
  have hparent := hpair ε ⟨hε.1, hεlt⟩
  change (∃! q : ℝ × unitInterval, P q) ∧
    (∀ q : ℝ × unitInterval,
      q.1 ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2) →
      p q.1 0 = c q.2 0 → p q.1 1 = c q.2 1 → 0 < (c q.2 - p q.1) 2) at hparent
  have hforward (q : ℝ × unitInterval) (hq : G q) : P q := by
    rcases hq with ⟨hy, s, v, hA, hv, hn⟩
    have hh := (offDiagonalTen_north_iff m hm ε hε hεle s q.2 v hv q.1 hA).mp hn
    exact ⟨hy, hh.1, hh.2.1⟩
  have hbackward (q : ℝ × unitInterval) (hq : P q) : G q := by
    obtain ⟨s, hs, hsrange, hA, hAloop⟩ := exists_capTwo_first_loop_clock m hm q.1 hq.1
    obtain ⟨v, hv, hB, hBloop⟩ := exists_physicalCore1_loop_clock m hm q.2
    have hpos := hparent.2 q hq.1 hq.2.1 hq.2.2
    refine ⟨hq.1, s, v, hA, hv, ?_⟩
    exact (offDiagonalTen_north_iff m hm ε hε hεle s q.2 v hv q.1 hA).mpr
      ⟨hq.2.1, hq.2.2, hpos⟩
  obtain ⟨q, hq, hq_unique⟩ := hparent.1
  exact ⟨q, hbackward q hq, fun z hz => hq_unique z (hforward z hz)⟩

#check exists_capTwo_first_loop_clock
#check exists_unique_capTwo_north_coordinate_pair
#print axioms exists_capTwo_first_loop_clock
#print axioms exists_unique_capTwo_north_coordinate_pair
#print exists_capTwo_first_loop_clock
#print exists_unique_capTwo_north_coordinate_pair
end KnotHolonomy.ProofExecution20261018.Task0302.CapTwoFirstClock
