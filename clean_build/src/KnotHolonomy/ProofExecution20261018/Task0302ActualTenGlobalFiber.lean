import KnotHolonomy.ProofExecution20261018.Task0302PhysicalZeroBoundary
import KnotHolonomy.ProofExecution20261018.Task0302UniformCoreBoundary

/-! Exhaust the ORIGINAL torus north fibre into the actual cap2/suffix chart,
then use its adopted regional singleton. No regularity or degree is asserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.ActualTenGlobalFiber
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap TargetSeifertPairing
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface
open DoubleTwistSeifertGlobalPortSources DoubleTwistSeifertCarrierEndTrimming
open DoubleTwistSeifertNegativeBowl DoubleTwistCrossingIndex
open BoundaryGauss BowlConnector StemRemoval OffDiagonalTenShear
variable (m : ℕ) (hm : 0 < m)

private theorem open_core_clock (s : unitInterval) (hs : ¬ boundaryClock s) :
    (s : ℝ) ∈ Ioo (1 / 2) (3 / 4) := by
  change ¬ ((s : ℝ) ≤ 1 / 2 ∨ 3 / 4 ≤ (s : ℝ)) at hs
  exact ⟨lt_of_not_ge (not_or.mp hs).1, lt_of_not_ge (not_or.mp hs).2⟩

private theorem final_boundary_pair (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (hεle : ε ≤ 1)
    (s t : unitInterval) (ht : boundaryClock t) :
    (offDiagonalTenGaussMap m hm ε hε hεle 1
        (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle)) : TargetLinkingGaussMap.E3) =
      (carrierPairGaussMap m hm ε hε
        (boundaryCoreLoop m hm 0 s, boundaryCoreLoop m hm 1 t) : TargetLinkingGaussMap.E3) := by
  obtain ⟨z, hz⟩ := boundaryCoreLoop_boundaryClock m hm 1 t ht
  have hheight : (boundaryCoreLoop m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space) 2 = 0 := by
    rw [hz]
    exact BoundaryPlane.bowlBoundaryCircle_height_zero m hm z
  have hfixed := (removal_properties m hm).2.2.2.2 1
    (boundaryCoreLoop m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space) hheight
  have hd : offDiagonalTenDifference m hm ε
      (1, (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle))) =
      carrierPairDifference m hm ε (boundaryCoreLoop m hm 0 s, boundaryCoreLoop m hm 1 t) := by
    change r3ToE3 (portTwoShearRemoval m hm 1
        (closedLoopMap (boundaryCoreLoop m hm 1) ((t : ℝ) : LoopCircle) :
          DoubleTwistSeifertPositiveBandSurface.Space)) -
      r3ToE3 (rawNormalOffset m hm (-ε)
        (closedLoopMap (boundaryCoreLoop m hm 0) ((s : ℝ) : LoopCircle))) =
      r3ToE3 (boundaryCoreLoop m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space) -
        r3ToE3 (rawNormalOffset m hm (-ε) (boundaryCoreLoop m hm 0 s))
    rw [closedLoopMap_apply, closedLoopMap_apply, hfixed]
  change ‖offDiagonalTenDifference m hm ε
      (1, (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle)))‖⁻¹ •
      offDiagonalTenDifference m hm ε (1, (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle))) =
    ‖carrierPairDifference m hm ε (boundaryCoreLoop m hm 0 s, boundaryCoreLoop m hm 1 t)‖⁻¹ •
      carrierPairDifference m hm ε (boundaryCoreLoop m hm 0 s, boundaryCoreLoop m hm 1 t)
  rw [hd]

private theorem final_core_core_avoid (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (hεle : ε ≤ 1)
    (s t : unitInterval) (hs : (s : ℝ) ∈ Ioo (1 / 2) (3 / 4))
    (ht : (t : ℝ) ∈ Ioo (1 / 2) (3 / 4)) :
    (offDiagonalTenGaussMap m hm ε hε hεle 1
      (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle)) : TargetLinkingGaussMap.E3) ≠
      r3ToE3 ![0, 0, 1] := by
  let u : unitInterval := ⟨4 * (s : ℝ) - 2, by constructor <;> linarith [hs.1, hs.2]⟩
  let v : unitInterval := ⟨4 * (t : ℝ) - 2, by constructor <;> linarith [ht.1, ht.2]⟩
  let D := offDiagonalTenDifference m hm ε
    (1, (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle)))
  have hy : D 1 = carrierPairDifference m hm ε
      (physicalCorePath m hm 0 u, physicalCorePath m hm 1 v) 1 := by
    change portTwoShearRemoval m hm 1
        (closedLoopMap (boundaryCoreLoop m hm 1) ((t : ℝ) : LoopCircle) :
          DoubleTwistSeifertPositiveBandSurface.Space) 1 -
      rawNormalOffset m hm (-ε)
        (closedLoopMap (boundaryCoreLoop m hm 0) ((s : ℝ) : LoopCircle)) 1 = _
    rw [closedLoopMap_apply, closedLoopMap_apply,
      boundaryCoreLoop_coreClock m hm 1 t ht, boundaryCoreLoop_coreClock m hm 0 s hs]
    change portTwoShearRemoval m hm 1
        (physicalCorePath m hm 1 v : DoubleTwistSeifertPositiveBandSurface.Space) 1 -
      rawNormalOffset m hm (-ε) (physicalCorePath m hm 0 u) 1 =
      (physicalCorePath m hm 1 v : DoubleTwistSeifertPositiveBandSurface.Space) 1 -
        rawNormalOffset m hm (-ε) (physicalCorePath m hm 0 u) 1
    rw [((removal_properties m hm).2.2.2.1 1
      (physicalCorePath m hm 1 v : DoubleTwistSeifertPositiveBandSurface.Space)).1]
  have hsmall : |ε| < 2 := by rw [abs_of_pos hε.1]; linarith
  have hny := PortCoordinate.carrierPairDifference_opposite_physicalCore_coordinate_one_ne_zero
    m hm ε hsmall 0 1 (by decide) u v
  have hne : D ≠ 0 := OffDiagonalTenShear.difference_ne_zero m hm ε hε hεle _
  intro he
  change ‖D‖⁻¹ • D = r3ToE3 ![0, 0, 1] at he
  have hcoord : ‖D‖⁻¹ * D 1 = 0 := by
    have hh := congrArg (fun w : TargetLinkingGaussMap.E3 => w 1) he
    simpa using hh
  have hz : D 1 = 0 := (mul_eq_zero.mp hcoord).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hne))
  rw [hy] at hz
  exact hny hz

private theorem cap_carrier_y (a : Fin 4) (y : ℝ)
    (hy : y ∈ Icc (-3 * endRadius m hm a / 2) (3 * endRadius m hm a / 2)) :
    (bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm a y)) :
      DoubleTwistSeifertPositiveBandSurface.Space) 1 = portY m hm a + y := by
  have hinterval : y ∈ portInterval m hm a := by
    change -(3 * endRadius m hm a / 2) ≤ y ∧ y ≤ 3 * endRadius m hm a / 2
    constructor <;> linarith [hy.1, hy.2]
  have hpoint : (bowlBoundaryCircle m hm (portSource m hm a y) :
      DoubleTwistSeifertNegativeBowl.Space) = portGraph m hm a y := by
    rw [bowlBoundaryCircle_ambient]
    simpa only [DoubleTwistSeifertGlobalBridgeCut.spatialCurve] using
      portSource_closed_eq m hm a y hinterval
  exact congrArg (fun w : DoubleTwistSeifertPositiveBandSurface.Space => w 1) hpoint

private theorem prefix_capOne_center (s : unitInterval) (hs : (s : ℝ) ≤ 1 / 2) :
    boundaryCoreLoop m hm 0 s =
      bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm 1 0)) := by
  let u : unitInterval := ⟨2 * (s : ℝ), by constructor <;> linarith [s.property.1]⟩
  let A := (boundaryArc m hm 0 0 0 0).map (bowlInclusion m hm).continuous
  let C := physicalCorePath m hm 0
  let B := (boundaryArc m hm 0 1 0 0).map (bowlInclusion m hm).continuous
  have he : boundaryCoreLoop m hm 0 s = A u := by
    calc
      _ = (A.trans (C.trans B)).extend (s : ℝ) := ((A.trans (C.trans B)).extend_extends' s).symm
      _ = A.extend (2 * (s : ℝ)) := Path.extend_trans_of_le_half A (C.trans B) hs
      _ = A u := Path.extend_apply A u.property
  rw [he]
  change bowlInclusion m hm (bowlBoundaryCircle m hm (Circle.exp
    ((1 - (u : ℝ)) * portAngle m hm (physicalEnd 0 0) 0 +
      (u : ℝ) * portAngle m hm (physicalEnd 0 0) 0))) = _
  have hend : physicalEnd (0 : Fin 2) 0 = (1 : Fin 4) := rfl
  have hangle : (1 - (u : ℝ)) * portAngle m hm 1 0 + (u : ℝ) * portAngle m hm 1 0 =
      portAngle m hm 1 0 := by ring
  simp only [hend, hangle, portSource]

private theorem prefix_ne_capTwo (s : unitInterval) (hs : (s : ℝ) ≤ 1 / 2) (y : ℝ)
    (hy : y ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2)) :
    boundaryCoreLoop m hm 0 s ≠
      bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm 2 y)) := by
  have h0 : (0 : ℝ) ∈ Icc (-3 * endRadius m hm 1 / 2) (3 * endRadius m hm 1 / 2) := by
    constructor <;> linarith [endRadius_pos m hm (1 : Fin 4)]
  have hY1 : portY m hm 1 = 0 := by
    unfold portY
    rw [DoubleTwistSeifertGlobalPortSeparation.portDart_eq_vector]
    norm_num [physicalTranslation]
  have hY2 : portY m hm 2 = -2 := by
    unfold portY
    rw [DoubleTwistSeifertGlobalPortSeparation.portDart_eq_vector]
    norm_num [physicalTranslation]
  intro he
  have hp := (prefix_capOne_center m hm s hs).symm.trans he
  have hworld := congrArg (fun w : PositiveCarrier m hm =>
    (w : DoubleTwistSeifertPositiveBandSurface.Space) 1) hp
  rw [cap_carrier_y m hm 1 0 h0, cap_carrier_y m hm 2 y hy, hY1, hY2] at hworld
  linarith [hy.2, endRadius_upper m hm (2 : Fin 4)]

/-- Every north point of the original torus has actual cap2/suffix chart witnesses. -/
theorem exists_all_small_north_capTwo_chart : ∃ δ : ℝ, 0 < δ ∧
    ∀ (ε : ℝ) (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (hεle : ε ≤ 1), ε < δ →
      ∀ ζ : Torus,
        (offDiagonalTenGaussMap m hm ε hε hεle (1 : unitInterval) ζ : TargetLinkingGaussMap.E3) =
          WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) →
        ∃ (y : ℝ) (u s v : unitInterval),
          y ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2) ∧
          (3 : ℝ) / 4 ≤ (s : ℝ) ∧
          boundaryCoreLoop m hm 0 s = bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm 2 y)) ∧
          (v : ℝ) = ((u : ℝ) + 2) / 4 ∧
          ζ = (((s : ℝ) : LoopCircle), ((v : ℝ) : LoopCircle)) := by
  classical
  obtain ⟨δN, hδN, hN⟩ := PhysicalZeroBoundary.exists_physicalZero_noncapTwo_actualGauss_avoid m hm
  obtain ⟨δU, hδU, hδUle, hU⟩ := UniformCoreBoundary.exists_uniform_core_boundary_avoid m hm
  refine ⟨min δN δU, lt_min hδN hδU.1, ?_⟩
  intro ε hε hεle hεlt ζ hn
  have hεN : ε < δN := lt_of_lt_of_le hεlt (min_le_left _ _)
  have hεU : ε ∈ Ioo 0 δU := ⟨hε.1, lt_of_lt_of_le hεlt (min_le_right _ _)⟩
  rcases ζ with ⟨x, z⟩
  obtain ⟨s, rfl⟩ := unitInterval_coe_surjective x
  obtain ⟨t, rfl⟩ := unitInterval_coe_surjective z
  have htnot : ¬ boundaryClock t := by
    intro ht
    have hpair := final_boundary_pair m hm ε hε hεle s t ht
    have hnorig : (carrierPairGaussMap m hm ε hε
        (boundaryCoreLoop m hm 0 s, boundaryCoreLoop m hm 1 t) : TargetLinkingGaussMap.E3) =
          r3ToE3 ![0, 0, 1] := hpair.symm.trans hn
    obtain ⟨z, hz⟩ := boundaryCoreLoop_boundaryClock m hm 1 t ht
    rw [hz] at hnorig
    by_cases hs : boundaryClock s
    · obtain ⟨a, ha⟩ := boundaryCoreLoop_boundaryClock m hm 0 s hs
      rw [ha] at hnorig
      exact carrierPairGaussMap_boundary_bowl_ne_e3 m hm ε hε a (bowlBoundaryCircle m hm z) hnorig
    · rw [boundaryCoreLoop_coreClock m hm 0 s (open_core_clock s hs)] at hnorig
      exact hU ε hεU 0 _ z hnorig
  have htc := open_core_clock t htnot
  have hs : boundaryClock s := by
    by_contra hsn
    exact final_core_core_avoid m hm ε hε hεle s t (open_core_clock s hsn) htc hn
  have hcap : ∃ y : ℝ,
      y ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2) ∧
      boundaryCoreLoop m hm 0 s = bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm 2 y)) := by
    by_contra hnone
    have houtside : ∀ y : ℝ,
        y ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2) →
        boundaryCoreLoop m hm 0 s ≠ bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm 2 y)) := by
      intro y hy he
      exact hnone ⟨y, hy, he⟩
    exact hN ε hε hεle hεN s t hs htc houtside hn
  obtain ⟨y, hy, hA⟩ := hcap
  have hpre : ¬ (s : ℝ) ≤ 1 / 2 := fun h => prefix_ne_capTwo m hm s h y hy hA
  have hssuffix : (3 : ℝ) / 4 ≤ (s : ℝ) := by
    change (s : ℝ) ≤ 1 / 2 ∨ 3 / 4 ≤ (s : ℝ) at hs
    exact hs.resolve_left hpre
  let u : unitInterval := ⟨4 * (t : ℝ) - 2, by constructor <;> linarith [htc.1, htc.2]⟩
  refine ⟨y, u, s, t, hy, hssuffix, hA, ?_, rfl⟩
  change (t : ℝ) = ((4 * (t : ℝ) - 2) + 2) / 4
  ring

/-- The literal actual time1 Gauss map on the whole ORIGINAL torus has one north point. -/
theorem exists_unique_actualTen_north_point : ∃ δ : ℝ, 0 < δ ∧
    ∀ (ε : ℝ) (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (hεle : ε ≤ 1), ε < δ →
      ∃! ζ : Torus,
        (offDiagonalTenGaussMap m hm ε hε hεle (1 : unitInterval) ζ : TargetLinkingGaussMap.E3) =
          WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) := by
  obtain ⟨δE, hδE, hE⟩ := exists_all_small_north_capTwo_chart m hm
  obtain ⟨δR, hδR, hR⟩ := CapTwoSuffixFiber.exists_unique_capTwo_suffix_north_point m hm
  refine ⟨min δE δR, lt_min hδE hδR, ?_⟩
  intro ε hε hεle hεlt
  have hεE : ε < δE := lt_of_lt_of_le hεlt (min_le_left _ _)
  have hεR : ε < δR := lt_of_lt_of_le hεlt (min_le_right _ _)
  obtain ⟨ζ0, hζ0, huniq⟩ := hR ε hε hεle hεR
  refine ⟨ζ0, hζ0.1, ?_⟩
  intro ζ hn
  exact huniq ζ ⟨hn, hE ε hε hεle hεE ζ hn⟩

#check exists_all_small_north_capTwo_chart
#check exists_unique_actualTen_north_point
#print axioms exists_all_small_north_capTwo_chart
#print axioms exists_unique_actualTen_north_point
#print exists_all_small_north_capTwo_chart
#print exists_unique_actualTen_north_point
end KnotHolonomy.ProofExecution20261018.Task0302.ActualTenGlobalFiber
