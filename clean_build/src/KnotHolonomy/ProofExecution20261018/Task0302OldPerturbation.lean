import KnotHolonomy.ProofExecution20261018.Task0302CoreUpper
import Mathlib.Topology.Order.Compact

/-! Uniform original-normal perturbation avoidance on the actual old1/old2
planar region. Compactness is used only on the two closed original old clocks
and the original closed physical core0 clock. No whole boundary coverage or
original Gauss integer is asserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.OldPerturbation
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap TargetSeifertPairing
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface
open DoubleTwistSeifertOuterPlanarCarrier DoubleTwistSeifertSourcePieces DoubleTwistSeifertPermutation DoubleTwistSeifertCircles
open CapShearRemoval BoundaryGauss BowlConnector StemRemoval
variable (m : ℕ) (hm : 0 < m)

private def planeDistanceSq (q : DoubleTwistSeifertOuterPlanarCarrier.Plane) (t : unitInterval) : ℝ :=
  (capShearRemoval m hm 1 (physicalCorePath m hm 0 t : DoubleTwistSeifertPositiveBandSurface.Space) 0 - q 0)^2 +
  (capShearRemoval m hm 1 (physicalCorePath m hm 0 t : DoubleTwistSeifertPositiveBandSurface.Space) 1 - q 1)^2

private theorem planeDistanceSq_pos (q : DoubleTwistSeifertOuterPlanarCarrier.Plane)
    (hq : q ∈ outerOldImage m hm (1 : Fin 4) ∪ outerOldImage m hm (2 : Fin 4)) (t : unitInterval) :
    0 < planeDistanceSq m hm q t := by
  let F := capShearRemoval m hm 1
    (physicalCorePath m hm 0 t : DoubleTwistSeifertPositiveBandSurface.Space)
  change 0 < (F 0 - q 0)^2 + (F 1 - q 1)^2
  have hy : F 1 = 0 := (ShearRemovedCore.shearRemoved_physicalCore0_halfplane m hm t).2.1
  have hu := CoreUpper.shearRemoved_physicalCore0_x_upper m hm t
  by_contra hn
  have hle := le_of_not_gt hn
  have h0sq : (F 0 - q 0)^2 = 0 := by nlinarith [sq_nonneg (F 1 - q 1)]
  have h1sq : (F 1 - q 1)^2 = 0 := by nlinarith [sq_nonneg (F 0 - q 0)]
  have h0 : F 0 = q 0 := sub_eq_zero.mp (sq_eq_zero_iff.mp h0sq)
  have h1 : F 1 = q 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp h1sq)
  have hq1 : q 1 = 0 := by linarith
  have hq0 := OldAxis.outerOldImage_one_two_axis_x m hm q hq hq1
  linarith [hu.1, hu.2]

private theorem old_distance_min (a : Fin 4) (ha : a = 1 ∨ a = 2) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ u t : unitInterval,
      μ ≤ planeDistanceSq m hm (oldArc m (globalCycleDart m hm a) (u : ℝ)) t := by
  let G := fun z : unitInterval × unitInterval =>
    planeDistanceSq m hm (oldArc m (globalCycleDart m hm a) (z.1 : ℝ)) z.2
  have hp0 : Continuous (fun t : unitInterval => physicalCorePath m hm 0 t) :=
    (physicalCorePath m hm 0).continuous
  have hp : Continuous (fun t : unitInterval =>
      (physicalCorePath m hm 0 t : DoubleTwistSeifertPositiveBandSurface.Space)) :=
    continuous_subtype_val.comp hp0
  have hpair : Continuous (fun t : unitInterval =>
      ((1 : ℝ), (physicalCorePath m hm 0 t : DoubleTwistSeifertPositiveBandSurface.Space))) :=
    (continuous_const : Continuous (fun _ : unitInterval => (1 : ℝ))).prodMk hp
  have hjoint : Continuous (fun q : ℝ × DoubleTwistSeifertPositiveBandSurface.Space =>
      capShearRemoval m hm q.1 q.2) := (capShearRemoval_properties m hm).1
  have hcore : Continuous (fun t : unitInterval => capShearRemoval m hm 1
      (physicalCorePath m hm 0 t : DoubleTwistSeifertPositiveBandSurface.Space)) := by
    have h0 := Continuous.comp'
      (f := fun t : unitInterval =>
        ((1 : ℝ), (physicalCorePath m hm 0 t : DoubleTwistSeifertPositiveBandSurface.Space)))
      (g := fun q : ℝ × DoubleTwistSeifertPositiveBandSurface.Space =>
        capShearRemoval m hm q.1 q.2) hjoint hpair
    exact h0.congr (fun _ => rfl)
  have hc (j : Fin 3) : Continuous (fun z : unitInterval × unitInterval =>
      capShearRemoval m hm 1 (physicalCorePath m hm 0 z.2 : DoubleTwistSeifertPositiveBandSurface.Space) j) := by
    have h0 := Continuous.comp'
      (f := fun z : unitInterval × unitInterval => z.2)
      (g := fun t : unitInterval => capShearRemoval m hm 1
        (physicalCorePath m hm 0 t : DoubleTwistSeifertPositiveBandSurface.Space))
      hcore continuous_snd
    have hv : Continuous (fun z : unitInterval × unitInterval => capShearRemoval m hm 1
        (physicalCorePath m hm 0 z.2 : DoubleTwistSeifertPositiveBandSurface.Space)) :=
      h0.congr (fun _ => rfl)
    have h1 := Continuous.comp'
      (f := fun z : unitInterval × unitInterval => capShearRemoval m hm 1
        (physicalCorePath m hm 0 z.2 : DoubleTwistSeifertPositiveBandSurface.Space))
      (g := fun v : DoubleTwistSeifertPositiveBandSurface.Space => v j)
      (continuous_apply j) hv
    exact h1.congr (fun _ => rfl)
  have ho (j : Fin 2) : Continuous (fun z : unitInterval × unitInterval =>
      oldArc m (globalCycleDart m hm a) (z.1 : ℝ) j) := by
    have h0 := Continuous.comp'
      (f := fun z : unitInterval × unitInterval => z.1)
      (g := fun u : unitInterval => (u : ℝ))
      continuous_subtype_val continuous_fst
    have hu : Continuous (fun z : unitInterval × unitInterval => (z.1 : ℝ)) :=
      h0.congr (fun _ => rfl)
    have h1 := Continuous.comp'
      (f := fun z : unitInterval × unitInterval => (z.1 : ℝ))
      (g := fun u : ℝ => oldArc m (globalCycleDart m hm a) u)
      (oldArc_smooth m (globalCycleDart m hm a)).continuous hu
    have hv : Continuous (fun z : unitInterval × unitInterval =>
        oldArc m (globalCycleDart m hm a) (z.1 : ℝ)) :=
      h1.congr (fun _ => rfl)
    have h2 := Continuous.comp'
      (f := fun z : unitInterval × unitInterval =>
        oldArc m (globalCycleDart m hm a) (z.1 : ℝ))
      (g := fun q : DoubleTwistSeifertOuterPlanarCarrier.Plane => q j)
      (continuous_apply j) hv
    exact h2.congr (fun _ => rfl)
  have hG : Continuous G := by
    have hpoly := (((hc 0).sub (ho 0)).pow 2).add (((hc 1).sub (ho 1)).pow 2)
    exact hpoly.congr (fun _ => rfl)
  have hpos (z : unitInterval × unitInterval) : 0 < G z := by
    have hq : oldArc m (globalCycleDart m hm a) (z.1 : ℝ) ∈ outerOldImage m hm a :=
      ⟨(z.1 : ℝ), z.1.property, rfl⟩
    apply planeDistanceSq_pos m hm _ _ z.2
    rcases ha with rfl | rfl
    · exact Or.inl hq
    · exact Or.inr hq
  obtain ⟨z, hz, hmin⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (unitInterval × unitInterval))).exists_isMinOn
      Set.univ_nonempty hG.continuousOn
  refine ⟨G z, hpos z, ?_⟩
  intro u t
  exact (isMinOn_iff.mp hmin) (u, t) (Set.mem_univ _)

private theorem old_union_distance_min : ∃ μ : ℝ, 0 < μ ∧
    ∀ q ∈ outerOldImage m hm (1 : Fin 4) ∪ outerOldImage m hm (2 : Fin 4),
      ∀ t : unitInterval, μ ≤ planeDistanceSq m hm q t := by
  obtain ⟨μ1, hμ1, hb1⟩ := old_distance_min m hm 1 (Or.inl rfl)
  obtain ⟨μ2, hμ2, hb2⟩ := old_distance_min m hm 2 (Or.inr rfl)
  refine ⟨min μ1 μ2, lt_min hμ1 hμ2, ?_⟩
  intro q hq t
  rcases hq with h1 | h2
  · obtain ⟨u, hu, he⟩ := h1
    have hb := hb1 ⟨u, hu⟩ t
    change μ1 ≤ planeDistanceSq m hm (oldArc m (globalCycleDart m hm 1) u) t at hb
    rw [he] at hb
    exact le_trans (min_le_left _ _) hb
  · obtain ⟨u, hu, he⟩ := h2
    have hb := hb2 ⟨u, hu⟩ t
    change μ2 ≤ planeDistanceSq m hm (oldArc m (globalCycleDart m hm 2) u) t at hb
    rw [he] at hb
    exact le_trans (min_le_right _ _) hb

private theorem normal_planar_sq_le (w : PositiveCarrier m hm) :
    (positiveUnitNormal m hm w 0)^2 + (positiveUnitNormal m hm w 1)^2 ≤ 1 := by
  have hu : (positiveUnitNormal m hm w 0)^2 + (positiveUnitNormal m hm w 1)^2 +
      (positiveUnitNormal m hm w 2)^2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_succ, pow_two, add_assoc] using positiveUnitNormal_dotProduct_unit m hm w
  nlinarith [sq_nonneg (positiveUnitNormal m hm w 2)]

/-- A produced uniform positive bound works for every original carrier point
whose actual planar projection is in old1/old2, with its own original unit normal. -/
theorem exists_old_region_avoid : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ ε ∈ Ioo 0 δ, ∀ w : PositiveCarrier m hm,
      (fun j : Fin 2 => (w : DoubleTwistSeifertPositiveBandSurface.Space) j.castSucc) ∈
        outerOldImage m hm (1 : Fin 4) ∪ outerOldImage m hm (2 : Fin 4) →
      ∀ t : unitInterval,
        let D := r3ToE3 (capShearRemoval m hm 1
            (physicalCorePath m hm 0 t : DoubleTwistSeifertPositiveBandSurface.Space)) -
          r3ToE3 (rawNormalOffset m hm (-ε) w)
        D ≠ 0 ∧ ‖D‖⁻¹ • D ≠ r3ToE3 ![0, 0, 1] := by
  obtain ⟨μ, hμ, hbound⟩ := old_union_distance_min m hm
  refine ⟨min 1 μ, lt_min (by norm_num) hμ, min_le_left _ _, ?_⟩
  intro ε hε w hw t
  let F := capShearRemoval m hm 1
    (physicalCorePath m hm 0 t : DoubleTwistSeifertPositiveBandSurface.Space)
  let N := positiveUnitNormal m hm w
  let D := r3ToE3 F - r3ToE3 (rawNormalOffset m hm (-ε) w)
  change D ≠ 0 ∧ ‖D‖⁻¹ • D ≠ r3ToE3 ![0, 0, 1]
  have hε1 : ε < 1 := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have hεμ : ε < μ := lt_of_lt_of_le hε.2 (min_le_right _ _)
  have hεsq : ε^2 < μ := by
    have hh : ε^2 < ε := by
      simpa only [pow_two, mul_one] using mul_lt_mul_of_pos_left hε1 hε.1
    exact hh.trans hεμ
  have hplanar : ¬ (D 0 = 0 ∧ D 1 = 0) := by
    rintro ⟨h0, h1⟩
    change F 0 - ((w : DoubleTwistSeifertPositiveBandSurface.Space) 0 + (-ε) * N 0) = 0 at h0
    change F 1 - ((w : DoubleTwistSeifertPositiveBandSurface.Space) 1 + (-ε) * N 1) = 0 at h1
    have hc0 : F 0 - (w : DoubleTwistSeifertPositiveBandSurface.Space) 0 = -ε * N 0 := by linarith
    have hc1 : F 1 - (w : DoubleTwistSeifertPositiveBandSurface.Space) 1 = -ε * N 1 := by linarith
    have hg := hbound (fun j : Fin 2 => (w : DoubleTwistSeifertPositiveBandSurface.Space) j.castSucc) hw t
    change μ ≤ (F 0 - (w : DoubleTwistSeifertPositiveBandSurface.Space) 0)^2 +
      (F 1 - (w : DoubleTwistSeifertPositiveBandSurface.Space) 1)^2 at hg
    rw [hc0, hc1] at hg
    have hn : (N 0)^2 + (N 1)^2 ≤ 1 := normal_planar_sq_le m hm w
    have hs : (-ε * N 0)^2 + (-ε * N 1)^2 ≤ ε^2 := by
      calc
        _ = ε^2 * ((N 0)^2 + (N 1)^2) := by ring
        _ ≤ ε^2 * 1 := mul_le_mul_of_nonneg_left hn (sq_nonneg ε)
        _ = ε^2 := mul_one _
    linarith
  have hne : D ≠ 0 := by
    intro hz
    apply hplanar
    constructor <;> rw [hz] <;> rfl
  refine ⟨hne, ?_⟩
  intro he
  have hs : ‖D‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hne)
  have h0 : ‖D‖⁻¹ * D 0 = 0 := by
    have hh := congrArg (fun v : TargetLinkingGaussMap.E3 => v 0) he
    simpa using hh
  have h1 : ‖D‖⁻¹ * D 1 = 0 := by
    have hh := congrArg (fun v : TargetLinkingGaussMap.E3 => v 1) he
    simpa using hh
  exact hplanar ⟨(mul_eq_zero.mp h0).resolve_left hs, (mul_eq_zero.mp h1).resolve_left hs⟩

/-- The regional original-normal estimate is consumed by the actual final CS
Gauss map at the original Fin.rev clocks and literal open-core clock 4t-2. -/
theorem exists_old_region_actualGauss_avoid :
    ∃ δ : ℝ, ∃ hδ : δ ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm),
      ∃ hδle : δ ≤ 1, ∀ ε (hε : ε ∈ Ioo 0 δ) (s t : unitInterval),
        (fun j : Fin 2 => (boundaryCoreLoop m hm (Fin.rev (0 : Fin 2)) s :
          DoubleTwistSeifertPositiveBandSurface.Space) j.castSucc) ∈
            outerOldImage m hm (1 : Fin 4) ∪ outerOldImage m hm (2 : Fin 4) →
        (t : ℝ) ∈ Ioo (1 / 2) (3 / 4) →
        (capShearGaussMap m hm ε ⟨hε.1, lt_trans hε.2 hδ.2⟩
          (le_trans hε.2.le hδle) 1 (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle)) :
          TargetLinkingGaussMap.E3) ≠ r3ToE3 ![0, 0, 1] := by
  obtain ⟨δold, hold, holdle, havoid⟩ := exists_old_region_avoid m hm
  let δ := min (PortCoordinate.smallGaussSize m hm) δold
  have hsmall := PortCoordinate.smallGaussSize_admissible_and_le_one m hm
  have hδ : δ ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm) :=
    ⟨lt_min hsmall.1.1 hold, lt_of_le_of_lt (min_le_left _ _) hsmall.1.2⟩
  have hδle : δ ≤ 1 := le_trans (min_le_left _ _) hsmall.2
  refine ⟨δ, hδ, hδle, ?_⟩
  intro ε hε s t hs ht
  let u : unitInterval := ⟨4 * (t : ℝ) - 2, by constructor <;> linarith [ht.1, ht.2]⟩
  let w := boundaryCoreLoop m hm (Fin.rev (0 : Fin 2)) s
  have hεold : ε ∈ Ioo 0 δold := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
  have hd : capShearDifference m hm ε
      (1, (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle))) =
      r3ToE3 (capShearRemoval m hm 1
        (physicalCorePath m hm 0 u : DoubleTwistSeifertPositiveBandSurface.Space)) -
      r3ToE3 (rawNormalOffset m hm (-ε) w) := by
    change r3ToE3 (capShearRemoval m hm 1
      (closedLoopMap (boundaryCoreLoop m hm 0) ((t : ℝ) : LoopCircle) :
        DoubleTwistSeifertPositiveBandSurface.Space)) -
      r3ToE3 (rawNormalOffset m hm (-ε)
        (closedLoopMap (boundaryCoreLoop m hm (Fin.rev (0 : Fin 2))) ((s : ℝ) : LoopCircle))) = _
    rw [closedLoopMap_apply, closedLoopMap_apply, boundaryCoreLoop_coreClock m hm 0 t ht]
  change ‖capShearDifference m hm ε
      (1, (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle)))‖⁻¹ •
    capShearDifference m hm ε (1, (((s : ℝ) : LoopCircle), ((t : ℝ) : LoopCircle))) ≠ _
  rw [hd]
  exact (havoid ε hεold w hs u).2

#check exists_old_region_avoid
#check exists_old_region_actualGauss_avoid
#print axioms exists_old_region_avoid
#print axioms exists_old_region_actualGauss_avoid
#print exists_old_region_avoid
#print exists_old_region_actualGauss_avoid
end KnotHolonomy.ProofExecution20261018.Task0302.OldPerturbation
