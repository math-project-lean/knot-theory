import KnotHolonomy.ProofExecution20261018.Task0302CapTwoFirstClock

/-! Actual global FIRST/SECOND clock homeomorphisms and the original ordered north root.
Carrier identities remain restricted to their original full closed cap/radial domains.
No differentiable chart, orientation, relative H2 map, or degree is asserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.ActualTenClockChart
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface
open DoubleTwistSeifertGlobalPortSources DoubleTwistSeifertGlobalBridgeCut
open DoubleTwistSeifertCircles DoubleTwistSeifertCarrierEndTrimming
open DoubleTwistSeifertPositivePortMotion OrientedCrossingSmoothing
open DoubleTwistSeifertBandLocalGeometry DoubleTwistSeifertPositiveBandPreparation
open BowlConnector StemRemoval OffDiagonalTenShear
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

private theorem first_clock_den_pos : 0 < portClock m hm 3 0 - portClock m hm 1 0 := by
  have hz (a : Fin 4) : (0 : ℝ) ∈ portInterval m hm a := by
    change -(3 * portRadius m hm a / 2) ≤ 0 ∧ 0 ≤ 3 * portRadius m hm a / 2
    constructor <;> linarith [portRadius_pos m hm a]
  have h1 := portClock_mem_slot m hm 1 0 (hz 1)
  have h3 := portClock_mem_slot m hm 3 0 (hz 3)
  change (data m hm).clock 3 ≤ portClock m hm 1 0 ∧
    portClock m hm 1 0 ≤ (data m hm).clock 4 at h1
  change (data m hm).clock 7 ≤ portClock m hm 3 0 ∧
    portClock m hm 3 0 ≤ (data m hm).clock 8 at h3
  have h47 := (data m hm).clock_strict (by norm_num : 4 < 7) (by norm_num : 7 ≤ 8)
  linarith [h1.2, h3.1]

private theorem portDirection_two : portDirection m hm 2 = 2 * Real.pi := by
  unfold portDirection
  rw [DoubleTwistSeifertGlobalPortSeparation.portDart_eq_vector]
  norm_num [capSourceDirection, DoubleTwistSeifertPermutation.zeroHalf] <;> ring

private theorem radius_lt_clock_length :
    rootRadius m hm < lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth := by
  have hb := widthClock_bounds m hm zeroWidth
  have hF := hb.2.1
  have hL := hb.2.2.2.1
  rw [firstClock_eq] at hF
  rw [lastClock_eq] at hL
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  linarith [rootRadius_le_eighth m hm]

/-- The actual FIRST suffix clock is a global decreasing homeomorphism with its actual inverse. -/
theorem exists_actual_first_clock_homeomorph : ∃ S : ℝ ≃ₜ ℝ,
    (∀ y : ℝ, S y = (3 + (portClock m hm 3 0 - portClock m hm 2 y) /
      (portClock m hm 3 0 - portClock m hm 1 0)) / 4) ∧
    (∀ s : ℝ, S.symm s = portDirection m hm 2 * (capArcClock m (portDart m hm 2)).symm
      (portClock m hm 3 0 - (data m hm).clock 5 -
        (portClock m hm 3 0 - portClock m hm 1 0) * (4 * s - 3))) ∧
    StrictAnti (fun y : ℝ => S y) ∧
    ∀ y ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2),
      S y ∈ Ioo ((3 : ℝ) / 4) 1 ∧ ∃ s : unitInterval, (s : ℝ) = S y ∧
        boundaryCoreLoop m hm 0 s = bowlInclusion m hm
          (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
            (portSource m hm 2 y)) ∧
        TargetLinkingGaussMap.closedLoopMap (boundaryCoreLoop m hm 0)
          ((s : ℝ) : TargetLinkingGaussMap.LoopCircle) = bowlInclusion m hm
            (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
              (portSource m hm 2 y)) := by
  let T3 := portClock m hm 3 0
  let D := portClock m hm 3 0 - portClock m hm 1 0
  let d := portDirection m hm 2
  let c5 := (data m hm).clock 5
  let C := capArcClock m (portDart m hm 2)
  let F := fun y : ℝ => (3 + (T3 - portClock m hm 2 y) / D) / 4
  let R := fun s : ℝ => d * C.symm (T3 - c5 - D * (4 * s - 3))
  have hD : 0 < D := first_clock_den_pos m hm
  have hd : 0 < d := by change 0 < portDirection m hm 2; rw [portDirection_two m hm]; positivity
  have hY (y : ℝ) : portClock m hm 2 y = c5 + C (y / d) := rfl
  have hRF : LeftInverse R F := by
    intro y
    have hi : T3 - c5 - D * (4 * F y - 3) = C (y / d) := by
      dsimp only [F]
      rw [hY y]
      field_simp [ne_of_gt hD] <;> ring
    change d * C.symm (T3 - c5 - D * (4 * F y - 3)) = y
    rw [hi, C.symm_apply_apply]
    field_simp [ne_of_gt hd] <;> ring
  have hFR : RightInverse R F := by
    intro s
    have hi : R s / d = C.symm (T3 - c5 - D * (4 * s - 3)) := by
      dsimp only [R]
      field_simp [ne_of_gt hd] <;> ring
    change (3 + (T3 - portClock m hm 2 (R s)) / D) / 4 = s
    rw [hY (R s), hi, C.apply_symm_apply]
    field_simp [ne_of_gt hD] <;> ring
  have hF : Continuous F := by
    have harg : Continuous (fun y : ℝ => y / d) :=
      continuous_id.div continuous_const (fun _ => ne_of_gt hd)
    have hC : Continuous (fun x : ℝ => C x) := C.toHomeomorph.continuous
    have hcomp := Continuous.comp' (f := fun y : ℝ => y / d) (g := fun x : ℝ => C x) hC harg
    have hc5 : Continuous (fun _ : ℝ => c5) := continuous_const
    have hT3 : Continuous (fun _ : ℝ => T3) := continuous_const
    have h3 : Continuous (fun _ : ℝ => (3 : ℝ)) := continuous_const
    have hDc : Continuous (fun _ : ℝ => D) := continuous_const
    have h4 : Continuous (fun _ : ℝ => (4 : ℝ)) := continuous_const
    have hYcont : Continuous (fun y : ℝ => portClock m hm 2 y) :=
      (hc5.add hcomp).congr (fun y => (hY y).symm)
    have hpoly := (h3.add ((hT3.sub hYcont).div hDc
      (fun _ => ne_of_gt hD))).div h4 (fun _ : ℝ => (by norm_num : (4 : ℝ) ≠ 0))
    exact hpoly.congr (fun _ => rfl)
  have hR : Continuous R := by
    have harg : Continuous (fun s : ℝ => T3 - c5 - D * (4 * s - 3)) := by fun_prop
    have hC : Continuous (fun x : ℝ => C.symm x) := C.symm.toHomeomorph.continuous
    have hcomp := Continuous.comp'
      (f := fun s : ℝ => T3 - c5 - D * (4 * s - 3)) (g := fun x : ℝ => C.symm x) hC harg
    have hdc : Continuous (fun _ : ℝ => d) := continuous_const
    have hpoly := hdc.mul hcomp
    exact hpoly.congr (fun _ => rfl)
  let S : ℝ ≃ₜ ℝ := {
    toEquiv := { toFun := F, invFun := R, left_inv := hRF, right_inv := hFR }
    continuous_toFun := hF
    continuous_invFun := hR }
  refine ⟨S, (fun _ => rfl), (fun _ => rfl), ?_, ?_⟩
  · intro a b hab
    have hdiv : a / d < b / d := (div_lt_div_iff_of_pos_right hd).mpr hab
    have hclock : portClock m hm 2 a < portClock m hm 2 b := by
      rw [hY a, hY b]
      have hinc : C (a / d) < C (b / d) := capArcClock_strictMono m (portDart m hm 2) hdiv
      linarith
    have hquot : (T3 - portClock m hm 2 b) / D < (T3 - portClock m hm 2 a) / D :=
      (div_lt_div_iff_of_pos_right hD).mpr (sub_lt_sub_left hclock T3)
    change (3 + (T3 - portClock m hm 2 b) / D) / 4 <
      (3 + (T3 - portClock m hm 2 a) / D) / 4
    exact (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4)).mpr (by linarith)
  · intro y hy
    obtain ⟨s, hs, hbound, hpath, hclosed⟩ :=
      CapTwoFirstClock.exists_capTwo_first_loop_clock m hm y hy
    have hsS : (s : ℝ) = S y := hs
    refine ⟨?_, s, hsS, hpath, hclosed⟩
    rw [← hsS]
    exact hbound

/-- The actual SECOND affine homeomorphism supplies closed active clocks and an internal north root. -/
theorem exists_actual_second_clock_homeomorph : ∃ V : ℝ ≃ₜ ℝ,
    let ρ := rootRadius m hm
    let Δ := lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth
    (∀ r : ℝ, V r = (r / Δ + 2) / 4) ∧
    (∀ v : ℝ, V.symm v = Δ * (4 * v - 2)) ∧
    StrictMono (fun r : ℝ => V r) ∧ ρ < Δ ∧
    (∀ r ∈ Icc (ρ / 2) ρ, ∃ u v : unitInterval,
      (u : ℝ) = r / Δ ∧ (v : ℝ) = V r ∧
      (u : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ (v : ℝ) ∈ Ioo ((1 : ℝ) / 2) ((3 : ℝ) / 4) ∧
      (v : ℝ) = ((u : ℝ) + 2) / 4 ∧ Δ * (u : ℝ) = r ∧
      familyRibbon m hm 1 (positiveHeight m hm)
        (bandRectangleHomeomorph m hm (u, zeroWidth)) ∈ activeTube m hm 2 ∧
      let q := bandPortCoordinates m hm 2 1 (bandRectangleHomeomorph m hm (u, zeroWidth))
      let θ := SupportedNormalTubeRotation.angle (quarterAngle m hm 2)
        (DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ)
        (Real.smoothTransition (2 * (1 : ℝ))) q
      θ = -(Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (r^2) ∧
      portTwoShearRemoval m hm 1 (physicalCorePath m hm 1 u : DoubleTwistSeifertPositiveBandSurface.Space) =
        ![portX m hm 2 0 + r * Real.cos θ, -2, -r * Real.sin θ] ∧
      boundaryCoreLoop m hm 1 v = physicalCorePath m hm 1 u ∧
      TargetLinkingGaussMap.closedLoopMap (boundaryCoreLoop m hm 1)
        ((v : ℝ) : TargetLinkingGaussMap.LoopCircle) = physicalCorePath m hm 1 u) ∧
    ∀ (ε : ℝ) (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (hεle : ε ≤ 1),
      ε ∈ Ioo 0 ρ → ∃ rstar : ℝ,
        rstar ∈ Ioo (ρ / 2) ρ ∧
        rstar * Real.cos (-(Real.pi / 2) *
          DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (rstar^2)) = ε ∧
        (0, rstar) ∈ Ioo (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2) ×ˢ Ioo (ρ / 2) ρ ∧
        (offDiagonalTenGaussMap m hm ε hε hεle (1 : unitInterval)
          ((((3 + (portClock m hm 3 0 - portClock m hm 2 0) /
              (portClock m hm 3 0 - portClock m hm 1 0)) / 4 : ℝ) : TargetLinkingGaussMap.LoopCircle),
            ((V rstar : ℝ) : TargetLinkingGaussMap.LoopCircle)) : TargetLinkingGaussMap.E3) =
          WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) := by
  let ρ := rootRadius m hm
  let Δ := lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth
  have hρ : 0 < ρ := rootRadius_pos m hm
  have hρΔ : ρ < Δ := radius_lt_clock_length m hm
  have hΔ : 0 < Δ := hρ.trans hρΔ
  let F := fun r : ℝ => (r / Δ + 2) / 4
  let R := fun v : ℝ => Δ * (4 * v - 2)
  have hRF : LeftInverse R F := by
    intro r
    dsimp only [F, R]
    field_simp [ne_of_gt hΔ] <;> ring
  have hFR : RightInverse R F := by
    intro v
    dsimp only [F, R]
    field_simp [ne_of_gt hΔ] <;> ring
  have hF : Continuous F := by fun_prop
  have hR : Continuous R := by fun_prop
  let V : ℝ ≃ₜ ℝ := {
    toEquiv := { toFun := F, invFun := R, left_inv := hRF, right_inv := hFR }
    continuous_toFun := hF
    continuous_invFun := hR }
  have hV (r : ℝ) : V r = (r / Δ + 2) / 4 := rfl
  refine ⟨V, (fun _ => rfl), (fun _ => rfl), ?_, hρΔ, ?_, ?_⟩
  · intro a b hab
    change (a / Δ + 2) / 4 < (b / Δ + 2) / 4
    apply (div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4)).mpr
    have hdiv : a / Δ < b / Δ := (div_lt_div_iff_of_pos_right hΔ).mpr hab
    linarith
  · intro r hr
    have hr0 : 0 < r := by linarith [hr.1]
    have hrΔ : r < Δ := hr.2.trans_lt hρΔ
    have huopen : r / Δ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hr0 hΔ, (div_lt_one hΔ).mpr hrΔ⟩
    let u : unitInterval := ⟨r / Δ, huopen.1.le, huopen.2.le⟩
    have hur : Δ * (u : ℝ) = r := by
      change Δ * (r / Δ) = r
      field_simp [ne_of_gt hΔ] <;> ring
    have huclosed : Δ * (u : ℝ) ∈ Icc (ρ / 2) ρ := by rw [hur]; exact hr
    have hactive := CapTwoActiveInterval.capTwo_clock_interval_active m hm u huclosed
    have hc := CapTwoActiveInterval.portTwoRemoved_physicalCore1_interval_coordinates m hm u huclosed
    let q := bandPortCoordinates m hm 2 1 (bandRectangleHomeomorph m hm (u, zeroWidth))
    let θ := SupportedNormalTubeRotation.angle (quarterAngle m hm 2)
      (DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ) (Real.smoothTransition (2 * (1 : ℝ))) q
    change θ = -(Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ ((Δ * (u : ℝ))^2) ∧
      portTwoShearRemoval m hm 1 (physicalCorePath m hm 1 u : DoubleTwistSeifertPositiveBandSurface.Space) =
        ![portX m hm 2 0 + Δ * (u : ℝ) * Real.cos θ, -2, -(Δ * (u : ℝ)) * Real.sin θ] at hc
    rw [hur] at hc
    obtain ⟨v, hv, hpath, hclosed⟩ := CapTwoGaussBridge.exists_physicalCore1_loop_clock m hm u
    have hvV : (v : ℝ) = V r := by rw [hv, hV] <;> rfl
    have hvopen : (v : ℝ) ∈ Ioo ((1 : ℝ) / 2) ((3 : ℝ) / 4) := by
      rw [hv]
      constructor <;> linarith [huopen.1, huopen.2]
    exact ⟨u, v, rfl, hvV, huopen, hvopen, hv, hur, hactive, hc.1, hc.2, hpath, hclosed⟩
  · intro ε hε hεle hερ
    obtain ⟨u, hu, _⟩ := CapTwoScalarRoot.exists_unique_capTwo_core_level m hm ε hερ
    dsimp only at hu
    rcases hu with ⟨hr, hx, hy, hz⟩
    let rstar := Δ * (u : ℝ)
    have hrstar : rstar ∈ Ioo (ρ / 2) ρ := hr
    have h0cap : (0 : ℝ) ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2) := by
      constructor <;> linarith [endRadius_pos m hm (2 : Fin 4)]
    obtain ⟨s, hs, hsopen, hA, hAclosed⟩ := CapTwoFirstClock.exists_capTwo_first_loop_clock m hm 0 h0cap
    obtain ⟨v, hv, hpath, hclosed⟩ := CapTwoGaussBridge.exists_physicalCore1_loop_clock m hm u
    have hvV : (v : ℝ) = V rstar := by
      rw [hv, hV]
      change ((u : ℝ) + 2) / 4 = ((Δ * (u : ℝ)) / Δ + 2) / 4
      field_simp [ne_of_gt hΔ] <;> ring
    have hc := CapTwoActiveInterval.portTwoRemoved_physicalCore1_interval_coordinates m hm u
      ⟨hr.1.le, hr.2.le⟩
    dsimp only at hc
    rcases hc with ⟨hθ, hc⟩
    rw [hθ] at hc
    have hcx := congrArg (fun w : DoubleTwistSeifertPositiveBandSurface.Space => w 0) hc
    change portTwoShearRemoval m hm 1 (physicalCorePath m hm 1 u : DoubleTwistSeifertPositiveBandSurface.Space) 0 =
      portX m hm 2 0 + rstar * Real.cos (-(Real.pi / 2) *
        DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (rstar^2)) at hcx
    have hscalar : rstar * Real.cos (-(Real.pi / 2) *
        DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (rstar^2)) = ε := by linarith [hx, hcx]
    have hrectangle : (0, rstar) ∈
        Ioo (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2) ×ˢ Ioo (ρ / 2) ρ := by
      refine ⟨?_, hrstar⟩
      constructor <;> linarith [endRadius_pos m hm (2 : Fin 4)]
    have hp := CapTwoHorizontalPair.capTwo_rawNormalOffset_zero m hm ε
    let p := KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
      (bowlInclusion m hm (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
        (portSource m hm 2 0)))
    let c := portTwoShearRemoval m hm 1
      (physicalCorePath m hm 1 u : DoubleTwistSeifertPositiveBandSurface.Space)
    have hp0 : p 0 = portX m hm 2 0 + ε := by
      have h := congrArg (fun w : DoubleTwistSeifertPositiveBandSurface.Space => w 0) hp
      change p 0 = portX m hm 2 0 + ε at h
      exact h
    have hp1 : p 1 = -2 := by
      have h := congrArg (fun w : DoubleTwistSeifertPositiveBandSurface.Space => w 1) hp
      change p 1 = -2 at h
      exact h
    have hp2 : p 2 = 0 := by
      have h := congrArg (fun w : DoubleTwistSeifertPositiveBandSurface.Space => w 2) hp
      change p 2 = 0 at h
      exact h
    have hx' : p 0 = c 0 := hp0.trans hx.symm
    have hy' : p 1 = c 1 := hp1.trans hy.symm
    have hz' : 0 < (c - p) 2 := by
      change 0 < c 2 - p 2
      rw [hp2, sub_zero]
      exact hz
    have hn := (CapTwoGaussBridge.offDiagonalTen_north_iff m hm ε hε hεle s u v hv 0 hA).mpr
      ⟨hx', hy', hz'⟩
    refine ⟨rstar, hrstar, hscalar, hrectangle, ?_⟩
    rw [hs, hvV] at hn
    exact hn

#check exists_actual_first_clock_homeomorph
#print axioms exists_actual_first_clock_homeomorph
#check exists_actual_second_clock_homeomorph
#print axioms exists_actual_second_clock_homeomorph
#print exists_actual_first_clock_homeomorph
#print exists_actual_second_clock_homeomorph
end KnotHolonomy.ProofExecution20261018.Task0302.ActualTenClockChart
