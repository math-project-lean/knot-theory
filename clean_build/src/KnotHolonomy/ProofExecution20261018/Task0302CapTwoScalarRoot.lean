import KnotHolonomy.ProofExecution20261018.Task0302CapTwoActiveInterval

/-! Literal radialCutoff scalar root and its unique original regional core clock.
Uniqueness is restricted to the displayed radial interval, not a global Gauss fibre. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.CapTwoScalarRoot
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface
open DoubleTwistSeifertCarrierEndTrimming DoubleTwistSeifertPositivePortMotion
open DoubleTwistSeifertGlobalPortSources OffDiagonalTenShear

private theorem cutoff_bounds (ρ s : ℝ) :
    0 ≤ DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ s ∧
      DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ s ≤ 1 := by
  dsimp [DoubleTwistSeifertGlobalPortRotation.radialCutoff]
  constructor <;> linarith [Real.smoothTransition.le_one ((s - ρ^2 / 4) / (3 * ρ^2 / 4)),
    Real.smoothTransition.nonneg ((s - ρ^2 / 4) / (3 * ρ^2 / 4))]

private theorem cutoff_cos_pos (ρ : ℝ) (hρ : 0 < ρ) (r : ℝ) (hr : ρ / 2 < r) :
    0 < Real.cos ((Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (r^2)) := by
  have hr0 : 0 < r := by linarith
  have hD : 0 < 3 * ρ^2 / 4 := by positivity
  have hprod : 0 < (r - ρ / 2) * (r + ρ / 2) := mul_pos (by linarith) (by linarith)
  have hu : 0 < (r^2 - ρ^2 / 4) / (3 * ρ^2 / 4) :=
    div_pos (by nlinarith [hprod]) hD
  have hST := Real.smoothTransition.pos_of_pos hu
  have hψ := cutoff_bounds ρ (r^2)
  have hψlt : DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (r^2) < 1 := by
    dsimp [DoubleTwistSeifertGlobalPortRotation.radialCutoff]
    linarith [hST]
  have hupper : (Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (r^2) <
      Real.pi / 2 := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hψlt (by positivity : 0 < Real.pi / 2)
  have hlower : 0 ≤ (Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (r^2) :=
    mul_nonneg (by positivity) hψ.1
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hupper⟩

private theorem actual_scalar_strictMono (ρ : ℝ) (hρ : 0 < ρ) :
    StrictMonoOn (fun r : ℝ => r * Real.cos (-(Real.pi / 2) *
      DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (r^2))) (Icc (ρ / 2) ρ) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := by linarith [ha.1]
  have hb0 : 0 ≤ b := by linarith [hb.1]
  have hprod : 0 ≤ (b - a) * (b + a) := mul_nonneg (by linarith) (by linarith)
  have hsq : a^2 ≤ b^2 := by nlinarith [hprod]
  have harg : (a^2 - ρ^2 / 4) / (3 * ρ^2 / 4) ≤
      (b^2 - ρ^2 / 4) / (3 * ρ^2 / 4) :=
    div_le_div_of_nonneg_right (sub_le_sub_right hsq _) (by positivity)
  have hST := Real.smoothTransition.monotone harg
  have hψ : DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (b^2) ≤
      DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (a^2) := by
    dsimp [DoubleTwistSeifertGlobalPortRotation.radialCutoff]
    linarith [hST]
  have hA := cutoff_bounds ρ (a^2)
  have hB := cutoff_bounds ρ (b^2)
  have hA0 : 0 ≤ (Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (a^2) :=
    mul_nonneg (by positivity) hA.1
  have hB0 : 0 ≤ (Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (b^2) :=
    mul_nonneg (by positivity) hB.1
  have hA1 : (Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (a^2) ≤ Real.pi / 2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hA.2 (by positivity : 0 ≤ Real.pi / 2)
  have hB1 : (Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (b^2) ≤ Real.pi / 2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hB.2 (by positivity : 0 ≤ Real.pi / 2)
  have horder := mul_le_mul_of_nonneg_left hψ (by positivity : 0 ≤ Real.pi / 2)
  have hcos : Real.cos ((Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (a^2)) ≤
      Real.cos ((Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (b^2)) :=
    Real.antitoneOn_cos ⟨hB0, by linarith [Real.pi_pos]⟩ ⟨hA0, by linarith [Real.pi_pos]⟩ horder
  have hcosb := cutoff_cos_pos ρ hρ b (lt_of_le_of_lt ha.1 hab)
  have hmul := (mul_le_mul_of_nonneg_left hcos ha0).trans_lt
    (mul_lt_mul_of_pos_right hab hcosb)
  simpa only [neg_mul, Real.cos_neg] using hmul

/-- The literal actual cutoff scalar has exactly one root in the open transition interval. -/
theorem exists_unique_radial_scalar_root (ρ : ℝ) (hρ : 0 < ρ) (ε : ℝ) (hε : ε ∈ Ioo 0 ρ) :
    ∃! r : ℝ, r ∈ Ioo (ρ / 2) ρ ∧ r * Real.cos (-(Real.pi / 2) *
      DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (r^2)) = ε := by
  let f : ℝ → ℝ := fun r => r * Real.cos (-(Real.pi / 2) *
    DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (r^2))
  have hcont : Continuous f := by
    have hcut : Continuous (fun r : ℝ => DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (r^2)) :=
      (DoubleTwistSeifertGlobalPortRotation.radialCutoff_smooth ρ).continuous.comp' (continuous_id.pow 2)
    have hangle : Continuous (fun r : ℝ => -(Real.pi / 2) *
        DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (r^2)) := continuous_const.mul hcut
    exact continuous_id.mul (Real.continuous_cos.comp' hangle)
  have hleft : f (ρ / 2) = 0 := by
    dsimp [f]
    rw [DoubleTwistSeifertGlobalPortRotation.radialCutoff_one ρ hρ ((ρ / 2)^2) (by nlinarith)]
    simp only [mul_one, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  have hright : f ρ = ρ := by
    dsimp [f]
    rw [DoubleTwistSeifertGlobalPortRotation.radialCutoff_zero ρ hρ (ρ^2) le_rfl]
    simp only [mul_zero, Real.cos_zero, mul_one]
  have hεclosed : ε ∈ Icc (f (ρ / 2)) (f ρ) := by
    rw [hleft, hright]
    exact ⟨hε.1.le, hε.2.le⟩
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc (by linarith : ρ / 2 ≤ ρ) hcont.continuousOn hεclosed
  have hopen : r ∈ Ioo (ρ / 2) ρ := by
    constructor
    · by_contra hn
      have he : r = ρ / 2 := le_antisymm (le_of_not_gt hn) hr.1
      rw [he, hleft] at hfr
      linarith [hε.1]
    · by_contra hn
      have he : r = ρ := le_antisymm hr.2 (le_of_not_gt hn)
      rw [he, hright] at hfr
      linarith [hε.2]
  refine ⟨r, ⟨hopen, hfr⟩, ?_⟩
  intro s hs
  exact (actual_scalar_strictMono ρ hρ).injOn ⟨hs.1.1.le, hs.1.2.le⟩ hr (hs.2.trans hfr.symm)

variable (m : ℕ) (hm : 0 < m)

private theorem rootRadius_lt_clockLength :
    rootRadius m hm < lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth := by
  have hb := widthClock_bounds m hm zeroWidth
  have hF := hb.2.1
  have hL := hb.2.2.2.1
  rw [firstClock_eq] at hF
  rw [lastClock_eq] at hL
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  linarith [rootRadius_le_eighth m hm]

/-- A unique ORIGINAL clock in the stated radial region gives the actual positive-height level point. -/
theorem exists_unique_capTwo_core_level (ε : ℝ) (hε : ε ∈ Ioo 0 (rootRadius m hm)) :
    ∃! t : unitInterval,
      let r := (lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) * (t : ℝ)
      let c := portTwoShearRemoval m hm 1
        (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space)
      r ∈ Ioo (rootRadius m hm / 2) (rootRadius m hm) ∧
        c 0 = portX m hm 2 0 + ε ∧ c 1 = -2 ∧ 0 < c 2 := by
  let ρ := rootRadius m hm
  let Δ := lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth
  have hρ : 0 < ρ := rootRadius_pos m hm
  have hρΔ : ρ < Δ := rootRadius_lt_clockLength m hm
  have hΔ : 0 < Δ := hρ.trans hρΔ
  obtain ⟨r, ⟨hr, hfr⟩, hunique⟩ := exists_unique_radial_scalar_root ρ hρ ε hε
  have hr0 : 0 < r := by linarith [hr.1]
  have hrΔ : r < Δ := hr.2.trans hρΔ
  let t : unitInterval := ⟨r / Δ, ⟨(div_pos hr0 hΔ).le, ((div_lt_one hΔ).2 hrΔ).le⟩⟩
  have hclock : Δ * (t : ℝ) = r := by
    change Δ * (r / Δ) = r
    field_simp [ne_of_gt hΔ]
  let c := portTwoShearRemoval m hm 1
    (physicalCorePath m hm 1 t : DoubleTwistSeifertPositiveBandSurface.Space)
  let θ := -(Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (r^2)
  have htclosed : (lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) * (t : ℝ) ∈
      Icc (rootRadius m hm / 2) (rootRadius m hm) := by
    change Δ * (t : ℝ) ∈ Icc (ρ / 2) ρ
    rw [hclock]
    exact ⟨hr.1.le, hr.2.le⟩
  have hcoords := CapTwoActiveInterval.portTwoRemoved_physicalCore1_interval_coordinates m hm t htclosed
  rcases hcoords with ⟨hangle, hvec⟩
  rw [hangle] at hvec
  change c = ![portX m hm 2 0 + (Δ * (t : ℝ)) *
    Real.cos (-(Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ ((Δ * (t : ℝ))^2)),
    -2, -(Δ * (t : ℝ)) *
    Real.sin (-(Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ ((Δ * (t : ℝ))^2))] at hvec
  rw [hclock] at hvec
  have hc : c = ![portX m hm 2 0 + r * Real.cos θ, -2, -r * Real.sin θ] := hvec
  change r * Real.cos θ = ε at hfr
  have hψ := cutoff_bounds ρ (r^2)
  have hD : 0 < 3 * ρ^2 / 4 := by positivity
  have hprod : 0 < (ρ - r) * (ρ + r) := mul_pos (by linarith [hr.2]) (by linarith)
  have hsq : r^2 < ρ^2 := by nlinarith [hprod]
  have hu : (r^2 - ρ^2 / 4) / (3 * ρ^2 / 4) < 1 := (div_lt_one hD).2 (by linarith)
  have hST := Real.smoothTransition.lt_one_of_lt_one hu
  have hψpos : 0 < DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (r^2) := by
    dsimp [DoubleTwistSeifertGlobalPortRotation.radialCutoff]
    linarith [hST]
  have hαpos : 0 < (Real.pi / 2) * DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (r^2) :=
    mul_pos (by positivity) hψpos
  have hθneg : θ < 0 := by dsimp [θ]; nlinarith [hαpos]
  have hαle := mul_le_mul_of_nonneg_left hψ.2 (by positivity : 0 ≤ Real.pi / 2)
  have hθlower : -(Real.pi / 2) ≤ θ := by dsimp [θ]; nlinarith [hαle]
  have hsin : Real.sin θ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hθneg (by linarith [Real.pi_pos])
  have hz : 0 < -r * Real.sin θ := mul_pos_of_neg_of_neg (by linarith) hsin
  refine ⟨t, ?_, ?_⟩
  · change Δ * (t : ℝ) ∈ Ioo (ρ / 2) ρ ∧
      c 0 = portX m hm 2 0 + ε ∧ c 1 = -2 ∧ 0 < c 2
    refine ⟨by rw [hclock]; exact hr, ?_, ?_, ?_⟩
    · have hc0 := congrArg (fun v : DoubleTwistSeifertPositiveBandSurface.Space => v 0) hc
      change c 0 = portX m hm 2 0 + r * Real.cos θ at hc0
      exact hc0.trans (congrArg (fun a : ℝ => portX m hm 2 0 + a) hfr)
    · exact congrArg (fun v : DoubleTwistSeifertPositiveBandSurface.Space => v 1) hc
    · have hc2 := congrArg (fun v : DoubleTwistSeifertPositiveBandSurface.Space => v 2) hc
      change c 2 = -r * Real.sin θ at hc2
      rw [hc2]
      exact hz
  · intro s hs
    let rs := Δ * (s : ℝ)
    let cs := portTwoShearRemoval m hm 1
      (physicalCorePath m hm 1 s : DoubleTwistSeifertPositiveBandSurface.Space)
    change rs ∈ Ioo (ρ / 2) ρ ∧ cs 0 = portX m hm 2 0 + ε ∧ cs 1 = -2 ∧ 0 < cs 2 at hs
    have hsclosed : (lastWidthClock m hm zeroWidth - firstWidthClock m hm zeroWidth) * (s : ℝ) ∈
        Icc (rootRadius m hm / 2) (rootRadius m hm) := ⟨hs.1.1.le, hs.1.2.le⟩
    have hscoords := CapTwoActiveInterval.portTwoRemoved_physicalCore1_interval_coordinates m hm s hsclosed
    rcases hscoords with ⟨hsangle, hsvec⟩
    rw [hsangle] at hsvec
    have hsx := congrArg (fun v : DoubleTwistSeifertPositiveBandSurface.Space => v 0) hsvec
    change cs 0 = portX m hm 2 0 + rs * Real.cos (-(Real.pi / 2) *
      DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (rs^2)) at hsx
    have hsroot : rs * Real.cos (-(Real.pi / 2) *
        DoubleTwistSeifertGlobalPortRotation.radialCutoff ρ (rs^2)) = ε := by linarith [hs.2.1, hsx]
    have hrs : rs = r := hunique rs ⟨hs.1, hsroot⟩
    apply Subtype.ext
    have he : Δ * (s : ℝ) = Δ * (t : ℝ) := by
      change rs = Δ * (t : ℝ)
      rw [hrs, hclock]
    exact mul_left_cancel₀ (ne_of_gt hΔ) he

#check exists_unique_radial_scalar_root
#check exists_unique_capTwo_core_level
#print axioms exists_unique_radial_scalar_root
#print axioms exists_unique_capTwo_core_level
#print exists_unique_radial_scalar_root
#print exists_unique_capTwo_core_level
end KnotHolonomy.ProofExecution20261018.Task0302.CapTwoScalarRoot
