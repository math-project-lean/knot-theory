import KnotHolonomy.ProofExecution20261018.Task0302CapTwoFirstClock

/-! Injectivity on the original closed FIRST suffix and one actual torus north point
inside the stated full-closed-cap2/core chart. Other loop segments are not excluded. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.CapTwoSuffixFiber
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface
open DoubleTwistSeifertGlobalPortSources DoubleTwistSeifertGlobalBridgeCut
open DoubleTwistSeifertCircles DoubleTwistSeifertCarrierEndTrimming
open OrientedSmoothingClockOrder BowlConnector StemRemoval OffDiagonalTenShear
open CapTwoGaussBridge CapTwoFirstClock
variable (m : ℕ) (hm : 0 < m)

private theorem center_clock_bounds (a : Fin 4) :
    portClock m hm a 0 ∈ Icc ((data m hm).clock (portIndex a).val)
      ((data m hm).clock ((portIndex a).val + 1)) := by
  have hP := portalTime_pos m (portDart m hm a).1
  have hC := (capArcClock_strictMono m (portDart m hm a)).monotone
  have hlo : 0 ≤ capArcClock m (portDart m hm a) 0 := by
    simpa only [capArcClock_base] using
      hC (show -portalTime m (portDart m hm a).1 ≤ 0 by linarith)
  have hhi : capArcClock m (portDart m hm a) 0 ≤ capArcLength m (portDart m hm a) := hC hP.le
  have hc := (data m hm).clock_succ (portIndex a).val
  rw [(data m hm).lengthAt_eq (portIndex a).val (portIndex a).isLt, data_port_length] at hc
  unfold portClock
  simp only [portParameter, zero_div]
  constructor <;> linarith

private theorem physicalZero_suffix_formula (s : unitInterval) (hs : (3 : ℝ) / 4 ≤ (s : ℝ)) :
    boundaryCoreLoop m hm 0 s = bowlInclusion m hm
      (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
        (Circle.exp (DoubleTwistSeifertGlobalFilling.omega m hm *
          ((1 - (4 * (s : ℝ) - 3)) * portClock m hm 3 0 +
            (4 * (s : ℝ) - 3) * portClock m hm 1 0)))) := by
  let a : unitInterval := ⟨4 * (s : ℝ) - 3, by constructor <;> linarith [s.property.2]⟩
  let A := (boundaryArc m hm 0 0 (0 : Fin 2) 0).map (bowlInclusion m hm).continuous
  let C := physicalCorePath m hm 0
  let B := (boundaryArc m hm 0 1 0 0).map (bowlInclusion m hm).continuous
  have hpath : boundaryCoreLoop m hm 0 s = B a := by
    calc
      _ = (A.trans (C.trans B)).extend (s : ℝ) :=
        ((A.trans (C.trans B)).extend_extends' s).symm
      _ = (C.trans B).extend (2 * (s : ℝ) - 1) :=
        Path.extend_trans_of_half_le A (C.trans B) (by linarith)
      _ = B.extend (2 * (2 * (s : ℝ) - 1) - 1) :=
        Path.extend_trans_of_half_le C B (by linarith)
      _ = B.extend (a : ℝ) := by congr 1; change _ = 4 * (s : ℝ) - 3; ring
      _ = B a := B.extend_extends' a
  rw [hpath]
  change bowlInclusion m hm
    (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
      (Circle.exp ((1 - (a : ℝ)) * portAngle m hm (physicalEnd 0 1) 0 +
        (a : ℝ) * portAngle m hm (physicalEnd 0 0) 0))) = _
  have he3 : physicalEnd (0 : Fin 2) 1 = (3 : Fin 4) := rfl
  have he1 : physicalEnd (0 : Fin 2) 0 = (1 : Fin 4) := rfl
  rw [he3, he1]
  apply congrArg (bowlInclusion m hm)
  apply congrArg (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm)
  apply congrArg Circle.exp
  simp only [portAngle]
  change (1 - (4 * (s : ℝ) - 3)) *
      (DoubleTwistSeifertGlobalFilling.omega m hm * portClock m hm 3 0) +
    (4 * (s : ℝ) - 3) * (DoubleTwistSeifertGlobalFilling.omega m hm * portClock m hm 1 0) = _
  ring

/-- Actual FIRST loop injectivity is asserted only on its original closed suffix. -/
theorem boundaryCoreLoop_zero_suffix_injOn :
    InjOn (boundaryCoreLoop m hm 0) {s : unitInterval | (3 : ℝ) / 4 ≤ (s : ℝ)} := by
  let D := data m hm
  let P := D.period
  let T1 := portClock m hm 1 0
  let T3 := portClock m hm 3 0
  have h1 := center_clock_bounds m hm 1
  have h3 := center_clock_bounds m hm 3
  change D.clock 3 ≤ T1 ∧ T1 ≤ D.clock 4 at h1
  change D.clock 7 ≤ T3 ∧ T3 ≤ D.clock 8 at h3
  have h03 := D.clock_strict (by norm_num : 0 < 3) (by norm_num : 3 ≤ 8)
  have h47 := D.clock_strict (by norm_num : 4 < 7) (by norm_num : 7 ≤ 8)
  have hT1 : 0 < T1 := by
    have hc3 : 0 < D.clock 3 := by simpa only [D.clock_zero] using h03
    exact hc3.trans_le h1.1
  have h13 : T1 < T3 := h1.2.trans_lt (h47.trans_le h3.1)
  have hT3 : T3 ≤ P := h3.2
  have hP : 0 < P := D.period_pos
  let W : unitInterval → ℝ := fun s =>
    (1 - (4 * (s : ℝ) - 3)) * T3 + (4 * (s : ℝ) - 3) * T1
  have hW (s : unitInterval) (hs : (3 : ℝ) / 4 ≤ (s : ℝ)) : W s ∈ Icc T1 T3 := by
    have ha : 0 ≤ 4 * (s : ℝ) - 3 := by linarith
    have hb : 0 ≤ 1 - (4 * (s : ℝ) - 3) := by linarith [s.property.2]
    dsimp only [W]
    constructor
    · nlinarith [mul_nonneg hb (sub_nonneg.mpr h13.le)]
    · nlinarith [mul_nonneg ha (sub_nonneg.mpr h13.le)]
  intro s hs t ht he
  have hws := hW s hs
  have hwt := hW t ht
  rw [physicalZero_suffix_formula m hm s hs, physicalZero_suffix_formula m hm t ht] at he
  have hexp : Circle.exp (DoubleTwistSeifertGlobalFilling.omega m hm * W s) =
      Circle.exp (DoubleTwistSeifertGlobalFilling.omega m hm * W t) := by
    apply KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle_injective m hm
    apply Subtype.ext
    exact congrArg (fun w : PositiveCarrier m hm =>
      (w : DoubleTwistSeifertPositiveBandSurface.Space)) he
  have hcurve := congrArg D.circleCurve hexp
  change D.circleCurve (Circle.exp (2 * Real.pi / D.period * W s)) =
    D.circleCurve (Circle.exp (2 * Real.pi / D.period * W t)) at hcurve
  have hperiodic : D.periodicCurve (W s) = D.periodicCurve (W t) := by
    simpa only [D.circleCurve_scaled_exp] using hcurve
  obtain ⟨k, hk⟩ := D.periodicCurve_injective_mod (W s) (W t) hperiodic
  have hkreal : W s = W t + (k : ℝ) * P := by simpa only [zsmul_eq_mul] using hk
  have hkmul : -P < (k : ℝ) * P ∧ (k : ℝ) * P < P := by
    constructor <;> linarith [hws.1, hws.2, hwt.1, hwt.2]
  have hklo : (-1 : ℝ) < (k : ℝ) := by
    apply (mul_lt_mul_iff_of_pos_right hP).mp
    linarith [hkmul.1]
  have hkhi : (k : ℝ) < (1 : ℝ) := by
    apply (mul_lt_mul_iff_of_pos_right hP).mp
    linarith [hkmul.2]
  have hki : (-1 : ℤ) < k ∧ k < 1 := ⟨by exact_mod_cast hklo, by exact_mod_cast hkhi⟩
  have hk0 : k = 0 := by omega
  have hWeq : W s = W t := by simpa only [hk0, zero_zsmul, add_zero] using hk
  have hprod : (T3 - T1) * ((s : ℝ) - (t : ℝ)) = 0 := by
    dsimp only [W] at hWeq
    nlinarith [hWeq]
  apply Subtype.ext
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (ne_of_gt (sub_pos.mpr h13)))

/-- One actual torus north point in this literal cap2/core chart, not the whole fibre. -/
theorem exists_unique_capTwo_suffix_north_point : ∃ δ : ℝ, 0 < δ ∧
    ∀ (ε : ℝ) (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (hεle : ε ≤ 1), ε < δ →
      ∃! ζ : TargetLinkingGaussMap.Torus,
        (offDiagonalTenGaussMap m hm ε hε hεle (1 : unitInterval) ζ : TargetLinkingGaussMap.E3) =
          WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) ∧
        ∃ (y : ℝ) (u s v : unitInterval),
          y ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2) ∧
          (3 : ℝ) / 4 ≤ (s : ℝ) ∧
          boundaryCoreLoop m hm 0 s = bowlInclusion m hm
            (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
              (portSource m hm 2 y)) ∧
          (v : ℝ) = ((u : ℝ) + 2) / 4 ∧
          ζ = (((s : ℝ) : TargetLinkingGaussMap.LoopCircle),
            ((v : ℝ) : TargetLinkingGaussMap.LoopCircle)) := by
  obtain ⟨δ, hδ, hcoord⟩ := exists_unique_capTwo_north_coordinate_pair m hm
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hεle hεlt
  let Q : ℝ × unitInterval → Prop := fun q =>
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
  let R : TargetLinkingGaussMap.Torus → Prop := fun ζ =>
    (offDiagonalTenGaussMap m hm ε hε hεle (1 : unitInterval) ζ : TargetLinkingGaussMap.E3) =
      WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) ∧
    ∃ (y : ℝ) (u s v : unitInterval),
      y ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2) ∧
      (3 : ℝ) / 4 ≤ (s : ℝ) ∧
      boundaryCoreLoop m hm 0 s = bowlInclusion m hm
        (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
          (portSource m hm 2 y)) ∧
      (v : ℝ) = ((u : ℝ) + 2) / 4 ∧
      ζ = (((s : ℝ) : TargetLinkingGaussMap.LoopCircle),
        ((v : ℝ) : TargetLinkingGaussMap.LoopCircle))
  change ∃! ζ : TargetLinkingGaussMap.Torus, R ζ
  have hparent := hcoord ε hε hεle hεlt
  change ∃! q : ℝ × unitInterval, Q q at hparent
  obtain ⟨q, hq, hq_unique⟩ := hparent
  rcases hq with ⟨hy, sold, vold, hAold, hvold, hnold⟩
  have hhorizontal := (offDiagonalTen_north_iff m hm ε hε hεle sold q.2 vold hvold q.1 hAold).mp hnold
  obtain ⟨sstar, hsformula, hsrange, hAstar, hAstarloop⟩ := exists_capTwo_first_loop_clock m hm q.1 hy
  obtain ⟨vstar, hvstar, hBstar, hBstarloop⟩ := exists_physicalCore1_loop_clock m hm q.2
  let ζstar : TargetLinkingGaussMap.Torus :=
    (((sstar : ℝ) : TargetLinkingGaussMap.LoopCircle), ((vstar : ℝ) : TargetLinkingGaussMap.LoopCircle))
  have hnstar : (offDiagonalTenGaussMap m hm ε hε hεle (1 : unitInterval) ζstar :
      TargetLinkingGaussMap.E3) = WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) :=
    (offDiagonalTen_north_iff m hm ε hε hεle sstar q.2 vstar hvstar q.1 hAstar).mpr hhorizontal
  refine ⟨ζstar, ⟨hnstar, q.1, q.2, sstar, vstar, hy, hsrange.1.le, hAstar, hvstar, rfl⟩, ?_⟩
  intro ζ hζ
  rcases hζ with ⟨hn, y, u, s, v, hy', hs, hA, hv, hζ⟩
  have hnpair : (offDiagonalTenGaussMap m hm ε hε hεle (1 : unitInterval)
      (((s : ℝ) : TargetLinkingGaussMap.LoopCircle), ((v : ℝ) : TargetLinkingGaussMap.LoopCircle)) :
        TargetLinkingGaussMap.E3) = WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) := by
    simpa only [hζ] using hn
  have hqu : (y, u) = q := hq_unique (y, u) ⟨hy', s, v, hA, hv, hnpair⟩
  have hyq : y = q.1 := congrArg Prod.fst hqu
  have huq : u = q.2 := congrArg Prod.snd hqu
  have hAsame : boundaryCoreLoop m hm 0 s = boundaryCoreLoop m hm 0 sstar := by
    calc
      _ = bowlInclusion m hm
        (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
          (portSource m hm 2 y)) := hA
      _ = bowlInclusion m hm
        (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
          (portSource m hm 2 q.1)) := by rw [hyq]
      _ = _ := hAstar.symm
  have hsstar : s = sstar := boundaryCoreLoop_zero_suffix_injOn m hm hs hsrange.1.le hAsame
  have hvv : v = vstar := by
    apply Subtype.ext
    rw [hv, hvstar, huq]
  rw [hζ, hsstar, hvv]

#check boundaryCoreLoop_zero_suffix_injOn
#check exists_unique_capTwo_suffix_north_point
#print axioms boundaryCoreLoop_zero_suffix_injOn
#print axioms exists_unique_capTwo_suffix_north_point
#print boundaryCoreLoop_zero_suffix_injOn
#print exists_unique_capTwo_suffix_north_point
end KnotHolonomy.ProofExecution20261018.Task0302.CapTwoSuffixFiber
