import KnotHolonomy.ProofExecution20261018.Task0302CapTwoHorizontalPair

/-! Closed original SECOND core-loop clocks and the actual time1 Gauss north criterion.
The FIRST cap2 carrier identity remains an explicit chart input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.CapTwoGaussBridge
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface
open DoubleTwistSeifertGlobalPortSources BowlConnector StemRemoval OffDiagonalTenShear

private theorem normalized_eq_north_iff (D : TargetLinkingGaussMap.E3) (hD : D ≠ 0) :
    ‖D‖⁻¹ • D = (WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) : TargetLinkingGaussMap.E3) ↔
      D 0 = 0 ∧ D 1 = 0 ∧ 0 < D 2 := by
  let n : TargetLinkingGaussMap.E3 := WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ)
  change ‖D‖⁻¹ • D = n ↔ D 0 = 0 ∧ D 1 = 0 ∧ 0 < D 2
  have hi : 0 < ‖D‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hD)
  constructor
  · intro he
    have h0 := congrArg (fun v : TargetLinkingGaussMap.E3 => v 0) he
    have h1 := congrArg (fun v : TargetLinkingGaussMap.E3 => v 1) he
    have h2 := congrArg (fun v : TargetLinkingGaussMap.E3 => v 2) he
    change ‖D‖⁻¹ * D 0 = 0 at h0
    change ‖D‖⁻¹ * D 1 = 0 at h1
    change ‖D‖⁻¹ * D 2 = 1 at h2
    refine ⟨(mul_eq_zero.mp h0).resolve_left (ne_of_gt hi),
      (mul_eq_zero.mp h1).resolve_left (ne_of_gt hi), ?_⟩
    by_contra hn
    have hnp : ‖D‖⁻¹ * D 2 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hi.le (le_of_not_gt hn)
    linarith
  · rintro ⟨h0, h1, h2⟩
    have hsingle : n = PiLp.single 2 (2 : Fin 3) (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [n]
    have hn : ‖n‖ = 1 := by simp only [hsingle, PiLp.norm_single, norm_one]
    have hv : D = D 2 • n := by
      ext i
      fin_cases i <;> simp [n, h0, h1]
    have hnorm : ‖D‖ = D 2 := by
      calc
        ‖D‖ = ‖D 2 • n‖ := congrArg norm hv
        _ = D 2 := by rw [norm_smul, hn, Real.norm_eq_abs, abs_of_pos h2, mul_one]
    calc
      ‖D‖⁻¹ • D = (D 2)⁻¹ • (D 2 • n) := by
        rw [hnorm]
        exact congrArg (fun v : TargetLinkingGaussMap.E3 => (D 2)⁻¹ • v) hv
      _ = n := by rw [smul_smul, inv_mul_cancel₀ (ne_of_gt h2), one_smul]

variable (m : ℕ) (hm : 0 < m)

private theorem physicalCore1_closed_clock (u v : unitInterval)
    (hv : (v : ℝ) = ((u : ℝ) + 2) / 4) :
    boundaryCoreLoop m hm 1 v = physicalCorePath m hm 1 u := by
  let A := (boundaryArc m hm 0 0 (1 : Fin 2) 0).map (bowlInclusion m hm).continuous
  let C := physicalCorePath m hm 1
  let B := (boundaryArc m hm 1 1 0 0).map (bowlInclusion m hm).continuous
  have hvlo : (1 : ℝ) / 2 ≤ (v : ℝ) := by rw [hv]; linarith [u.property.1]
  have hvhi : (v : ℝ) ≤ (3 : ℝ) / 4 := by rw [hv]; linarith [u.property.2]
  change boundaryCoreLoop m hm 1 v = C u
  calc
    _ = (A.trans (C.trans B)).extend (v : ℝ) :=
      ((A.trans (C.trans B)).extend_extends' v).symm
    _ = (C.trans B).extend (2 * (v : ℝ) - 1) :=
      Path.extend_trans_of_half_le A (C.trans B) hvlo
    _ = C.extend (2 * (2 * (v : ℝ) - 1)) :=
      Path.extend_trans_of_le_half C B (by linarith)
    _ = C.extend (u : ℝ) := by congr 1; rw [hv]; ring
    _ = C u := C.extend_extends' u

/-- Internally supplied SECOND loop clock, including both original core endpoints. -/
theorem exists_physicalCore1_loop_clock (u : unitInterval) : ∃ v : unitInterval,
    (v : ℝ) = ((u : ℝ) + 2) / 4 ∧
      boundaryCoreLoop m hm 1 v = physicalCorePath m hm 1 u ∧
      TargetLinkingGaussMap.closedLoopMap (boundaryCoreLoop m hm 1)
        ((v : ℝ) : TargetLinkingGaussMap.LoopCircle) = physicalCorePath m hm 1 u := by
  let v : unitInterval := ⟨((u : ℝ) + 2) / 4, by
    constructor <;> linarith [u.property.1, u.property.2]⟩
  have hv : (v : ℝ) = ((u : ℝ) + 2) / 4 := rfl
  have hpath := physicalCore1_closed_clock m hm u v hv
  refine ⟨v, hv, hpath, ?_⟩
  rw [TargetLinkingGaussMap.closedLoopMap_apply, hpath]

/-- Literal actual Gauss north iff the original ordered difference is vertical and positive.
The FIRST carrier identity is the remaining chart input, not an existence assertion. -/
theorem offDiagonalTen_north_iff (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (hεle : ε ≤ 1)
    (s u v : unitInterval) (hv : (v : ℝ) = ((u : ℝ) + 2) / 4) (y : ℝ)
    (hA : boundaryCoreLoop m hm 0 s = bowlInclusion m hm
      (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
        (portSource m hm 2 y))) :
    let p := KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
      (bowlInclusion m hm (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
        (portSource m hm 2 y)))
    let c := portTwoShearRemoval m hm 1
      (physicalCorePath m hm 1 u : DoubleTwistSeifertPositiveBandSurface.Space)
    (offDiagonalTenGaussMap m hm ε hε hεle (1 : unitInterval)
      (((s : ℝ) : TargetLinkingGaussMap.LoopCircle), ((v : ℝ) : TargetLinkingGaussMap.LoopCircle)) :
        TargetLinkingGaussMap.E3) = WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) ↔
      p 0 = c 0 ∧ p 1 = c 1 ∧ 0 < (c - p) 2 := by
  let ζ : TargetLinkingGaussMap.Torus :=
    (((s : ℝ) : TargetLinkingGaussMap.LoopCircle), ((v : ℝ) : TargetLinkingGaussMap.LoopCircle))
  let p := KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
    (bowlInclusion m hm (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm
      (portSource m hm 2 y)))
  let c := portTwoShearRemoval m hm 1
    (physicalCorePath m hm 1 u : DoubleTwistSeifertPositiveBandSurface.Space)
  let D : TargetLinkingGaussMap.E3 := TargetLinkingGaussMap.r3ToE3 c - TargetLinkingGaussMap.r3ToE3 p
  have hB : TargetLinkingGaussMap.closedLoopMap (boundaryCoreLoop m hm 1)
      ((v : ℝ) : TargetLinkingGaussMap.LoopCircle) = physicalCorePath m hm 1 u := by
    rw [TargetLinkingGaussMap.closedLoopMap_apply, physicalCore1_closed_clock m hm u v hv]
  have hAloop : TargetLinkingGaussMap.closedLoopMap (boundaryCoreLoop m hm 0)
      ((s : ℝ) : TargetLinkingGaussMap.LoopCircle) = bowlInclusion m hm
        (KnotHolonomy.Family.DoubleTwistSeifertNegativeBowl.bowlBoundaryCircle m hm (portSource m hm 2 y)) := by
    rw [TargetLinkingGaussMap.closedLoopMap_apply, hA]
  have hD : offDiagonalTenDifference m hm ε (1, ζ) = D := by
    change TargetLinkingGaussMap.r3ToE3 (portTwoShearRemoval m hm 1
        (TargetLinkingGaussMap.closedLoopMap (boundaryCoreLoop m hm 1)
          ((v : ℝ) : TargetLinkingGaussMap.LoopCircle) : DoubleTwistSeifertPositiveBandSurface.Space)) -
      TargetLinkingGaussMap.r3ToE3 (KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
        (TargetLinkingGaussMap.closedLoopMap (boundaryCoreLoop m hm 0)
          ((s : ℝ) : TargetLinkingGaussMap.LoopCircle))) = D
    rw [hB, hAloop]
  have hDne : D ≠ 0 := by
    simpa only [hD] using difference_ne_zero m hm ε hε hεle (1, ζ)
  have hGauss : (offDiagonalTenGaussMap m hm ε hε hεle (1 : unitInterval) ζ : TargetLinkingGaussMap.E3) =
      ‖D‖⁻¹ • D := by
    change ‖offDiagonalTenDifference m hm ε (1, ζ)‖⁻¹ • offDiagonalTenDifference m hm ε (1, ζ) = _
    rw [hD]
  change (offDiagonalTenGaussMap m hm ε hε hεle (1 : unitInterval) ζ : TargetLinkingGaussMap.E3) =
      WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ) ↔ p 0 = c 0 ∧ p 1 = c 1 ∧ 0 < (c - p) 2
  rw [hGauss, normalized_eq_north_iff D hDne]
  change (c 0 - p 0 = 0 ∧ c 1 - p 1 = 0 ∧ 0 < (c - p) 2) ↔
    p 0 = c 0 ∧ p 1 = c 1 ∧ 0 < (c - p) 2
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨(sub_eq_zero.mp h0).symm, (sub_eq_zero.mp h1).symm, h2⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨sub_eq_zero.mpr h0.symm, sub_eq_zero.mpr h1.symm, h2⟩

#check exists_physicalCore1_loop_clock
#check offDiagonalTen_north_iff
#print axioms exists_physicalCore1_loop_clock
#print axioms offDiagonalTen_north_iff
#print exists_physicalCore1_loop_clock
#print offDiagonalTen_north_iff
end KnotHolonomy.ProofExecution20261018.Task0302.CapTwoGaussBridge
