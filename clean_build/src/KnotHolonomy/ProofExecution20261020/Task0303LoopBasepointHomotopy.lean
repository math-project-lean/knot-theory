import KnotHolonomy.Handoff20261011.TargetLinkingGaussMap
import Mathlib.Topology.Path
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.CompactOpen

/-! A constructed free homotopy removing a conjugating path.
The seam moves along p. A corrected clock removes both terminal pauses, and
closing a loop in C(I,X) preserves the entire original quotient-circle clock. -/
noncomputable section
open Set Topology
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

universe u
namespace KnotHolonomy.ProofExecution20261020.Task0303LoopBasepointHomotopy
open KnotHolonomy.Handoff20261011.TargetLinkingGaussMap
  (LoopCircle closedLoopMap closedLoopMap_apply unitInterval_coe_surjective)

private def coordinateSwap {A B : Type} [TopologicalSpace A] [TopologicalSpace B] :
    C(A × B, B × A) :=
  ⟨fun z => (z.2, z.1), continuous_snd.prodMk continuous_fst⟩

private def maxClock : C(unitInterval × unitInterval, unitInterval) where
  toFun z := ⟨max (z.1 : ℝ) (z.2 : ℝ),
    le_trans z.1.property.1 (le_max_left _ _),
    max_le z.1.property.2 z.2.property.2⟩
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_fst).max
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _

variable {X : Type u} [TopologicalSpace X]

private def tailPath {a b : X} (p : Path a b) (t : unitInterval) : Path (p t) b where
  toContinuousMap := p.toContinuousMap.comp (maxClock.curry t)
  source' := by
    change p (maxClock (t, 0)) = p t
    exact congrArg p (Subtype.ext (max_eq_left t.property.1))
  target' := by
    change p (maxClock (t, 1)) = b
    have hc : maxClock (t, 1) = 1 := Subtype.ext (max_eq_right t.property.2)
    rw [hc]
    exact p.target

private theorem tailPath_self {a b : X} (p : Path a b) (t : unitInterval) :
    tailPath p t t = p t :=
  congrArg p (Subtype.ext (max_self (t : ℝ)))

private theorem tailPath_zero {a b : X} (p : Path a b) (s : unitInterval) :
    tailPath p 0 s = p s :=
  congrArg p (Subtype.ext (max_eq_right s.property.1))

private theorem tailPath_joint {a b : X} (p : Path a b) :
    Continuous (fun z : unitInterval × unitInterval => tailPath p z.1 z.2) :=
  p.continuous.comp maxClock.continuous

private theorem trans_left_clock {a b c : X} (gamma : Path a b) (delta : Path b c)
    (s v : unitInterval) (hs : (s : ℝ) ≤ 1 / 2) (hv : 2 * (s : ℝ) = (v : ℝ)) :
    (gamma.trans delta) s = gamma v := by
  rw [Path.trans_apply, dite_eq_left hs]
  exact congrArg gamma (Subtype.ext hv)

private theorem trans_right_clock {a b c : X} (gamma : Path a b) (delta : Path b c)
    (s v : unitInterval) (hs : 1 / 2 < (s : ℝ)) (hv : 2 * (s : ℝ) - 1 = (v : ℝ)) :
    (gamma.trans delta) s = delta v := by
  rw [Path.trans_apply, dite_eq_right (not_le.mpr hs)]
  exact congrArg delta (Subtype.ext hv)

private theorem trans_pointwise
    {a0 b0 c0 a1 b1 c1 : X}
    (gamma0 : Path a0 b0) (gamma1 : Path a1 b1)
    (delta0 : Path b0 c0) (delta1 : Path b1 c1)
    (hg : ∀ s, gamma0 s = gamma1 s) (hd : ∀ s, delta0 s = delta1 s)
    (s : unitInterval) : (gamma0.trans delta0) s = (gamma1.trans delta1) s := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs with h
  · exact hg _
  · exact hd _

private def gamma {a b : X} (p : Path a b) (alpha : Path b b) (t : unitInterval) :
    Path (p t) (p t) :=
  (tailPath p t).trans (alpha.trans (tailPath p t).symm)

private theorem gamma_joint {a b : X} (p : Path a b) (alpha : Path b b) :
    Continuous (fun z : unitInterval × unitInterval => gamma p alpha z.1 z.2) := by
  have hr := Path.symm_continuous_family
    (fun t : unitInterval => tailPath p t) (tailPath_joint p)
  have hi := Path.trans_continuous_family
    (fun _ : unitInterval => alpha) (alpha.continuous.comp continuous_snd)
    (fun t : unitInterval => (tailPath p t).symm) hr
  exact Path.trans_continuous_family
    (fun t : unitInterval => tailPath p t) (tailPath_joint p)
    (fun t : unitInterval => alpha.trans (tailPath p t).symm) hi

private theorem gamma_zero {a b : X} (p : Path a b) (alpha : Path b b)
    (s : unitInterval) : gamma p alpha 0 s = (p.trans (alpha.trans p.symm)) s := by
  exact trans_pointwise (tailPath p 0) p
    (alpha.trans (tailPath p 0).symm) (alpha.trans p.symm)
    (tailPath_zero p)
    (fun v => trans_pointwise alpha alpha (tailPath p 0).symm p.symm
      (fun _ => rfl) (fun w => tailPath_zero p (unitInterval.symm w)) v) s

private def compressClock : C(unitInterval × unitInterval, unitInterval) where
  toFun z := ⟨(z.1 : ℝ) / 2 + (1 - 3 * (z.1 : ℝ) / 4) * (z.2 : ℝ), by
    constructor
    · have hc : 0 ≤ 1 - 3 * (z.1 : ℝ) / 4 := by linarith [z.1.property.2]
      have hp := mul_nonneg hc z.2.property.1
      nlinarith [z.1.property.1]
    · have hp : 0 ≤ (1 - (z.2 : ℝ)) * (1 - (z.1 : ℝ) / 2) :=
        mul_nonneg (by linarith [z.2.property.2]) (by linarith [z.1.property.2])
      have hq : 0 ≤ (z.2 : ℝ) * ((z.1 : ℝ) / 4) :=
        mul_nonneg z.2.property.1 (div_nonneg z.1.property.1 (by norm_num))
      nlinarith⟩
  continuous_toFun := by fun_prop

private theorem compressClock_zero (s : unitInterval) : compressClock (0, s) = s := by
  apply Subtype.ext
  change (0 : ℝ) / 2 + (1 - 3 * 0 / 4) * (s : ℝ) = (s : ℝ)
  ring

private theorem compressClock_left (t : unitInterval) :
    (compressClock (t, 0) : ℝ) = (t : ℝ) / 2 := by
  change (t : ℝ) / 2 + (1 - 3 * (t : ℝ) / 4) * 0 = (t : ℝ) / 2
  ring

private theorem compressClock_right (t : unitInterval) :
    (compressClock (t, 1) : ℝ) = 1 - (t : ℝ) / 4 := by
  change (t : ℝ) / 2 + (1 - 3 * (t : ℝ) / 4) * 1 = 1 - (t : ℝ) / 4
  ring

private theorem compressClock_one (s : unitInterval) :
    (compressClock (1, s) : ℝ) = 1 / 2 + (s : ℝ) / 4 := by
  change (1 : ℝ) / 2 + (1 - 3 * 1 / 4) * (s : ℝ) = 1 / 2 + (s : ℝ) / 4
  ring

private def filling {a b : X} (p : Path a b) (alpha : Path b b) :
    C(unitInterval × unitInterval, X) :=
  ⟨fun z => gamma p alpha z.1 (compressClock z),
    (gamma_joint p alpha).comp (continuous_fst.prodMk compressClock.continuous)⟩

private theorem filling_seam_zero {a b : X} (p : Path a b) (alpha : Path b b)
    (t : unitInterval) : filling p alpha (t, 0) = p t := by
  have hh : (compressClock (t, 0) : ℝ) ≤ 1 / 2 := by
    rw [compressClock_left]
    linarith [t.property.2]
  have hc : 2 * (compressClock (t, 0) : ℝ) = (t : ℝ) := by
    rw [compressClock_left]
    ring
  exact (trans_left_clock (tailPath p t) (alpha.trans (tailPath p t).symm)
    (compressClock (t, 0)) t hh hc).trans (tailPath_self p t)

private theorem filling_seam_one {a b : X} (p : Path a b) (alpha : Path b b)
    (t : unitInterval) : filling p alpha (t, 1) = p t := by
  by_cases ht : t = 1
  · subst t
    let v : unitInterval := ⟨1 / 2, by norm_num⟩
    have hu : (compressClock (1, 1) : ℝ) = 3 / 4 := by
      rw [compressClock_right]
      norm_num
    have ho : gamma p alpha 1 (compressClock (1, 1)) =
        (alpha.trans (tailPath p 1).symm) v :=
      trans_right_clock (tailPath p 1) (alpha.trans (tailPath p 1).symm)
        (compressClock (1, 1)) v (by rw [hu]; norm_num)
        (by rw [hu]; dsimp [v]; norm_num)
    have hi : (alpha.trans (tailPath p 1).symm) v = alpha 1 :=
      trans_left_clock alpha (tailPath p 1).symm v 1
        (by dsimp [v]; norm_num) (by dsimp [v]; norm_num)
    exact ho.trans (hi.trans (alpha.target.trans p.target.symm))
  · have htlt : (t : ℝ) < 1 := by
      by_contra hn
      have he : (t : ℝ) = 1 := le_antisymm t.property.2 (not_lt.mp hn)
      exact ht (Subtype.ext he)
    let v : unitInterval := ⟨1 - (t : ℝ) / 2, by
      constructor <;> linarith [t.property.1, t.property.2]⟩
    have hu : (compressClock (t, 1) : ℝ) = 1 - (t : ℝ) / 4 := compressClock_right t
    have ho : gamma p alpha t (compressClock (t, 1)) =
        (alpha.trans (tailPath p t).symm) v :=
      trans_right_clock (tailPath p t) (alpha.trans (tailPath p t).symm)
        (compressClock (t, 1)) v (by rw [hu]; linarith [t.property.2])
        (by rw [hu]; dsimp [v]; ring)
    have hi : (alpha.trans (tailPath p t).symm) v =
        (tailPath p t).symm (unitInterval.symm t) :=
      trans_right_clock alpha (tailPath p t).symm v (unitInterval.symm t)
        (by dsimp [v]; linarith)
        (by rw [unitInterval.coe_symm_eq]; dsimp [v]; ring)
    have hr : (tailPath p t).symm (unitInterval.symm t) = tailPath p t t := by
      change tailPath p t (unitInterval.symm (unitInterval.symm t)) = tailPath p t t
      rw [unitInterval.symm_symm]
    exact ho.trans (hi.trans (hr.trans (tailPath_self p t)))

private theorem filling_zero {a b : X} (p : Path a b) (alpha : Path b b)
    (s : unitInterval) : filling p alpha (0, s) = (p.trans (alpha.trans p.symm)) s :=
  (congrArg (gamma p alpha 0) (compressClock_zero s)).trans (gamma_zero p alpha s)

private theorem filling_one {a b : X} (p : Path a b) (alpha : Path b b)
    (s : unitInterval) : filling p alpha (1, s) = alpha s := by
  by_cases hs : s = 0
  · subst s
    exact (filling_seam_zero p alpha 1).trans (p.target.trans alpha.source.symm)
  · have hspos : 0 < (s : ℝ) := by
      by_contra hn
      have he : (s : ℝ) = 0 := le_antisymm (not_lt.mp hn) s.property.1
      exact hs (Subtype.ext he)
    let v : unitInterval := ⟨(s : ℝ) / 2, by
      constructor <;> linarith [s.property.1, s.property.2]⟩
    have hu : (compressClock (1, s) : ℝ) = 1 / 2 + (s : ℝ) / 4 := compressClock_one s
    have ho : gamma p alpha 1 (compressClock (1, s)) =
        (alpha.trans (tailPath p 1).symm) v :=
      trans_right_clock (tailPath p 1) (alpha.trans (tailPath p 1).symm)
        (compressClock (1, s)) v (by rw [hu]; linarith)
        (by rw [hu]; dsimp [v]; ring)
    have hi : (alpha.trans (tailPath p 1).symm) v = alpha s :=
      trans_left_clock alpha (tailPath p 1).symm v s
        (by dsimp [v]; linarith [s.property.2]) (by dsimp [v]; ring)
    exact ho.trans hi

private def seamLoop {a b : X} (p : Path a b) (alpha : Path b b) :
    Path p.toContinuousMap p.toContinuousMap where
  toContinuousMap := ((filling p alpha).comp coordinateSwap).curry
  source' := by
    apply ContinuousMap.ext
    intro t
    exact filling_seam_zero p alpha t
  target' := by
    apply ContinuousMap.ext
    intro t
    exact filling_seam_one p alpha t

private def closedFamily {a b : X} (p : Path a b) (alpha : Path b b) :
    C(unitInterval × LoopCircle, X) :=
  ((closedLoopMap (seamLoop p alpha)).uncurry).comp coordinateSwap

private theorem closedFamily_apply {a b : X} (p : Path a b) (alpha : Path b b)
    (t s : unitInterval) :
    closedFamily p alpha (t, ((s : ℝ) : LoopCircle)) = filling p alpha (t, s) :=
  congrArg (fun f : C(unitInterval, X) => f t) (closedLoopMap_apply (seamLoop p alpha) s)

private theorem closedFamily_zero {a b : X} (p : Path a b) (alpha : Path b b)
    (q : LoopCircle) :
    closedFamily p alpha (0, q) = closedLoopMap (p.trans (alpha.trans p.symm)) q := by
  rcases unitInterval_coe_surjective q with ⟨s, rfl⟩
  rw [closedFamily_apply, closedLoopMap_apply]
  exact filling_zero p alpha s

private theorem closedFamily_one {a b : X} (p : Path a b) (alpha : Path b b)
    (q : LoopCircle) : closedFamily p alpha (1, q) = closedLoopMap alpha q := by
  rcases unitInterval_coe_surjective q with ⟨s, rfl⟩
  rw [closedFamily_apply, closedLoopMap_apply]
  exact filling_one p alpha s

/-- A constructed free homotopy removes the conjugating path on the original clock. -/
def closedLoopConjugationHomotopy {a b : X} (p : Path a b) (alpha : Path b b) :
    (closedLoopMap (p.trans (alpha.trans p.symm))).Homotopy (closedLoopMap alpha) where
  toContinuousMap := closedFamily p alpha
  map_zero_left := closedFamily_zero p alpha
  map_one_left := closedFamily_one p alpha

end KnotHolonomy.ProofExecution20261020.Task0303LoopBasepointHomotopy