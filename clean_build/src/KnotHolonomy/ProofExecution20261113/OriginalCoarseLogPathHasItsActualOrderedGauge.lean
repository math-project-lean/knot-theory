import KnotHolonomy.ProofExecution20261113.OriginalASDEndHasItsActualSmallAdjointLogarithm
import KnotHolonomy.ProofExecution20261113.OriginalCoarseLogHasItsActualAxisPreservingSmoothing

noncomputable section

open Set
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open scoped _root_.Topology ContDiff InnerProductSpace ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalCoarseLogPathHasItsActualOrderedGauge

def ExpectedWholeB2680 : Prop :=
  let E := EuclideanSpace ℝ (Fin 4)
  let V := SU2Model
  let A := ASDAdjoint.AdjointModel
  let Op := V →L[ℂ] V
  let toOp : A → Op := ASDAdjoint.AdjointFiber.toEnd V
  let twoDet := fun (v w : V) => v 0 * w 1 - v 1 * w 0
  let SU := fun (g : Op) =>
    (∀ v w : V, inner ℂ (g v) (g w) = inner ℂ v w) ∧
    ∀ v w : V, twoDet (g v) (g w) = twoDet v w
  ∀ (K U Z F : Set E) (retract : E → E) (log : E → A)
    (cartan : A →L[ℝ] A) (χ η : E → ℝ) (r ε : ℝ)
    (original : E → Op) (c firstLine : Op),
    IsCompact K → IsOpen U → K ⊆ U → Z ⊆ K → F ⊆ K →
    ContinuousOn log U → ContDiff ℝ ∞ retract → ContDiff ℝ ∞ χ → ContDiff ℝ ∞ η →
    (∀ z ∈ Z, retract z = z ∧ χ z = 1) →
    (∀ x ∈ K, χ x ≠ 0 → retract x ∈ Z) →
    (∀ x ∈ K, 0 ≤ χ x ∧ χ x ≤ 1 ∧ 0 ≤ η x ∧ η x ≤ 1) →
    (∀ x ∈ F, η x = 0) →
    (∀ x ∈ K, η x • log x = log x) →
    (∀ a : A, cartan (cartan a) = cartan a) →
    (∀ z ∈ Z, cartan (log z) = log z) →
    0 < ε → ε ≤ r / 2 → (∀ x ∈ K, ‖log x‖ ≤ r / 2) →
    (∀ v : V, firstLine v = EuclideanSpace.single (0 : Fin 2) (v 0)) →
    (∀ a : A, cartan a = a → Commute firstLine (toOp a)) →
    SU c → Commute firstLine c →
    (∀ x ∈ K, original x = c * NormedSpace.exp (toOp (log x))) →
    ∃ smoothLog : E → A, ContDiff ℝ ∞ smoothLog ∧
      (∀ x ∈ K, ‖smoothLog x - log x‖ < ε) ∧
      let L : ℝ × E → A := fun p => (1 - p.1) • log p.2 + p.1 • smoothLog p.2
      let H : ℝ × E → Op := fun p => c * NormedSpace.exp (toOp (L p))
      let smoothGauge : E → Op := fun x => c * NormedSpace.exp (toOp (smoothLog x))
      ContDiff ℝ ∞ smoothGauge ∧ ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ K) ∧
      (∀ x ∈ K, H (0, x) = original x ∧ H (1, x) = smoothGauge x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, SU (H (t, x)) ∧ ‖L (t, x)‖ < r) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Z, Commute firstLine (H (t, z)) ∧
        ∀ v : V, (H (t, z)) (EuclideanSpace.single (0 : Fin 2) (v 0)) =
          EuclideanSpace.single (0 : Fin 2) ((H (t, z)) v 0)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ F, H (t, x) = c

set_option Elab.async false

open scoped BigOperators

private abbrev Base := EuclideanSpace ℝ (Fin 4)
private abbrev Model := SU2Model
private abbrev Lie := ASDAdjoint.AdjointModel
private abbrev Operator := Model →L[ℂ] Model
private abbrev toOperator : Lie → Operator := ASDAdjoint.AdjointFiber.toEnd Model

private abbrev pairDet (v w : Model) : ℂ :=
  v 0 * w 1 - v 1 * w 0

private abbrev IsSU (g : Operator) : Prop :=
  (∀ v w : Model, inner ℂ (g v) (g w) = inner ℂ v w) ∧
    ∀ v w : Model, pairDet (g v) (g w) = pairDet v w

private theorem actual_exp_su (a : Lie) : IsSU (NormedSpace.exp (toOperator a)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hExpSU, _⟩ :=
    OriginalASDEndHasItsActualSmallAdjointLogarithm.the_original_end_su2_has_its_smooth_equivariant_small_adjoint_logarithm
  let e := ASDAdjoint.FrobeniusEnd.operatorEquiv Model
  let g := NormedSpace.exp (toOperator a)
  have h : IsSU (ASDAdjoint.FrobeniusEnd.toEnd Model (e.symm g)) := hExpSU a
  have hOp : ASDAdjoint.FrobeniusEnd.toEnd Model (e.symm g) = g := e.apply_symm_apply g
  exact (congrArg IsSU hOp).mp h

private theorem su_operator_mul {g h : Operator} (hg : IsSU g) (hh : IsSU h) : IsSU (g * h) := by
  constructor
  · intro v w
    exact (hg.1 (h v) (h w)).trans (hh.1 v w)
  · intro v w
    exact (hg.2 (h v) (h w)).trans (hh.2 v w)

private theorem same_log_gauge_smooth (c : Operator) :
    ContDiff ℝ ∞ (fun a : Lie => c * NormedSpace.exp (toOperator a)) := by
  have hExp : ContDiff ℝ ∞ (NormedSpace.exp : Operator → Operator) :=
    (show AnalyticOnNhd ℝ (NormedSpace.exp : Operator → Operator) Set.univ from
      fun a _ => NormedSpace.exp_analytic (𝕂 := ℝ) a).contDiff
  have hTo : ContDiff ℝ ∞ toOperator :=
    (ASDAdjoint.AdjointFiber.endInclusion Model).contDiff
  exact contDiff_const.mul (hExp.comp hTo)

private theorem same_log_gauge_commutes {c firstLine : Operator} {a : Lie}
    (hc : Commute firstLine c) (ha : Commute firstLine (toOperator a)) :
    Commute firstLine (c * NormedSpace.exp (toOperator a)) :=
  hc.mul_right ha.exp_right

private theorem ordered_first_read {g firstLine : Operator}
    (h : Commute firstLine g)
    (hFirst : ∀ v : Model, firstLine v = EuclideanSpace.single (0 : Fin 2) (v 0))
    (v : Model) :
    g (EuclideanSpace.single (0 : Fin 2) (v 0)) =
      EuclideanSpace.single (0 : Fin 2) (g v 0) := by
  have hv : firstLine (g v) = g (firstLine v) :=
    congrArg (fun L : Operator => L v) h.eq
  rw [hFirst (g v), hFirst v] at hv
  exact hv.symm

set_option maxHeartbeats 1000000 in
theorem the_same_coarse_log_path_has_its_actual_ordered_gauge :
    ExpectedWholeB2680 := by
  dsimp only [ExpectedWholeB2680]
  intro K U Z F retract log cartan χ η r ε original c firstLine
    hK hU hKU hZ hF hLog hRetract hχ hη hZRead hχSupp hCut hFη hηLog hProj hCartLog
    hε hεr hSmall hFirst hCartComm hSUc hcComm hOriginal
  obtain ⟨smoothLog, hSmooth, hNear, _, _, hPath, hEnds, hBound, hCartPath, hFlatPath⟩ :=
    OriginalCoarseLogHasItsActualAxisPreservingSmoothing.the_same_coarse_log_has_its_actual_axis_preserving_smoothing
      K U Z F retract log cartan χ η r ε hK hU hKU hZ hF hLog hRetract hχ hη
      hZRead hχSupp hCut hFη hηLog hProj hCartLog hε hεr hSmall
  refine ⟨smoothLog, hSmooth, hNear, ?_⟩
  let L : ℝ × Base → Lie := fun p => (1 - p.1) • log p.2 + p.1 • smoothLog p.2
  let H : ℝ × Base → Operator := fun p => c * NormedSpace.exp (toOperator (L p))
  let smoothGauge : Base → Operator := fun x => c * NormedSpace.exp (toOperator (smoothLog x))
  have hGauge : ContDiff ℝ ∞ (fun a : Lie => c * NormedSpace.exp (toOperator a)) :=
    same_log_gauge_smooth c
  refine ⟨hGauge.comp hSmooth, hGauge.continuous.comp_continuousOn hPath, ?_, ?_, ?_, ?_⟩
  · intro x hx
    constructor
    · change c * NormedSpace.exp (toOperator (L (0, x))) = original x
      have hZero : L (0, x) = log x := (hEnds x).1
      exact (congrArg (fun a : Lie => c * NormedSpace.exp (toOperator a)) hZero).trans
        (hOriginal x hx).symm
    · change c * NormedSpace.exp (toOperator (L (1, x))) = smoothGauge x
      exact congrArg (fun a : Lie => c * NormedSpace.exp (toOperator a)) (hEnds x).2
  · intro t ht x hx
    exact ⟨su_operator_mul hSUc (actual_exp_su (L (t, x))), (hBound t ht x hx).2⟩
  · intro t ht z hz
    have hComm : Commute firstLine (H (t, z)) :=
      same_log_gauge_commutes hcComm (hCartComm (L (t, z)) (hCartPath t ht z hz))
    exact ⟨hComm, ordered_first_read hComm hFirst⟩
  · intro t ht x hx
    change c * NormedSpace.exp (toOperator (L (t, x))) = c
    have hZero : L (t, x) = 0 := hFlatPath t ht x hx
    calc
      _ = c * NormedSpace.exp (0 : Operator) :=
        congrArg (fun a : Lie => c * NormedSpace.exp (toOperator a)) hZero
      _ = _ := by rw [NormedSpace.exp_zero, mul_one]

end KnotHolonomy.ProofExecution20261113.OriginalCoarseLogPathHasItsActualOrderedGauge
