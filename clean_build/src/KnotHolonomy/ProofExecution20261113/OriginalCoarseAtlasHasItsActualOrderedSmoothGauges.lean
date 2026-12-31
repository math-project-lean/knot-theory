import KnotHolonomy.ProofExecution20261113.OriginalCoarseAtlasHasItsActualMarkedSmoothedLog
import KnotHolonomy.ProofExecution20261113.OriginalCoarseLogPathHasItsActualOrderedGauge

noncomputable section

open Set Filter
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open scoped _root_.Topology ContDiff BigOperators InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalCoarseAtlasHasItsActualOrderedSmoothGauges

def ExpectedWholeB2689 : Prop :=
  let E := EuclideanSpace ℝ (Fin 4)
  let A := ASDAdjoint.AdjointModel
  let V := SU2Model
  let Op := V →L[ℂ] V
  let toOp : A → Op := ASDAdjoint.AdjointFiber.toEnd V
  let twoDet := fun (v w : V) => v 0 * w 1 - v 1 * w 0
  let SU := fun (g : Op) =>
    (∀ v w : V, inner ℂ (g v) (g w) = inner ℂ v w) ∧
    ∀ v w : V, twoDet (g v) (g w) = twoDet v w
  ∀ (I : Type) [Fintype I]
    (K U Z F : I → Set E) (retract : I → E → E) (log : I → E → A)
    (cartan : I → A →L[ℝ] A) (χ η : I → E → ℝ)
    (overlap : I → I → Set E) (rechart : I → I → E → E)
    (changeFrame : I → I → E → A →L[ℝ] A) (weight : I → I → E → ℝ)
    (radius ε : ℝ)
    (original : I → E → Op) (c firstLine : I → Op)
    (frame frameInv : I → I → E → Op),
    (∀ i, IsCompact (K i) ∧ IsOpen (U i) ∧ K i ⊆ U i ∧ Z i ⊆ K i ∧ F i ⊆ K i) →
    (∀ i, ContinuousOn (log i) (U i) ∧ ContDiff ℝ ∞ (retract i) ∧
      ContDiff ℝ ∞ (χ i) ∧ ContDiff ℝ ∞ (η i)) →
    (∀ i z, z ∈ Z i → retract i z = z ∧ χ i z = 1) →
    (∀ i x, x ∈ K i → χ i x ≠ 0 → retract i x ∈ Z i) →
    (∀ i x, x ∈ K i → 0 ≤ χ i x ∧ χ i x ≤ 1 ∧ 0 ≤ η i x ∧ η i x ≤ 1) →
    (∀ i x, x ∈ F i → η i x = 0) →
    (∀ i x, x ∈ K i → η i x • log i x = log i x) →
    (∀ i a, cartan i (cartan i a) = cartan i a) →
    (∀ i z, z ∈ Z i → cartan i (log i z) = log i z) →
    (∀ i j, IsOpen (overlap i j) ∧ ContDiffOn ℝ ∞ (rechart i j) (overlap i j) ∧
      ContDiffOn ℝ ∞ (changeFrame i j) (overlap i j) ∧
      ContDiffOn ℝ ∞ (weight i j) (U i) ∧ tsupport (weight i j) ∩ U i ⊆ overlap i j) →
    (∀ i x, x ∈ K i → (∀ j, 0 ≤ weight i j x) ∧ (∑ j : I, weight i j x) = 1) →
    (∀ i j x, x ∈ K i → x ∈ overlap i j →
      rechart i j x ∈ K j ∧
      changeFrame i j x (log j (rechart i j x)) = log i x ∧
      ∀ a : A, ‖changeFrame i j x a‖ = ‖a‖) →
    (∀ i j k x, x ∈ K i → x ∈ overlap i j →
      weight i k x = weight j k (rechart i j x)) →
    (∀ i j k x, x ∈ K i → x ∈ overlap i j → weight i k x ≠ 0 →
      rechart j k (rechart i j x) = rechart i k x ∧
      (changeFrame i j x).comp (changeFrame j k (rechart i j x)) = changeFrame i k x) →
    (∀ i j z, z ∈ Z i → weight i j z ≠ 0 → rechart i j z ∈ Z j ∧
      ∀ a : A, cartan i (changeFrame i j z a) = changeFrame i j z (cartan j a)) →
    (∀ i j x, x ∈ F i → weight i j x ≠ 0 → rechart i j x ∈ F j) →
    0 < ε → ε ≤ radius / 2 → (∀ i x, x ∈ K i → ‖log i x‖ ≤ radius / 2) →
    (∀ i v, firstLine i v = EuclideanSpace.single (0 : Fin 2) (v 0)) →
    (∀ i a, cartan i a = a → Commute (firstLine i) (toOp a)) →
    (∀ i, SU (c i) ∧ Commute (firstLine i) (c i)) →
    (∀ i x, x ∈ K i → original i x = c i * NormedSpace.exp (toOp (log i x))) →
    (∀ i j x, x ∈ K i → x ∈ overlap i j →
      SU (frame i j x) ∧ frame i j x * frameInv i j x = 1 ∧
      frameInv i j x * frame i j x = 1 ∧
      SemiconjBy (frame i j x) (c j) (c i) ∧
      ∀ a, SemiconjBy (frame i j x) (toOp a) (toOp (changeFrame i j x a))) →
    ∃ (localSmooth smooth : I → E → A),
      (∀ i, ContDiff ℝ ∞ (localSmooth i)) ∧
      (∀ i x, smooth i x =
        ∑ j : I, weight i j x • changeFrame i j x (localSmooth j (rechart i j x))) ∧
      (∀ i, ContDiffOn ℝ ∞ (smooth i) (U i)) ∧
      (∀ i x, x ∈ K i → ‖smooth i x - log i x‖ < ε) ∧
      let path := fun i (p : ℝ × E) => (1 - p.1) • log i p.2 + p.1 • smooth i p.2
      let H := fun i (p : ℝ × E) => c i * NormedSpace.exp (toOp (path i p))
      let smoothGauge := fun i x => c i * NormedSpace.exp (toOp (smooth i x))
      (∀ i, ContDiffOn ℝ ∞ (smoothGauge i) (U i)) ∧
      (∀ i, ContinuousOn (H i) (Icc (0 : ℝ) 1 ×ˢ K i)) ∧
      (∀ i x, x ∈ K i → H i (0, x) = original i x ∧ H i (1, x) = smoothGauge i x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i x, x ∈ K i → SU (H i (t,x)) ∧ ‖path i (t,x)‖ < radius) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i j x, x ∈ K i → x ∈ overlap i j →
        H i (t,x) = frame i j x * H j (t,rechart i j x) * frameInv i j x) ∧
      (∀ i j x, x ∈ K i → x ∈ overlap i j →
        smoothGauge i x = frame i j x * smoothGauge j (rechart i j x) * frameInv i j x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i z, z ∈ Z i →
        Commute (firstLine i) (H i (t,z)) ∧
        ∀ v : V, H i (t,z) (EuclideanSpace.single (0 : Fin 2) (v 0)) =
          EuclideanSpace.single (0 : Fin 2) ((H i (t,z)) v 0)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ i x, x ∈ F i → H i (t,x) = c i

open private actual_exp_su su_operator_mul same_log_gauge_smooth same_log_gauge_commutes
  ordered_first_read from KnotHolonomy.ProofExecution20261113.OriginalCoarseLogPathHasItsActualOrderedGauge

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem the_same_coarse_atlas_has_its_actual_ordered_smooth_gauges : ExpectedWholeB2689 := by
  delta ExpectedWholeB2689
  intro E A V Op toOp twoDet SU I _ K U Z F retract log cartan χ η overlap rechart changeFrame weight
    radius ε original c firstLine frame frameInv
    hSets hInputs hRetAxis hRetInto hRange hEtaZero hEtaLog hIdem hAxisLog
    hOverlap hWeight hRead hSameWeight hCocycle hAxisTransport hOuterTransport hε hεRadius hRadius
    hFirst hCartComm hSUc hOriginal hFrame
  obtain ⟨localSmooth, smooth, hLocal, hSum, hSmooth, hNear, _, _, _,
      hPath, hEnds, hBound, hPathGlue, hAxisPath, hOuterPath⟩ :=
    OriginalCoarseAtlasHasItsActualMarkedSmoothedLog.the_same_coarse_atlas_has_its_actual_marked_smoothed_log
      I K U Z F retract log cartan χ η overlap rechart changeFrame weight radius ε
      hSets hInputs hRetAxis hRetInto hRange hEtaZero hEtaLog hIdem hAxisLog
      hOverlap hWeight hRead hSameWeight hCocycle hAxisTransport hOuterTransport hε hεRadius hRadius
  refine ⟨localSmooth, smooth, hLocal, hSum, hSmooth, hNear, ?_⟩
  intro path H smoothGauge
  let gauge (i : I) (a : A) : Op := c i * NormedSpace.exp (toOp a)
  have hGauge (i : I) : ContDiff ℝ ∞ (gauge i) := same_log_gauge_smooth (c i)
  have hEndpoints (i : I) (x : E) (hx : x ∈ K i) :
      H i (0, x) = original i x ∧ H i (1, x) = smoothGauge i x :=
    ⟨(congrArg (gauge i) (hEnds i x).1).trans (hOriginal i x hx).symm,
      congrArg (gauge i) (hEnds i x).2⟩
  have hConjugate (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (i j : I) (x : E)
      (hx : x ∈ K i) (ho : x ∈ overlap i j) :
      H i (t, x) = frame i j x * H j (t, rechart i j x) * frameInv i j x := by
    obtain ⟨_, hInv, _, hConstant, hFrameLog⟩ := hFrame i j x hx ho
    have hLog :
        SemiconjBy (frame i j x) (toOp (path j (t, rechart i j x))) (toOp (path i (t, x))) := by
      have hPathRead : changeFrame i j x (path j (t, rechart i j x)) = path i (t, x) :=
        hPathGlue t ht i j x hx ho
      rw [← hPathRead]
      exact hFrameLog _
    let +nondep : NormedAlgebra ℚ Op :=
      NormedAlgebra.restrictScalars ℚ ℂ (SU2Model →L[ℂ] SU2Model)
    have hGaugeRead : SemiconjBy (frame i j x) (H j (t, rechart i j x)) (H i (t, x)) :=
      hConstant.mul_right hLog.exp_right
    symm
    rw [hGaugeRead.eq, mul_assoc, hInv, mul_one]
  refine ⟨fun i => (hGauge i).comp_contDiffOn (hSmooth i),
    fun i => (hGauge i).continuous.comp_continuousOn (hPath i),
    hEndpoints, ?_, hConjugate, ?_, ?_, ?_⟩
  · intro t ht i x hx
    exact ⟨su_operator_mul (hSUc i).1 (actual_exp_su (path i (t, x))), hBound t ht i x hx⟩
  · intro i j x hx ho
    have hy : rechart i j x ∈ K j := (hRead i j x hx ho).1
    rw [← (hEndpoints i x hx).2, ← (hEndpoints j (rechart i j x) hy).2]
    exact hConjugate 1 (by simp) i j x hx ho
  · intro t ht i z hz
    have hComm : Commute (firstLine i) (H i (t, z)) :=
      same_log_gauge_commutes (hSUc i).2 (hCartComm i (path i (t, z)) (hAxisPath t ht i z hz))
    refine ⟨hComm, ?_⟩
    intro v
    exact ordered_first_read hComm (hFirst i) v
  · intro t ht i x hx
    have hZero : path i (t, x) = 0 := hOuterPath t ht i x hx
    calc
      H i (t, x) = c i * NormedSpace.exp (0 : Op) := congrArg (gauge i) hZero
      _ = c i := by rw [NormedSpace.exp_zero, mul_one]

end KnotHolonomy.ProofExecution20261113.OriginalCoarseAtlasHasItsActualOrderedSmoothGauges
