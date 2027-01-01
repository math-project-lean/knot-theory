import PairMotion036
import PhaseGauge036
import RegularizedBoundary036

noncomputable section

open Filter Topology

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem transport_phase (t : ℝ) (a d e h : Axis2 → ℝ) (f g P : Axis2 → Axis2)
    (Q : Axis2 → Axis2 →L[ℝ] Axis2) (x : Axis2)
    (hg : DifferentiableAt ℝ g (P x)) (hf : DifferentiableAt ℝ f x)
    (hP : DifferentiableAt ℝ P x) (hQ : DifferentiableAt ℝ Q x)
    (he : ∀ᶠ y in 𝓝 x, g (P y) = Q y (f y))
    (hn : normTwo (Q x (f x)) = normTwo (f x))
    (hdet : (Q x).det * (Q x).det = 1)
    (hs : (Q x).det * (fderiv ℝ P x).det = |(fderiv ℝ P x).det|)
    (hc : ∀ v z, fderiv ℝ Q x v z +
        pairRead e h (P x) (fderiv ℝ P x v) • planeTurn (Q x z) =
      Q x (pairRead a d x v • planeTurn z)) :
    ∃ r : ℝ, r * (fderiv ℝ P x).det = |(fderiv ℝ P x).det| ∧
      ∀ z, pairRead (adjustedSlot t f a 0) (adjustedSlot t f d 1) x z =
        r * pairRead (adjustedSlot t g e 0) (adjustedSlot t g h 1) (P x) (fderiv ℝ P x z) := by
  refine ⟨(Q x).det, hs, fun z => ?_⟩
  rw [show pairRead (adjustedSlot t f a 0) (adjustedSlot t f d 1) x z = _ from phase_read t f a d x z,
    show pairRead (adjustedSlot t g e 0) (adjustedSlot t g h 1) (P x) (fderiv ℝ P x z) = _ from
      phase_read t g e h (P x) (fderiv ℝ P x z)]
  have hPhase := phase_change t f g P Q x hg hf hP hQ he hn
    (pairRead a d x z) (pairRead e h (P x) (fderiv ℝ P x z)) z (hc z)
  have hScaled := congrArg (fun k : ℝ => (Q x).det * k) hPhase
  rw [← mul_assoc ((Q x).det) ((Q x).det), hdet, one_mul] at hScaled
  exact hScaled.symm

theorem jacSign_transition (f g P : Axis2 → Axis2)
    (Q : Axis2 → Axis2 →L[ℝ] Axis2) (x : Axis2)
    (hg : DifferentiableAt ℝ g (P x)) (hf : DifferentiableAt ℝ f x)
    (hP : DifferentiableAt ℝ P x) (hQ : DifferentiableAt ℝ Q x)
    (he : ∀ᶠ y in 𝓝 x, g (P y) = Q y (f y))
    (hdet : (Q x).det * (Q x).det = 1)
    (hs : (Q x).det * (fderiv ℝ P x).det = |(fderiv ℝ P x).det|)
    (hp : (fderiv ℝ P x).det ≠ 0) (hz : f x = 0) :
    jacSign f x = jacSign g (P x) := by
  have hGerm : (fun y => g (P y)) =ᶠ[𝓝 x] (fun y => Q y (f y)) := he
  have hLeft : HasFDerivAt (fun y => g (P y))
      ((fderiv ℝ g (P x)).comp (fderiv ℝ P x)) x :=
    hg.hasFDerivAt.comp x hP.hasFDerivAt
  have hRight : HasFDerivAt (fun y => Q y (f y))
      ((Q x).comp (fderiv ℝ f x) + (fderiv ℝ Q x).flip (f x)) x :=
    hQ.hasFDerivAt.clm_apply hf.hasFDerivAt
  have hDeriv : (fderiv ℝ g (P x)).comp (fderiv ℝ P x) =
      (Q x).comp (fderiv ℝ f x) := by
    simpa only [hz, map_zero, add_zero] using
      hLeft.fderiv.symm.trans ((hGerm.fderiv_eq (𝕜 := ℝ)).trans hRight.fderiv)
  let J := (fderiv ℝ P x).det
  let A := (fderiv ℝ f x).det
  let B := (fderiv ℝ g (P x)).det
  let q := (Q x).det
  have hMul : B * J = q * A := by
    have h := congrArg (fun L : Axis2 →L[ℝ] Axis2 => L.det) hDeriv
    change LinearMap.det ((fderiv ℝ g (P x)).toLinearMap.comp (fderiv ℝ P x).toLinearMap) =
      LinearMap.det ((Q x).toLinearMap.comp (fderiv ℝ f x).toLinearMap) at h
    simpa only [LinearMap.det_comp] using h
  have hs' : q * J = |J| := hs
  have hdet' : q * q = 1 := hdet
  have hRel : B * |J| = A := by
    calc
      _ = B * (q * J) := by rw [hs']
      _ = q * (B * J) := by ring
      _ = _ := by rw [hMul, ← mul_assoc, hdet', one_mul]
  change (if 0 < A then (1 : ℝ) else -1) = (if 0 < B then (1 : ℝ) else -1)
  by_cases hB : 0 < B
  · have hA : 0 < A := hRel ▸ mul_pos hB (abs_pos.mpr hp)
    rw [if_pos hA, if_pos hB]
  · have hA : ¬ 0 < A := by
      rw [← hRel]
      exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hB) (abs_nonneg J))
    rw [if_neg hA, if_neg hB]

#print axioms transport_phase
#print axioms jacSign_transition

end Knot036.Chart

end

