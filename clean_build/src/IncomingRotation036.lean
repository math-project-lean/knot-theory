import AxisRotation036

noncomputable section

namespace Knot036.Chart

open Gaussian
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261109
open SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110
  SourceActualIncomingBallNative001 SourceActualIncomingFrameCircle001 SourceActualIncomingMetricDeck001
open KnotHolonomy.Family
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private abbrev normalOne : Plane := KnotNormalFrame.unitNormal unknotRepresentative 1
private abbrev normalI : Plane := KnotNormalTwoFrame.secondNormal unknotRepresentative 1

private theorem normalOne_front : normalOne 0 = 0 ∧ normalOne 1 = 0 :=
  unknot_firstNormal_first_coordinates 1

private theorem normalI_entries :
    normalI 0 = 0 ∧ normalI 1 = 0 ∧ normalI 2 = -normalOne 3 ∧ normalI 3 = normalOne 2 := by
  have he : normalI = (-normalOne 3) • unit 2 + normalOne 2 • unit 3 :=
    (unknot_secondNormal_quarterTurn 1).trans (incomingNormalQuarterTurn_apply normalOne)
  rw [he]
  norm_num [unit, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single_apply]

private theorem incoming_embedding_entries (w : ℂ) :
    (incomingNormalEmbedding w : Plane) 0 = 0 ∧ (incomingNormalEmbedding w : Plane) 1 = 0 ∧
      (incomingNormalEmbedding w : Plane) 2 = w.re * normalOne 2 - w.im * normalOne 3 ∧
      (incomingNormalEmbedding w : Plane) 3 = w.re * normalOne 3 + w.im * normalOne 2 := by
  have he : incomingNormalEmbedding w = w.re • normalOne + w.im • normalI :=
    incomingNormalEmbedding_apply w
  rw [he]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, normalOne_front.1, normalOne_front.2,
    normalI_entries.1, normalI_entries.2.1, normalI_entries.2.2.1, normalI_entries.2.2.2,
    mul_zero, add_zero, mul_neg, ← sub_eq_add_neg, and_self]

private theorem normalOne_sq : (normalOne 2) ^ 2 + (normalOne 3) ^ 2 = 1 := by
  have he : incomingNormalEmbedding (1 : ℂ) = normalOne := by
    rw [incomingNormalEmbedding_apply]
    simp [normalOne]
  have hNorm : ‖normalOne‖ = 1 := by rw [← he, LinearIsometry.norm_map, norm_one]
  have hs : ‖normalOne‖ ^ 2 = 1 := by rw [hNorm, one_pow]
  simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs,
    normalOne_front.1, normalOne_front.2] using hs

private theorem embedding_unit_two :
    incomingNormalEmbedding (⟨normalOne 2, -normalOne 3⟩ : ℂ) = unit 2 := by
  have he := incoming_embedding_entries (⟨normalOne 2, -normalOne 3⟩ : ℂ)
  have h2 : (incomingNormalEmbedding (⟨normalOne 2, -normalOne 3⟩ : ℂ) : Plane) 2 = 1 := by
    rw [he.2.2.1]
    change normalOne 2 * normalOne 2 - (-normalOne 3) * normalOne 3 = 1
    nlinarith only [normalOne_sq]
  have h3 : (incomingNormalEmbedding (⟨normalOne 2, -normalOne 3⟩ : ℂ) : Plane) 3 = 0 := by
    rw [he.2.2.2]
    change normalOne 2 * normalOne 3 + (-normalOne 3) * normalOne 2 = 0
    ring
  apply PiLp.ext
  intro i
  change (incomingNormalEmbedding (⟨normalOne 2, -normalOne 3⟩ : ℂ) : Plane) i = unit 2 i
  fin_cases i <;> norm_num [unit]
  · exact he.1
  · exact he.2.1
  · exact h2
  · exact h3

private theorem embedding_unit_three :
    incomingNormalEmbedding (⟨normalOne 3, normalOne 2⟩ : ℂ) = unit 3 := by
  have he := incoming_embedding_entries (⟨normalOne 3, normalOne 2⟩ : ℂ)
  have h2 : (incomingNormalEmbedding (⟨normalOne 3, normalOne 2⟩ : ℂ) : Plane) 2 = 0 := by
    rw [he.2.2.1]
    change normalOne 3 * normalOne 2 - normalOne 2 * normalOne 3 = 0
    ring
  have h3 : (incomingNormalEmbedding (⟨normalOne 3, normalOne 2⟩ : ℂ) : Plane) 3 = 1 := by
    rw [he.2.2.2]
    change normalOne 3 * normalOne 3 + normalOne 2 * normalOne 2 = 1
    nlinarith only [normalOne_sq]
  apply PiLp.ext
  intro i
  change (incomingNormalEmbedding (⟨normalOne 3, normalOne 2⟩ : ℂ) : Plane) i = unit 3 i
  fin_cases i <;> norm_num [unit]
  · exact he.1
  · exact he.2.1
  · exact h2
  · exact h3

private theorem incoming_coordinate_adjoint (v : Plane) (w : ℂ) :
    inner ℝ (incomingNormalCoordinate v) w = inner ℝ v (incomingNormalEmbedding w) := by
  let e := Complex.orthonormalBasisOneI.repr
  let N := (KnotNormalTwoFrame.normalDirections unknotRepresentative 1).toContinuousLinearMap
  change inner ℝ (e.symm (N.adjoint v)) w = inner ℝ v (N (e w))
  calc
    _ = inner ℝ (N.adjoint v) (e w) := by
      simpa only [e.apply_symm_apply] using (e.inner_map_map (e.symm (N.adjoint v)) w).symm
    _ = _ := ContinuousLinearMap.adjoint_inner_left N (e w) v

private theorem incoming_kernel_back (v : Plane) (hv : incomingNormalCoordinate v = 0) :
    v 2 = 0 ∧ v 3 = 0 := by
  have h2 := incoming_coordinate_adjoint v (⟨normalOne 2, -normalOne 3⟩ : ℂ)
  have h3 := incoming_coordinate_adjoint v (⟨normalOne 3, normalOne 2⟩ : ℂ)
  simp only [hv, inner_zero_left, embedding_unit_two] at h2
  simp only [hv, inner_zero_left, embedding_unit_three] at h3
  exact ⟨by simpa [unit, EuclideanSpace.inner_single_right] using h2.symm,
    by simpa [unit, EuclideanSpace.inner_single_right] using h3.symm⟩

theorem incoming_rotation (c : Circle) :
    planeMatrix (incomingMetricRotationIsometry c).toLinearIsometry.toContinuousLinearMap =
      rot (c : ℂ).re (c : ℂ).im := by
  apply rot_of_action
  intro v
  let a : Plane := incomingPlaneProjection v
  let w : ℂ := incomingNormalCoordinate v
  have hsplit : a + incomingNormalEmbedding w = v := incomingPlane_normal_split v
  have hker : incomingNormalCoordinate a = 0 := by
    have he := congrArg incomingNormalCoordinate hsplit
    rw [map_add, incomingNormalCoordinate_embedding] at he
    change incomingNormalCoordinate a + w = w at he
    exact add_right_cancel (he.trans (zero_add w).symm)
  have ha := incoming_kernel_back a hker
  have hw := incoming_embedding_entries w
  have hr := incoming_embedding_entries ((c : ℂ) * w)
  have hslot (i : Fin 4) : a i + (incomingNormalEmbedding w : Plane) i = v i :=
    congrArg (fun z : Plane => z i) hsplit
  have h0 : a 0 = v 0 := by simpa only [hw.1, add_zero] using hslot 0
  have h1 : a 1 = v 1 := by simpa only [hw.2.1, add_zero] using hslot 1
  have h2 : w.re * normalOne 2 - w.im * normalOne 3 = v 2 := by
    simpa only [ha.1, hw.2.2.1, zero_add] using hslot 2
  have h3 : w.re * normalOne 3 + w.im * normalOne 2 = v 3 := by
    simpa only [ha.2, hw.2.2.2, zero_add] using hslot 3
  change (a + incomingNormalEmbedding ((c : ℂ) * w)) 0 = v 0 ∧
    (a + incomingNormalEmbedding ((c : ℂ) * w)) 1 = v 1 ∧
    (a + incomingNormalEmbedding ((c : ℂ) * w)) 2 = (c : ℂ).re * v 2 - (c : ℂ).im * v 3 ∧
    (a + incomingNormalEmbedding ((c : ℂ) * w)) 3 = (c : ℂ).im * v 2 + (c : ℂ).re * v 3
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [PiLp.add_apply, hr.1, add_zero] using h0
  · simpa only [PiLp.add_apply, hr.2.1, add_zero] using h1
  · rw [PiLp.add_apply, ha.1, zero_add, hr.2.2.1, Complex.mul_re, Complex.mul_im, ← h2, ← h3]
    ring
  · rw [PiLp.add_apply, ha.2, zero_add, hr.2.2.2, Complex.mul_re, Complex.mul_im, ← h2, ← h3]
    ring

#print axioms Knot036.Chart.incoming_rotation

end Knot036.Chart
