import PhysicalBoth
import TraceRowsDecay036
import TurnedRow036

noncomputable section

open Set
open scoped BigOperators

namespace Knot036.Chart

open Gaussian

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private theorem trace_connection_bound (C : FibreConn) (b A α : ℝ) (hb : 0 ≤ b)
    (hA : 0 ≤ A) (z n s : Plane) (hC : ‖C z‖ ≤ b) (hs : ‖s‖ ≤ A * ‖n‖) :
    |α * flatTr (C z s)| ≤ (|α| * ‖flatTr‖ * b * A) * ‖n‖ := by
  have hu : ‖C z s‖ ≤ b * (A * ‖n‖) :=
    ((C z).le_opNorm s).trans (mul_le_mul hC hs (norm_nonneg s) hb)
  have hl : ‖flatTr (C z s)‖ ≤ ‖flatTr‖ * (b * (A * ‖n‖)) :=
    (flatTr.le_opNorm (C z s)).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg flatTr))
  rw [abs_mul, ← Real.norm_eq_abs (flatTr (C z s))]
  calc
    _ ≤ |α| * (‖flatTr‖ * (b * (A * ‖n‖))) :=
      mul_le_mul_of_nonneg_left hl (abs_nonneg α)
    _ = _ := by ring

theorem damped_rows {K : Set Plane} (hk : IsCompact K) (R : Plane → Frame4) (C : FibreConn)
    (H : ZeroMatrix) (p : Fin 12 → Plane → WavePoly) (α A : ℝ) (ha : 0 < A)
    (hc : ContinuousOn C K) (hh : ContinuousOn H K)
    (hp : ∀ k m i, ParamPoly K (fun y => p k y m i)) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ K, ∀ n s : Plane, ‖s‖ ≤ A * ‖n‖ →
      let u := (R z).symm s
      let e := Real.exp (-‖u‖ ^ 2 / 4)
      let G := Real.exp (-‖u‖ ^ 2 / 8)
      |e * firstScalar α C R (packedRows p) s z| ≤ M * (1 + ‖n‖) * G ∧
        ∀ j < 6, |e * rowEval R H (packedRows p) s j z| ≤ M * G := by
  classical
  choose B hB hRows using fun j : ℕ => traceRow_decay hk H hh p j (fun k i => hp k j i)
  obtain ⟨F, hF, hFirst⟩ :=
    traceRow_decay hk (fun _ => (1 : FlatOp)) continuousOn_const p 1 (fun k i => hp k 1 i)
  obtain ⟨b₀, hBound⟩ := hk.exists_bound_of_continuousOn (f := C) hc
  let b := max b₀ 0
  let D := |α| * ‖flatTr‖ * b * A
  let S := ∑ j ∈ Finset.range 6, B j
  let M := 1 + S + F + D
  have hb : 0 ≤ b := le_max_right _ _
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg α) (norm_nonneg flatTr)) hb) ha.le
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ => hB j)
  have hSM : S ≤ M := by dsimp only [M]; linarith only [hF, hD]
  have hFM : F ≤ M := by dsimp only [M]; linarith only [hS, hD]
  have hDM : D ≤ M := by dsimp only [M]; linarith only [hS, hF]
  have hM : 0 < M := by dsimp only [M]; linarith only [hS, hF, hD]
  refine ⟨M, hM, ?_⟩
  intro z hz n s hs
  let u := (R z).symm s
  let e := Real.exp (-‖u‖ ^ 2 / 4)
  let G := Real.exp (-‖u‖ ^ 2 / 8)
  change |e * firstScalar α C R (packedRows p) s z| ≤ M * (1 + ‖n‖) * G ∧
    ∀ j < 6, |e * rowEval R H (packedRows p) s j z| ≤ M * G
  have he : 0 ≤ e := Real.exp_nonneg _
  have hG : 0 ≤ G := Real.exp_nonneg _
  have heG : e ≤ G := by
    change Real.exp (-‖u‖ ^ 2 / 4) ≤ Real.exp (-‖u‖ ^ 2 / 8)
    exact Real.exp_le_exp.mpr (by linarith only [sq_nonneg ‖u‖])
  have hConnection : |α * flatTr (C z s)| ≤ D * ‖n‖ :=
    trace_connection_bound C b A α hb ha.le z n s ((hBound z hz).trans (le_max_left _ _)) hs
  have hDampedConnection : |e * (α * flatTr (C z s))| ≤ (D * ‖n‖) * G := by
    rw [abs_mul, abs_of_nonneg he]
    exact (mul_le_mul heG hConnection (abs_nonneg _) hG).trans_eq (mul_comm G _)
  let T := traceRow 1 (packedRows p z) 1 (planeArg (R z) s)
  have hTrace : |e * T| ≤ F * G := hFirst z hz u
  have hDamped : |e * T + e * (α * flatTr (C z s))| ≤ (F + D * ‖n‖) * G :=
    (abs_add_le _ _).trans ((add_le_add hTrace hDampedConnection).trans_eq (add_mul _ _ _).symm)
  have hCoeff : F + D * ‖n‖ ≤ M * (1 + ‖n‖) := by
    rw [mul_add, mul_one]
    exact add_le_add hFM (mul_le_mul_of_nonneg_right hDM (norm_nonneg n))
  constructor
  · calc
      |e * firstScalar α C R (packedRows p) s z| =
          |e * T + e * (α * flatTr (C z s))| / 12 := by
        change |e * ((T + α * flatTr (C z s)) / 12)| = _
        rw [← mul_div_assoc, mul_add, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
      _ ≤ ((F + D * ‖n‖) * G) / 12 := div_le_div_of_nonneg_right hDamped (by norm_num)
      _ ≤ (F + D * ‖n‖) * G :=
        div_le_self (mul_nonneg (add_nonneg hF (mul_nonneg hD (norm_nonneg n))) hG) (by norm_num)
      _ ≤ M * (1 + ‖n‖) * G := mul_le_mul_of_nonneg_right hCoeff hG
  · intro j hj
    have hjS : B j ≤ S := Finset.single_le_sum (fun i _ => hB i) (Finset.mem_range.mpr hj)
    change |e * traceRow (H z) (packedRows p z) j u.ofLp| ≤ M * G
    exact (hRows j z hz u).trans (mul_le_mul_of_nonneg_right (hjS.trans hSM) hG)

private theorem argument_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set Plane} {F : Plane → Plane →L[ℝ] E} (hF : ContinuousOn F V) (s : Plane) :
    ContinuousOn (fun y => F y s) V :=
  (ContinuousLinearMap.apply ℝ E s).continuous.comp_continuousOn hF

theorem damped_continuous {V : Set Plane} (R : Plane → Frame4) (C : FibreConn) (H : ZeroMatrix)
    (p : Fin 12 → Plane → WavePoly) (α : ℝ)
    (hr : ContinuousOn (fun y => (R y).symm.toContinuousLinearMap) V)
    (hc : ContinuousOn C V) (hh : ContinuousOn H V)
    (hp : ∀ k m i, ParamPoly V (fun y => p k y m i)) (s : Plane) :
    ContinuousOn (firstScalar α C R (packedRows p) s) V ∧
      ∀ j, ContinuousOn (rowEval R H (packedRows p) s j) V := by
  let u : Plane → Plane := fun y => (R y).symm s
  have hu : ContinuousOn u V := by
    have h := argument_continuous hr s
    k036_done h
  have hC : ContinuousOn (fun y : Plane => flatTr (C y s)) V :=
    flatTr.continuous.comp_continuousOn (argument_continuous hc s)
  have hT : ContinuousOn (fun y : Plane => traceRow 1 (packedRows p y) 1 (u y).ofLp) V :=
    traceRow_continuous (fun _ => (1 : FlatOp)) continuousOn_const p 1 (fun k i => hp k 1 i) u hu
  have hα : ContinuousOn (fun y : Plane => α * flatTr (C y s)) V :=
    (continuousOn_const : ContinuousOn (fun _ : Plane => α) V).mul hC
  constructor
  · have h := (hT.add hα).div_const 12
    k036_done h
  · intro j
    have h := traceRow_continuous H hh p j (fun k i => hp k j i) u hu
    k036_done h

#print axioms damped_rows
#print axioms damped_continuous

end Knot036.Chart

end

