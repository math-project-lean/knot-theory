import WeightedReading036

noncomputable section

open Set
open scoped BigOperators Matrix

namespace Knot036.Chart

open Gaussian

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 540000

private def tracePoly (H : ZeroMatrix) (p : Fin 12 → Plane → WavePoly) (m : ℕ)
    (y : Plane) : Poly :=
  ∑ i : Row, ∑ j : Row, (fibreMatrix (H y) i j) • p (pack i) y m (pack j)

private theorem tracePoly_eval (H : ZeroMatrix) (p : Fin 12 → Plane → WavePoly)
    (m : ℕ) (y : Plane) (z : Rect) :
    MvPolynomial.eval z (tracePoly H p m y) = traceRow (H y) (packedRows p y) m z := by
  simp only [tracePoly, traceRow, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, evalRows,
    Matrix.of_apply, packedRows, renameMatrix, columnsOf, map_sum,
    MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

private theorem tracePoly_param {V : Set Plane} (H : ZeroMatrix) (hh : ContinuousOn H V)
    (p : Fin 12 → Plane → WavePoly) (m : ℕ)
    (hp : ∀ k i, ParamPoly V (fun y => p k y m i)) : ParamPoly V (tracePoly H p m) := by
  unfold tracePoly
  refine ParamPoly.sum Finset.univ _ (fun i _ => ?_)
  refine ParamPoly.sum Finset.univ _ (fun j _ => ?_)
  have hc : ContinuousOn (fun y => fibreMatrix (H y) i j) V := by
    change ContinuousOn
      (fun y => (EuclideanSpace.proj (pack i)) (H y (EuclideanSpace.single (pack j) (1 : ℝ)))) V
    exact (EuclideanSpace.proj (pack i)).continuous.comp_continuousOn
      (hh.clm_apply continuousOn_const)
  exact (hp (pack i) (pack j)).scale hc

theorem traceRow_decay {V : Set Plane} (hv : IsCompact V) (H : ZeroMatrix)
    (hh : ContinuousOn H V) (p : Fin 12 → Plane → WavePoly) (m : ℕ)
    (hp : ∀ k i, ParamPoly V (fun y => p k y m i)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ V, ∀ x : Plane,
      |Real.exp (-‖x‖ ^ 2 / 4) * traceRow (H y) (packedRows p y) m x.ofLp| ≤
        B * Real.exp (-‖x‖ ^ 2 / 8) := by
  obtain ⟨B, hB, hDecay⟩ := (tracePoly_param H hh p m hp).decay hv
  refine ⟨B, hB, fun y hy x => ?_⟩
  have hNorm : ‖x‖ ^ 2 = ∑ i : Fin 4, x.ofLp i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  simpa only [packet, Gaussian.bell, tracePoly_eval, hNorm] using hDecay y hy x.ofLp


private theorem poly_cont_at (V : Set Plane) (p : Plane → Poly) (hp : ParamPoly V p)
    (v : Plane → Rect) (hv : ContinuousOn v V) :
    ContinuousOn (fun y => MvPolynomial.eval (v y) (p y)) V := by
  have hMap : MapsTo (fun y => (y,v y)) V (V ×ˢ (univ : Set Rect)) :=
    fun _ hy => ⟨hy, mem_univ _⟩
  have hc := hp.eval_continuous
  have hg : ContinuousOn (fun y : Plane => (y, v y)) V := continuousOn_id.prodMk hv
  have hh := ContinuousOn.comp (f := fun y => (y,v y))
    (g := fun q : Plane × Rect => MvPolynomial.eval q.2 (p q.1)) hc hg hMap
  k036_done hh

private theorem rect_on {V : Set Plane} (u : Plane → Plane) (hu : ContinuousOn u V) :
    ContinuousOn (fun y => (u y).ofLp) V :=
  (PiLp.continuous_ofLp 2 (fun _ : Fin 4 => ℝ)).comp_continuousOn hu

theorem traceRow_continuous {V : Set Plane} (H : ZeroMatrix) (hh : ContinuousOn H V)
    (p : Fin 12 → Plane → WavePoly) (m : ℕ) (hp : ∀ k i, ParamPoly V (fun y => p k y m i))
    (u : Plane → Plane) (hu : ContinuousOn u V) :
    ContinuousOn (fun y : Plane => traceRow (H y) (packedRows p y) m (u y).ofLp) V := by

  have he : (fun y : Plane => traceRow (H y) (packedRows p y) m (u y).ofLp) =
      (fun y => MvPolynomial.eval (u y).ofLp (tracePoly H p m y)) :=
    funext fun y => (tracePoly_eval H p m y (u y).ofLp).symm
  rw [he]
  exact poly_cont_at V (tracePoly H p m) (tracePoly_param H hh p m hp)
    (fun y => (u y).ofLp) (rect_on u hu)

#print axioms traceRow_decay
#print axioms traceRow_continuous

end Knot036.Chart

end

