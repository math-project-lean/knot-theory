import P026HodgeLowDegreeTensor
import Mathlib.LinearAlgebra.Alternating.Curry

/-! Actual three/four alternating output slots for the low-degree Hodge
formula. The determinant-contraction coefficients are proved to transform
under the TRUE tangent map in every output slot. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 1024
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Matrix
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Hodge
universe u v w
variable {X : Type u} {V : Type v} {W : Type w}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def topForm (b : Module.Basis (Fin 4) ℝ X) (a : V) : AlternatingMap ℝ X V (Fin 4) :=
  b.det.smulRight a

def threeForm (b : Module.Basis (Fin 4) ℝ X) (c : Fin 4 → V) : AlternatingMap ℝ X V (Fin 3) :=
  ∑ i, (b.det.curryLeft (b i)).smulRight (c i)

theorem alternating_sum_apply {r : ℕ} (T : Fin 4 → AlternatingMap ℝ X V (Fin r))
    (v : Fin r → X) : (∑ i, T i) v = ∑ i, T i v := by
  let e : AlternatingMap ℝ X V (Fin r) →+ V :=
    { toFun := fun f => f v
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change e (∑ i, T i) = ∑ i, e (T i)
  exact map_sum e T Finset.univ

theorem topForm_apply (b : Module.Basis (Fin 4) ℝ X) (a : V) (v : Fin 4 → X) :
    topForm b a v = b.det v • a := rfl

theorem threeForm_apply (b : Module.Basis (Fin 4) ℝ X) (c : Fin 4 → V) (v : Fin 3 → X) :
    threeForm b c v = ∑ i, b.det (Fin.cons (b i) v) • c i := by
  unfold threeForm
  rw [alternating_sum_apply]
  rfl

theorem baseMatrix_inverse (b : Module.Basis (Fin 4) ℝ X) (f : X ≃L[ℝ] X) :
    (baseMatrix b f)⁻¹ = baseMatrix b f.symm := by
  apply Matrix.inv_eq_left_inv
  unfold baseMatrix
  rw [← LinearMap.toMatrix_comp b b b]
  have h : f.symm.toLinearMap.comp f.toLinearMap = LinearMap.id := by
    ext x
    exact f.symm_apply_apply x
  rw [h, LinearMap.toMatrix_id]

theorem topForm_pullback (b : Module.Basis (Fin 4) ℝ X) (f : X ≃L[ℝ] X)
    (a : V) (v : Fin 4 → X) :
    topForm b a (fun j => f (v j)) = topForm b ((baseMatrix b f).det • a) v := by
  rw [topForm_apply, topForm_apply]
  have hd := b.det_comp f.toLinearMap v
  change b.det (fun j => f (v j)) = LinearMap.det f.toLinearMap * b.det v at hd
  rw [hd, baseMatrix, LinearMap.det_toMatrix, mul_smul]
  exact smul_comm _ _ _

theorem det_contraction_pullback (b : Module.Basis (Fin 4) ℝ X) (f : X ≃L[ℝ] X)
    (i : Fin 4) (v : Fin 3 → X) :
    b.det (Fin.cons (b i) (fun j => f (v j))) =
      (baseMatrix b f).det *
        ∑ j, (baseMatrix b f)⁻¹ j i * b.det (Fin.cons (b j) v) := by
  have he : Fin.cons (b i) (fun j => f (v j)) =
      f.toLinearMap ∘ Fin.cons (f.symm (b i)) v := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · rfl
  rw [he, b.det_comp, baseMatrix, LinearMap.det_toMatrix]
  congr 1
  rw [← baseMatrix, baseMatrix_inverse, ← baseMatrix_sum b f.symm i]
  change (b.det.curryLeft (∑ j, baseMatrix b f.symm j i • b j)) v = _
  rw [map_sum, alternating_sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  rfl

theorem threeForm_pullback (b : Module.Basis (Fin 4) ℝ X) (f : X ≃L[ℝ] X)
    (c : Fin 4 → V) (v : Fin 3 → X) :
    threeForm b c (fun j => f (v j)) = threeForm b (threeFormPullback (baseMatrix b f) c) v := by
  rw [threeForm_apply, threeForm_apply]
  simp only [det_contraction_pullback, threeFormPullback, matrixApply, Pi.smul_apply,
    Finset.mul_sum, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ring

theorem topForm_map (b : Module.Basis (Fin 4) ℝ X) (e : V →L[ℝ] W)
    (a : V) (v : Fin 4 → X) : topForm b (e a) v = e (topForm b a v) :=
  (e.map_smul _ _).symm

theorem threeForm_map (b : Module.Basis (Fin 4) ℝ X) (e : V →L[ℝ] W)
    (c : Fin 4 → V) (v : Fin 3 → X) :
    threeForm b (fun j => e (c j)) v = e (threeForm b c v) := by
  simp only [threeForm_apply, map_sum, map_smul]

/-- Four genuine alternating slots, with the same actual zero-form input. -/
theorem tensorZeroHodge_all_slots (b : Module.Basis (Fin 4) ℝ X)
    (g h : X →L[ℝ] X →L[ℝ] ℝ) (f : X ≃L[ℝ] X) (e : V →L[ℝ] W)
    (hdet : 0 < LinearMap.det f.toLinearMap)
    (hmetric : ∀ v w, h (f v) (f w) = g v w)
    (T : ContinuousAlternatingMap ℝ X V (Fin 0))
    (T' : ContinuousAlternatingMap ℝ X W (Fin 0)) (hT : T' 0 = e (T 0)) (v : Fin 4 → X) :
    topForm b (tensorZeroHodge b h T') (fun j => f (v j)) =
      e (topForm b (tensorZeroHodge b g T) v) := by
  rw [topForm_pullback, tensorZeroHodge_covariant b g h f e hdet hmetric T T' hT, topForm_map]

/-- All three output slots use the true derivative, not a free array action. -/
theorem tensorOneHodge_all_slots (b : Module.Basis (Fin 4) ℝ X)
    (g h : X →L[ℝ] X →L[ℝ] ℝ) (f : X ≃L[ℝ] X) (e : V →L[ℝ] W)
    (hdet : 0 < LinearMap.det f.toLinearMap)
    (hmetric : ∀ v w, h (f v) (f w) = g v w)
    (T : ContinuousAlternatingMap ℝ X V (Fin 1))
    (T' : ContinuousAlternatingMap ℝ X W (Fin 1))
    (hT : ∀ v, T' ![f v] = e (T ![v])) (v : Fin 3 → X) :
    threeForm b (tensorOneHodge b h T') (fun j => f (v j)) =
      e (threeForm b (tensorOneHodge b g T) v) := by
  rw [threeForm_pullback, tensorOneHodge_covariant b g h f e hdet hmetric T T' hT, threeForm_map]

#print axioms threeForm_pullback
#print axioms tensorZeroHodge_all_slots
#print axioms tensorOneHodge_all_slots
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Hodge
