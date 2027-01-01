import DiracFirst036

noncomputable section

open Set
open Topology
open scoped ContDiff BigOperators Matrix

namespace Knot036.Chart

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

theorem frame_clifford (σ τ : Fin 4 → FlatOp) (h : flatClifford σ τ)
    (r : Plane → TangentMat) (W : Set Plane) :
    scalarSecond (frameSymbol σ r) (frameSymbol τ r) (frameMetric r) W := by
  intro x _ j k
  let α (s : Fin 4) : ℝ := r x (unit s) j
  let β (s : Fin 4) : ℝ := r x (unit s) k
  have hScale (a b : ℝ) (L M : FlatOp) : (a • L) * (b • M) = (a * b) • (L * M) := by
    rw [op_smul_mul a L (b • M), op_mul_smul b L M]
    apply fibreMatrix_injective
    simp only [fibreMatrix_smul, smul_smul]
  have hMul (a b : Fin 4 → ℝ) :
      (∑ s, a s • σ s) * (∑ t, b t • τ t) = ∑ s, ∑ t, (a s * b t) • (σ s * τ t) := by
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, hScale]
  have hSwap : (∑ s, ∑ t, (β s * α t) • (σ s * τ t)) =
      ∑ s, ∑ t, (α s * β t) • (σ t * τ s) := by
    calc
      _ = ∑ s, ∑ t, (β t * α s) • (σ t * τ s) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ =>
        congrArg (fun a : ℝ => a • (σ t * τ s)) (mul_comm (β t) (α s))))
  change (∑ s, α s • σ s) * (∑ t, β t • τ t) + (∑ s, β s • σ s) * (∑ t, α t • τ t) =
    (-(2 : ℝ) * (∑ s, α s * β s)) • (1 : FlatOp)
  calc
    _ = ∑ s, ∑ t, (α s * β t) • (σ s * τ t + σ t * τ s) := by
      simp only [hMul, hSwap, smul_add, Finset.sum_add_distrib]
    _ = ∑ s, (α s * β s) • (-((2 : ℝ) • (1 : FlatOp))) := by
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [Fintype.sum_eq_single s]
      · rw [h s s, ite_eq_left rfl]
      · intro t ht
        rw [h s t, ite_eq_right (Ne.symm ht)]
        apply fibreMatrix_injective
        simp only [fibreMatrix_smul, fibreMatrix_zero, smul_zero]
    _ = _ := by
      apply fibreMatrix_injective
      apply Matrix.ext
      intro m n
      simp only [fibreMatrix_sum, Matrix.sum_apply, fibreMatrix_smul, fibreMatrix_neg,
        Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.sum_mul]
      ring

theorem frame_parallel (σ : Fin 4 → FlatOp) (r : Plane → TangentMat)
    (B Γ : TangentConn) (C D : FibreConn) (W : Set Plane)
    (hs : ContDiffOn ℝ ∞ r W) (hW : IsOpen W)
    (hB : ∀ x ∈ W, ∀ v, (B x v).adjoint = -B x v)
    (hR : frameCompatible r B Γ W) (hS : spinCompatible σ C D B W) :
    parallelSymbol (frameSymbol σ r) C D Γ W := by
  intro x hx i k
  let ρ (j : Fin 4) : ℝ := r x (unit j) k
  let B₀ := planeMatrix (B x (unit i))
  let X : FlatOp := ∑ j, (∑ l, ρ l * B₀ l j) • σ j
  let Y : FlatOp := ∑ l, christ Γ x i l k • frameSymbol σ r l x
  have hd : DifferentiableAt ℝ r x := (hs.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hDiff (j : Fin 4) : DifferentiableAt ℝ (fun y => r y (unit j) k) x := by
    let L : Plane →L[ℝ] ℝ := EuclideanSpace.proj k
    change DifferentiableAt ℝ (L ∘ (fun y => r y (unit j))) x
    exact L.differentiableAt.comp x (hd.clm_apply (differentiableAt_const (unit j)))
  have hCoeff (j : Fin 4) :
      fderiv ℝ (fun y => r y (unit j) k) x (unit i) =
        (∑ l, ρ l * B₀ l j) - ∑ l, christ Γ x i l k * r x (unit j) l := by
    change fderiv ℝ (fun y => planeMatrix (r y) k j) x (unit i) = _
    rw [← plane_deriv r x (unit i) hd k j, hR x hx (unit i), planeMatrix_sub, Matrix.sub_apply]
    change r x (B x (unit i) (unit j)) k - Γ x (unit i) (r x (unit j)) k = _
    rw [planeMatrix_action (r x) (B x (unit i) (unit j)) k,
      planeMatrix_action (Γ x (unit i)) (r x (unit j)) k] <;> rfl
  have hSlots :
      fderiv ℝ (frameSymbol σ r k) x (unit i) =
        ∑ j, fderiv ℝ (fun y => r y (unit j) k) x (unit i) • σ j := by
    unfold frameSymbol
    rw [fderiv_fun_sum (fun j _ => (hDiff j).smul_const (σ j)), ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [fderiv_smul_const (hDiff j) (σ j)] <;> rfl
  have hY : (∑ j, (∑ l, christ Γ x i l k * r x (unit j) l) • σ j) = Y := by
    apply fibreMatrix_injective
    apply Matrix.ext
    intro m n
    simp only [Y, frameSymbol, fibreMatrix_sum, Matrix.sum_apply, fibreMatrix_smul,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hDeriv : fderiv ℝ (frameSymbol σ r k) x (unit i) = X - Y := by
    rw [hSlots]
    calc
      _ = X - (∑ j, (∑ l, christ Γ x i l k * r x (unit j) l) • σ j) := by
        apply fibreMatrix_injective
        apply Matrix.ext
        intro m n
        simp only [X, hCoeff, fibreMatrix_sum, Matrix.sum_apply, fibreMatrix_smul, fibreMatrix_sub,
          Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
      _ = _ := by rw [hY]
  have hTranspose : B₀ᵀ = -B₀ := by
    dsimp only [B₀]
    rw [← planeMatrix_adjoint, hB x hx (unit i), planeMatrix_neg]
  have hSkew (j l : Fin 4) : B₀ j l = -B₀ l j :=
    congrArg (fun A : Spin => A l j) hTranspose
  have hComm : D x (unit i) * frameSymbol σ r k x - frameSymbol σ r k x * C x (unit i) = -X := by
    calc
      _ = ∑ j, ρ j • (D x (unit i) * σ j - σ j * C x (unit i)) := by
        apply fibreMatrix_injective
        apply Matrix.ext
        intro m n
        simp only [ρ, frameSymbol, Finset.sum_mul, Finset.mul_sum, op_mul_smul, op_smul_mul,
          fibreMatrix_sum, Matrix.sum_apply, fibreMatrix_smul, fibreMatrix_sub, Matrix.smul_apply,
          Matrix.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
      _ = ∑ j, ∑ l, (ρ j * B₀ l j) • σ l := by
        simp only [hS x hx (unit i), Finset.smul_sum, smul_smul, B₀]
      _ = ∑ j, ∑ l, (ρ l * B₀ j l) • σ j := Finset.sum_comm
      _ = ∑ j, ∑ l, -((ρ l * B₀ l j) • σ j) := by
        refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => ?_))
        rw [hSkew j l, mul_neg]
        apply fibreMatrix_injective
        apply Matrix.ext
        intro m n
        simp only [fibreMatrix_smul, fibreMatrix_neg, Matrix.smul_apply, Matrix.neg_apply,
          smul_eq_mul, neg_mul]
      _ = _ := by
        apply fibreMatrix_injective
        apply Matrix.ext
        intro m n
        simp only [X, fibreMatrix_sum, Matrix.sum_apply, fibreMatrix_neg, Matrix.neg_apply,
          fibreMatrix_smul, Matrix.smul_apply, smul_eq_mul, Finset.sum_neg_distrib, Finset.sum_mul]
  calc
    _ = X - Y + ((D x (unit i) * frameSymbol σ r k x - frameSymbol σ r k x * C x (unit i)) +
        frameSymbol σ r k x * C x (unit i)) := by rw [hDeriv, sub_add_cancel]
    _ = _ := by rw [hComm]; change _ = frameSymbol σ r k x * C x (unit i) - Y; abel

#print axioms frame_clifford
#print axioms frame_parallel

end Knot036.Chart
end
