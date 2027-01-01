import DeckTrace036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

open Set
open Filter
open Topology
open scoped BigOperators ContDiff

namespace Knot036.Chart

private theorem symbol_unit_sum (v : Plane) : (∑ j : Fin 4, v j • unit j) = v := by
  simpa only [unit, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

private def symbol_mix (K : TangentMat) (a : Fin 4 → FlatOp) (k : Fin 4) : FlatOp :=
  ∑ j, K (unit j) k • a j

private theorem symbol_mix_sub (K : TangentMat) (a b : Fin 4 → FlatOp) (k : Fin 4) :
    symbol_mix K (fun j => a j - b j) k = symbol_mix K a k - symbol_mix K b k := by
  simp only [symbol_mix, smul_sub, Finset.sum_sub_distrib]

private theorem symbol_mix_mul (K : TangentMat) (a : Fin 4 → FlatOp) (k : Fin 4) (H : FlatOp) :
    symbol_mix K a k * H = symbol_mix K (fun j => a j * H) k := by
  simp only [symbol_mix, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  apply ContinuousLinearMap.ext
  intro w
  simp

private theorem mul_symbol_mix (K : TangentMat) (a : Fin 4 → FlatOp) (k : Fin 4) (H : FlatOp) :
    H * symbol_mix K a k = symbol_mix K (fun j => H * a j) k := by
  simp only [symbol_mix, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  apply ContinuousLinearMap.ext
  intro w
  simp

private theorem symbol_mix_comp (K L : TangentMat) (a : Fin 4 → FlatOp) (k : Fin 4) :
    symbol_mix K (fun j => symbol_mix L a j) k = symbol_mix (K * L) a k := by
  simp only [symbol_mix, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  exact congrArg (fun t : ℝ => t • a j) (planeMatrix_action K (L (unit j)) k).symm

private theorem symbol_parallel_direction {W : Set Plane} (a : FirstMatrix)
    (C D : FibreConn) (Γ : TangentConn) (hp : parallelSymbol a C D Γ W)
    (x : Plane) (hx : x ∈ W) (v : Plane) (k : Fin 4) :
    fderiv ℝ (a k) x v + D x v * a k x =
      a k x * C x v - symbol_mix (Γ x v) (fun j => a j x) k := by
  let component (j : Fin 4) : Plane →L[ℝ] ℝ :=
    (EuclideanSpace.proj k).comp ((ContinuousLinearMap.apply ℝ Plane (unit j)).comp (Γ x))
  let L : Plane →L[ℝ] FlatOp := fderiv ℝ (a k) x +
    ((ContinuousLinearMap.compL ℝ Fibre Fibre Fibre).flip (a k x)).comp (D x)
  let N : Plane →L[ℝ] FlatOp := (ContinuousLinearMap.compL ℝ Fibre Fibre Fibre (a k x)).comp (C x) -
    ∑ j : Fin 4, (component j).smulRight (a j x)
  have hL (r : Plane) : L r = fderiv ℝ (a k) x r + D x r * a k x := rfl
  have hN (r : Plane) : N r = a k x * C x r - symbol_mix (Γ x r) (fun j => a j x) k := by
    simp only [N, symbol_mix, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smulRight_apply]
    rfl
  have hPoint (i : Fin 4) : L (unit i) = N (unit i) :=
    (hL (unit i)).trans ((hp x hx i k).trans (hN (unit i)).symm)
  calc
    _ = L v := (hL v).symm
    _ = L (∑ i : Fin 4, v i • unit i) := congrArg L (symbol_unit_sum v).symm
    _ = N (∑ i : Fin 4, v i • unit i) := by simp only [map_sum, map_smul, hPoint]
    _ = _ := (congrArg N (symbol_unit_sum v)).trans (hN v)

private theorem symbol_mul_deriv {f g : Plane → FlatOp} (x v : Plane)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun t => f t * g t) x v =
      f x * fderiv ℝ g x v + fderiv ℝ f x v * g x := by
  rw [fderiv_fun_mul' hf hg] <;> rfl

theorem parallel_target_of_symbol {W : Set Plane} (hu : IsOpen W) (δ : TangentMat)
    (hm : Set.MapsTo δ W W) (C D : FibreConn) (H Z : ZeroMatrix) (a : FirstMatrix)
    (Γ : TangentConn) (ha : ∀ k, ContDiffOn ℝ ∞ (a k) W)
    (hh : ContDiffOn ℝ ∞ H W) (hz : ContDiffOn ℝ ∞ Z W)
    (hs : deckParallel W δ C H) (hp : parallelSymbol a C D Γ W)
    (hg : ∀ x ∈ W, ∀ v u, δ (Γ x v u) = Γ (δ x) (δ v) (δ u))
    (he : ∀ x ∈ W, ∀ k : Fin 4,
      (∑ j : Fin 4, δ (unit j) k • a j x) * H x = Z x * a k (δ x))
    (hcancel : ∀ x ∈ W, ∀ U : FlatOp, (∀ k : Fin 4, U * a k x = 0) → U = 0) :
    deckParallel W δ D Z := by
  intro x hx v
  rw [δ.hasFDerivAt.fderiv]
  let P (k : Fin 4) (y : Plane) : FlatOp := symbol_mix δ (fun j => a j y) k
  let Q (k : Fin 4) (y : Plane) : FlatOp := a k (δ y)
  let C₀ := C x v
  let C₁ := C (δ x) (δ v)
  let D₀ := D x v
  let D₁ := D (δ x) (δ v)
  let G₀ := Γ x v
  let G₁ := Γ (δ x) (δ v)
  let GP (k : Fin 4) := symbol_mix (δ * G₀) (fun j => a j x) k
  let GQ (k : Fin 4) := symbol_mix G₁ (fun j => Q j x) k
  have hNear := hu.mem_nhds hx
  have hNearδ := hu.mem_nhds (hm hx)
  have hAd (k : Fin 4) : DifferentiableAt ℝ (a k) x :=
    ((ha k).contDiffAt hNear).differentiableAt (by simp)
  have hAdδ (k : Fin 4) : DifferentiableAt ℝ (a k) (δ x) :=
    ((ha k).contDiffAt hNearδ).differentiableAt (by simp)
  have hHd : DifferentiableAt ℝ H x := (hh.contDiffAt hNear).differentiableAt (by simp)
  have hZd : DifferentiableAt ℝ Z x := (hz.contDiffAt hNear).differentiableAt (by simp)
  have hP (k : Fin 4) : HasFDerivAt (P k)
      (∑ j : Fin 4, δ (unit j) k • fderiv ℝ (a j) x) x :=
    HasFDerivAt.fun_sum
      (fun j _ => (hAd j).hasFDerivAt.const_smul (δ (unit j) k))
  have hQ (k : Fin 4) : HasFDerivAt (Q k) ((fderiv ℝ (a k) (δ x)).comp δ) x :=
    (hAdδ k).hasFDerivAt.comp x δ.hasFDerivAt
  have hSymbol (k : Fin 4) : P k x * H x = Z x * Q k x := he x hx k
  have hHD : fderiv ℝ H x v = H x * C₁ - C₀ * H x := by
    rw [hs x hx v, δ.hasFDerivAt.fderiv] <;> rfl
  have hDmix (k : Fin 4) : fderiv ℝ (P k) x v =
      symbol_mix δ (fun j => fderiv ℝ (a j) x v) k := by
    rw [(hP k).fderiv, ContinuousLinearMap.sum_apply]
    simp only [symbol_mix, ContinuousLinearMap.smul_apply]
  have hRaw : (fun j => fderiv ℝ (a j) x v) =
      fun j => a j x * C₀ - symbol_mix G₀ (fun l => a l x) j - D₀ * a j x :=
    funext fun j => eq_sub_of_add_eq (symbol_parallel_direction a C D Γ hp x hx v j)
  have hPD (k : Fin 4) :
      fderiv ℝ (P k) x v = P k x * C₀ - GP k - D₀ * P k x := by
    change _ = symbol_mix δ (fun j => a j x) k * C₀ -
      symbol_mix (δ * G₀) (fun j => a j x) k - D₀ * symbol_mix δ (fun j => a j x) k
    rw [hDmix, hRaw, symbol_mix_sub, symbol_mix_sub, ← symbol_mix_mul, symbol_mix_comp,
      ← mul_symbol_mix]
  have hQD (k : Fin 4) :
      fderiv ℝ (Q k) x v = Q k x * C₁ - GQ k - D₁ * Q k x := by
    rw [(hQ k).fderiv, ContinuousLinearMap.comp_apply]
    exact eq_sub_of_add_eq (symbol_parallel_direction a C D Γ hp (δ x) (hm hx) (δ v) k)
  have hGeo : δ * G₀ = G₁ * δ := by
    apply ContinuousLinearMap.ext
    intro u
    exact hg x hx v u
  have hMove (k : Fin 4) : GP k * H x = Z x * GQ k := by
    change symbol_mix (δ * G₀) (fun j => a j x) k * H x =
      Z x * symbol_mix G₁ (fun j => Q j x) k
    rw [hGeo, ← symbol_mix_comp, symbol_mix_mul, mul_symbol_mix]
    apply congrArg (fun b : Fin 4 → FlatOp => symbol_mix G₁ b k)
    funext j
    exact hSymbol j
  let residual : FlatOp := fderiv ℝ Z x v - Z x * D₁ + D₀ * Z x
  have hAnnih (k : Fin 4) : residual * Q k x = 0 := by
    have hEq : (fun y => P k y * H y) =ᶠ[𝓝 x] (fun y => Z y * Q k y) :=
      (hu.eventually_mem hx).mono fun y hy => he y hy k
    have hDiff := congrArg (fun F : Plane →L[ℝ] FlatOp => F v) (hEq.fderiv_eq (𝕜 := ℝ))
    rw [symbol_mul_deriv x v (hP k).differentiableAt hHd,
      symbol_mul_deriv x v hZd (hQ k).differentiableAt, hHD, hPD k, hQD k] at hDiff
    simp only [residual, mul_sub, sub_mul, mul_add, add_mul, mul_assoc] at hDiff ⊢
    rw [← mul_assoc (P k x) (H x) C₁, hSymbol k, hMove k, mul_assoc (Z x) (Q k x) C₁] at hDiff
    convert (sub_eq_zero.mpr hDiff.symm) using 1 <;> abel
  have hZero : residual = 0 := hcancel (δ x) (hm hx) residual hAnnih
  change fderiv ℝ Z x v = Z x * D₁ - D₀ * Z x
  calc
    _ = residual + (Z x * D₁ - D₀ * Z x) := by unfold residual; abel
    _ = _ := by rw [hZero, zero_add]

#print axioms parallel_target_of_symbol

end Knot036.Chart
