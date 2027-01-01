import BlockJet
import SkewSum

noncomputable section

set_option autoImplicit false
set_option Elab.async false

open Set
open scoped BigOperators ContDiff Matrix Kronecker

namespace Knot036.Chart

open Gaussian

theorem extra_smooth (W : Set Plane) (A : FirstMatrix) (c : Colours)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) W) (hc : ∀ j, ContDiffOn ℝ ∞ (c j) W) :
    ContDiffOn ℝ ∞ (extra A c) W := by
  unfold extra
  exact ContDiffOn.sum (fun j _ => (hA j).mul (spread.contDiff.comp_contDiffOn (hc j)))

theorem extra_zero (A : FirstMatrix) (c : Colours) (hc0 : ∀ k, c k 0 = 0) :
    extra A c 0 = 0 := by
  simp only [extra, hc0, map_zero, mul_zero, Finset.sum_const_zero]

private theorem extra_tangent (W : Set Plane) (hW : IsOpen W) (h0 : (0 : Plane) ∈ W)
    (A : FirstMatrix) (c : Colours) (hA : ∀ k, ContDiffOn ℝ ∞ (A k) W)
    (hc : ∀ k, ContDiffOn ℝ ∞ (c k) W) (hc0 : ∀ k, c k 0 = 0) (v : Plane) :
    fderiv ℝ (extra A c) 0 v = ∑ k, A k 0 * spread (fderiv ℝ (c k) 0 v) := by
  have hNear := hW.mem_nhds h0
  have hAd (k : Fin 4) : DifferentiableAt ℝ (A k) 0 :=
    ((hA k).contDiffAt hNear).differentiableAt (by simp)
  have hcd (k : Fin 4) : DifferentiableAt ℝ (c k) 0 :=
    ((hc k).contDiffAt hNear).differentiableAt (by simp)
  have hSpread (k : Fin 4) : HasFDerivAt (fun x => spread (c k x))
      (spread.comp (fderiv ℝ (c k) 0)) 0 :=
    spread.hasFDerivAt.comp 0 (hcd k).hasFDerivAt
  have hProd (k : Fin 4) (_ : k ∈ Finset.univ) :
      DifferentiableAt ℝ (fun x => A k x * spread (c k x)) 0 :=
    (hAd k).mul (hSpread k).differentiableAt
  unfold extra
  rw [fderiv_fun_sum hProd, ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_fun_mul' (hAd k) (hSpread k).differentiableAt]
  change A k 0 * fderiv ℝ (fun x => spread (c k x)) 0 v +
      fderiv ℝ (A k) 0 v * spread (c k 0) =
    A k 0 * spread (fderiv ℝ (c k) 0 v)
  rw [(hSpread k).fderiv]
  simp only [ContinuousLinearMap.comp_apply, hc0, map_zero, mul_zero, add_zero]

theorem extra_deriv (W : Set Plane) (hW : IsOpen W) (h0 : (0 : Plane) ∈ W)
    (A : FirstMatrix) (c : Colours) (P : Fin 4 → Spin) (F : Fin 6 → Hue)
    (hA : ∀ k, ContDiffOn ℝ ∞ (A k) W) (hc : ∀ k, ContDiffOn ℝ ∞ (c k) W)
    (hP : atSymbol A P) (hF : atCurvature c F) (j : Fin 4) :
    fibreMatrix (fderiv ℝ (extra A c) 0 (unit j)) =
      ∑ k, (P k) ⊗ₖ ((1 / 2 : ℝ) • (Matrix.of (skewSix F j k) : Hue)) := by
  rw [extra_tangent W hW h0 A c hA hc hF.1 (unit j), fibreMatrix_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fibreMatrix_mul, hP k, fibreMatrix_spread, hF.2 j k,
    ← Matrix.mul_kronecker_mul, mul_one, one_mul]

theorem extra_potential (W : Set Plane) (hW : IsOpen W) (h0 : (0 : Plane) ∈ W)
    (A : FirstMatrix) (B : ZeroMatrix) (a : FirstMatrix) (b : ZeroMatrix) (c : Colours)
    (P Q : Fin 4 → Spin) (F : Fin 6 → Hue) (hAB : regularSpin A B W)
    (hab : regularSpin a b W) (hc : regularColour c W)
    (hP : atSymbol A P) (hQ : atSymbol a Q) (hF : atCurvature c F) :
    fibreMatrix (zeroField A (coupled A B c) (coupled a b c) 0 - zeroField A B b 0) =
      mixedCurvature P Q F := by
  have hCoupledA : coupled A B c 0 = B 0 := by
    rw [coupled_eq, extra_zero A c hF.1, add_zero]
  have hCoupleda : coupled a b c 0 = b 0 := by
    rw [coupled_eq, extra_zero a c hF.1, add_zero]
  have hNear := hW.mem_nhds h0
  have hb : DifferentiableAt ℝ b 0 :=
    (hab.2.1.contDiffAt hNear).differentiableAt (by simp)
  have he : DifferentiableAt ℝ (extra a c) 0 :=
    ((extra_smooth W a c hab.1 hc.1).contDiffAt hNear).differentiableAt (by simp)
  have hD : fderiv ℝ (coupled a b c) 0 = fderiv ℝ b 0 + fderiv ℝ (extra a c) 0 :=
    fderiv_fun_add hb he
  have hZero : zeroField A (coupled A B c) (coupled a b c) 0 - zeroField A B b 0 =
      ∑ j, A j 0 * fderiv ℝ (extra a c) 0 (unit j) := by
    simp only [zeroField, hCoupledA, hCoupleda, hD, ContinuousLinearMap.add_apply, mul_add,
      Finset.sum_add_distrib]
    abel
  rw [hZero, fibreMatrix_sum]
  unfold mixedCurvature
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fibreMatrix_mul, hP j, extra_deriv W hW h0 a c Q F hab.1 hc.1 hQ hF j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Matrix.mul_kronecker_mul, one_mul]

#print axioms extra_smooth
#print axioms extra_zero
#print axioms extra_deriv
#print axioms extra_potential

end Knot036.Chart
