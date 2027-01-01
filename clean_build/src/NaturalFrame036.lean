import SymbolTransport036
import ActualModelRow
import PairedTravel036
import LocalDensity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2130000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


theorem symbol_covariant {W : Set Plane} (hu : IsOpen W) (δ : TangentMat)
    (H Z : ZeroMatrix) (a : FirstMatrix) (b : ZeroMatrix)
    (hh : ContDiffOn ℝ ∞ H W)
    (hN : ∀ f : Plane → Fibre, ContDiffOn ℝ ∞ f W → ∀ x ∈ W,
      operate a b (fun z => H z (f (δ z))) x = Z x (operate a b f (δ x))) :
    ∀ x ∈ W, ∀ k : Fin 4,
      (∑ j : Fin 4, δ (unit j) k • a j x) * H x = Z x * a k (δ x) := by
  intro x hx k
  apply ContinuousLinearMap.ext
  intro v
  let L := (EuclideanSpace.proj k : Plane →L[ℝ] ℝ).smulRight v
  let f : Plane → Fibre := fun y => L y - L (δ x)
  have hf : ContDiff ℝ ∞ f := L.contDiff.sub contDiff_const
  have hf0 : f (δ x) = 0 := sub_self _
  have hd : HasFDerivAt f L (δ x) := L.hasFDerivAt.sub_const (L (δ x))
  have hR : operate a b f (δ x) = a k (δ x) v := by
    unfold operate
    rw [hf0, map_zero, zero_add, hd.fderiv]
    change (∑ j, a j (δ x) (unit j k • v)) = _
    rw [Finset.sum_eq_single k]
    · simp [unit]
    · intro j _ h
      simp [unit,Ne.symm h]
    · simp
  have hH := (hh.contDiffAt (hu.mem_nhds hx)).differentiableAt (by simp)
  have hd' : HasFDerivAt (fun z => f (δ z)) (L.comp δ) x :=
    HasFDerivAt.comp (f := ⇑δ) (g := f) x hd δ.hasFDerivAt
  have hD (j : Fin 4) :
      fderiv ℝ (fun z => H z (f (δ z))) x (unit j) = δ (unit j) k • H x v := by
    rw [fderiv_clm_apply hH hd'.differentiableAt, hd'.fderiv]
    simp only [hf0, ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, map_zero,add_zero,zero_add]
    exact (H x).map_smul _ _
  have h := hN f hf.contDiffOn x hx
  rw [hR] at h
  change b x (H x (f (δ x))) +
    (∑ j, a j x (fderiv ℝ (fun z => H z (f (δ z))) x (unit j))) = _ at h
  simp only [hf0,map_zero,zero_add,hD,map_smul] at h
  change (∑ j, δ (unit j) k • a j x) (H x v) = Z x (a k (δ x) v)
  rw [ContinuousLinearMap.sum_apply]
  exact h

theorem cancel_primary (R : Frame4) (a : FirstMatrix) (y : Plane)
    (h : ∀ j v, changeA a R y j 0 v =
      P046.SymbolMatrix.asdEuclidean (Pi.single j (1:ℝ)) v)
    (U : FlatOp) (hz : ∀ k : Fin 4, U * a k y = 0) : U = 0 := by
  have he : changeA a R y 0 0 = primary 0 := by
    rw [primary,spinLift_asdSpin]
    exact ContinuousLinearMap.ext (h 0)
  have ht : U * primary 0 = 0 := by
    rw [← he, changeA, Finset.mul_sum]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [map_zero, add_zero, op_mul_smul, hz]
    exact (smul_zero ((R.symm (unit j)) (0:Fin 4)) : _ • (0:FlatOp) = 0)
  have hs := primary_clifford 0 0
  rw [if_pos rfl] at hs
  have hi : -(2 : ℝ) • U = 0 := by
    calc
      _ = U * ( -((2 : ℝ) • (1:FlatOp))) := by
        apply ContinuousLinearMap.ext
        intro v
        change -(2 : ℝ) • U v = U (-((2 : ℝ) • v))
        rw [map_neg, map_smul, neg_smul]
      _ = U * (primary 0 * secondary 0 + primary 0 * secondary 0) := by rw [hs]
      _ = 0 := by rw [mul_add, ← mul_assoc, ht, zero_mul, zero_add]
  exact (smul_eq_zero.mp hi).resolve_left (by norm_num)
  
#print axioms symbol_covariant
#print axioms cancel_primary
end Knot036.Chart
end
