import FixedColour
import ActualJacobian
import SpinLift036
import RawResidual036
import MeridianMetric036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


private theorem fixes_tangent (δ : TangentMat) (c s : ℝ) (hr : planeMatrix δ = rot c s)
    (v : Plane) (h₂ : v 2 = 0) (h₃ : v 3 = 0) : δ v = v := by
  obtain ⟨h0,h1,h2,h3⟩ := rot_action δ c s hr v
  apply PiLp.ext
  intro j
  fin_cases j
  · exact h0
  · exact h1
  · change δ v 2 = v 2
    simpa only [h₂,h₃,mul_zero,sub_zero] using h2
  · change δ v 3 = v 3
    simpa only [h₂,h₃,mul_zero,add_zero] using h3

theorem split_rotation (R : Frame4) (a : ℝ) (h : axisFrame R a)
    (δ : TangentMat) (c s : ℝ) (hr : planeMatrix δ = rot c s)
    (j : Fin 4) : δ (R (unit j)) = R (δ (unit j)) := by
  obtain ⟨_,h2,h3,h02,h03,h12,h13⟩ := h
  have hm (j : Fin 4) (h0 : unit j 2 = 0) (h1 : unit j 3 = 0)
      (h2 : R (unit j) 2 = 0) (h3 : R (unit j) 3 = 0) :
      δ (R (unit j)) = R (δ (unit j)) := by
    rw [fixes_tangent δ c s hr (R (unit j)) h2 h3,fixes_tangent δ c s hr _ h0 h1]
  have hD₂ : δ (unit 2) = c • unit 2 + s • unit 3 := by
    obtain ⟨a,b,d,e⟩ := rot_action δ c s hr (unit 2)
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [unit] at a b d e ⊢
    · exact a
    · exact b
    · exact d
    · exact e
  have hD₃ : δ (unit 3) = -s • unit 2 + c • unit 3 := by
    obtain ⟨a,b,d,e⟩ := rot_action δ c s hr (unit 3)
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [unit] at a b d e ⊢
    · exact a
    · exact b
    · exact d
    · exact e
  fin_cases j
  · exact hm 0 (by simp [unit]) (by simp [unit]) h02 h03
  · exact hm 1 (by simp [unit]) (by simp [unit]) h12 h13
  · change δ (R (unit 2)) = R (δ (unit 2))
    rw [h2,map_smul,hD₂,map_add,map_smul,map_smul,h2,h3]
    module
  · change δ (R (unit 3)) = R (δ (unit 3))
    rw [h3,map_smul,hD₃,map_add,map_smul,map_smul,h2,h3]
    module

theorem rot_transpose (c s : ℝ) : (rot c s)ᵀ = rot c (-s) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.transpose_apply,rot,Gaussian.P,Gaussian.H,diracPairFirst,diracPairSecond,
      Matrix.add_apply,Matrix.smul_apply,Matrix.diagonal_apply] <;> ring

theorem spin_of_tensor (R : Frame4) (a : ℝ) (hr : axisFrame R a)
    (δ : TangentMat) (c s : ℝ) (hd : planeMatrix δ = rot c s)
    (H : FlatOp) (L : ColOp) (T : Fibre → Plane →L[ℝ] RGB)
    (hT : ∀ v i, T v (R (unit i)) = readCol i v)
    (ht : ∀ v u, T (H v) u = L (T v (δ u))) :
    fibreMatrix H = rot c (-s) ⊗ₖ colourMatrix L := by
  have he (v : Fibre) (i : Fin 4) :
      readCol i (H v) = readCol i ((spinLift δ.adjoint * spread L) v) := by
    conv_lhs => rw [← hT,ht,split_rotation R a hr δ c s hd i]
    change _ = readCol i (spinLift δ.adjoint (spread L v))
    rw [readCol_spinLift,planeMatrix_adjoint]
    have hj : δ (unit i) = ∑ j, δ (unit i) j • unit j := by
      symm
      simpa only [unit,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using!
        (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (δ (unit i))
    conv_lhs => rw [hj]
    simp only [map_sum,map_smul,hT,readCol_spread,Matrix.transpose_apply]
    rfl
  have hH : H = spinLift δ.adjoint * spread L := by
    apply ContinuousLinearMap.ext
    intro v
    apply PiLp.ext
    intro j
    obtain ⟨⟨i,k⟩,rfl⟩ := pack.surjective j
    exact congrArg (fun q : RGB => q k) (he v i)
  rw [hH,fibreMatrix_mul,fibreMatrix_spinLift,planeMatrix_adjoint,hd,rot_transpose,
    fibreMatrix_spread,← Matrix.mul_kronecker_mul,mul_one,one_mul]

#print axioms split_rotation
#print axioms rot_transpose
#print axioms spin_of_tensor
end Knot036.Chart
end
