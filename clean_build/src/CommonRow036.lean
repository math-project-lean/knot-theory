import ParallelRows036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2450000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Finset
open scoped BigOperators Matrix
namespace Knot036.Gaussian


open MvPolynomial
variable {I : Type*} [Fintype I] [DecidableEq I]
  {J : Jet I} {D D' : Geo} {b : Drift} {b' : Fin 4 → Poly} {W : M4 I} {U : M44 I} {V : Matrix I I ℝ}

def commonOp (D : Geo) (b' : Fin 4 → Poly) (p : Poly) : Poly :=
  (-(2 : ℝ)) • (∑ k, ∑ l, D k l * grad k (grad l p)) +
    (2 : ℝ) • (∑ k, b' k * grad k p)

def matrixGrad (M : I → I → Fin 4 → Poly) (P : KernelMatrix I) (i j : I) :=
  ∑ u, ∑ k, M i u k * grad k (P u j)

def matrixValue (V : Matrix I I ℝ) (P : KernelMatrix I) (i j : I) :=
  ∑ u, C (V i u) * P u j

def ccMatrix (W : M4 I) (i j : I) (k : Fin 4) : Poly := C (W k i j)

theorem row_split (r : ℕ) (D : Geo) (b' : Fin 4 → Poly) (M : I → I → Fin 4 → Poly)
    (hs : ∀ i j k l, J.second r i j k l = diagP (D k l) i j)
    (hf : ∀ i j k, J.first r i j k = diagP (b' k) i j - C 2 * M i j k)
    (P : KernelMatrix I) (i j : I) :
    applyRows J.correct r P i j =
      commonOp D b' (P i j) - (4:ℝ) • matrixGrad M P i j +
        ∑ u, (if r=0 then 0 else (2:ℝ) • (J.potential (r-1) i u * P u j)) := by
  unfold applyRows Jet.correct commonOp matrixGrad
  simp only [hs,hf, Finset.sum_add_distrib,← Finset.smul_sum,sub_mul,
    Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]
  have e₂ : (∑ u, ∑ k, ∑ l, diagP (D k l) i u * grad k (grad l (P u j))) =
      (∑ k, ∑ l, D k l * grad k (grad l (P i j))) := by
    refine (Fintype.sum_eq_single i (fun u hu => ?_)).trans ?_
    · simp [diagP,Ne.symm hu]
    · simp [diagP]
  have e₁ : (∑ u, ∑ k, diagP (b' k) i u * grad k (P u j)) = (∑ k, b' k * grad k (P i j)) := by
    refine (Fintype.sum_eq_single i (fun u hu => ?_)).trans ?_
    · simp [diagP,Ne.symm hu]
    · simp [diagP]
  rw [e₂,e₁]
  simp only [MvPolynomial.smul_eq_C_mul,map_ofNat]
  ring

theorem row_zero (h : connZero J D b W) (P : KernelMatrix I) (i j : I) :
    applyRows J.correct 0 P i j =
      commonOp D (fun k => C (b k)) (P i j) - (4 : ℝ) • matrixGrad (ccMatrix W) P i j := by
  rw [row_split 0 D (fun k => C (b k)) (ccMatrix W) h.1 h.2]
  simp

theorem row_one (h : connOne J D D' b b' W U V) (P : KernelMatrix I) (i j : I) :
    applyRows J.correct 1 P i j =
      commonOp D' b' (P i j) - (4 : ℝ) • matrixGrad (connDrift D W U) P i j +
        (2:ℝ) • matrixValue (connValue b W U V) P i j := by
  rw [row_split 1 D' b' (connDrift D W U) h.1 h.2.1]
  simp only [one_ne_zero, if_false, show 1 - 1 = (0:ℕ) from rfl, h.2.2, matrixValue,
    Finset.smul_sum]

theorem commonOp_diag (D : Geo) (b' : Fin 4 → Poly) (p : Poly) (i j : I) :
    commonOp D b' (diagP p i j) = diagP (commonOp D b' p) i j := by
  by_cases h : i=j <;> simp [diagP,h,commonOp,grad]

theorem scalarId_entry (a : ℝ) (i j : I) :
    scalarId a i j = diagP (C a) i j := by
  by_cases h : i=j <;> simp [diagP,h,scalarId]

theorem matrixValue_scalar (V : Matrix I I ℝ) (a : ℝ) (i j : I) :
    matrixValue V (scalarId a) i j = C a * C (V i j) := by
  unfold matrixValue
  rw [Fintype.sum_eq_single j]
  · simp [scalarId,mul_comm]
  · intro u hu
    simp [scalarId,hu]

theorem matrixGrad_scalar (M : I → I → Fin 4 → Poly) (a : ℝ) (i j : I) :
    matrixGrad M (scalarId a) i j = -C (1/2:ℝ) * C a * ∑ k, M i j k * X k := by
  unfold matrixGrad
  rw [Fintype.sum_eq_single j]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [grad,scalarId,MvPolynomial.smul_eq_C_mul]
    ring
  · intro u hu
    simp [scalarId,hu,grad]
#print axioms commonOp
#print axioms matrixGrad
#print axioms matrixValue
#print axioms ccMatrix
#print axioms row_split
#print axioms row_zero
#print axioms row_one
#print axioms commonOp_diag
#print axioms scalarId_entry
#print axioms matrixValue_scalar
#print axioms matrixGrad_scalar
end Knot036.Gaussian
end
