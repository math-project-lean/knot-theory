import KnotHolonomy.ContractRevision20261029.ActualPhysicalTransposeJetMatrix

/-! Exact finite algebra for the original parallel-time target dual.
The same scalar and twice-selfdual time contraction convert the original
physical transpose to the intrinsic scalar derivative plus twice the
two-form divergence. The ordered two-tensor inner product is retained.
These algebraic row premises are supplied by actual skewness and Hodge
selfduality; they are not additional geometric contract assumptions. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261029.ActualParallelTimeSelfDualAlgebra
open KnotHolonomy.ContractRevision20261029.ActualPhysicalTransposeJetMatrix
open KnotHolonomy.ContractRevision20261029.ActualCoulombCoordinateSymbol

section Algebra
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The SAME pair order 01,02,03,23,31,12, with high pair = sigma times
the corresponding low pair. -/
def actualSelfDualFrameArray (sigma : ℝ) (v : Fin 3 → W) : Fin 4 → Fin 4 → W :=
  ![![0,v 0,v 1,v 2],
    ![-v 0,0,sigma • v 2,-(sigma • v 1)],
    ![-v 1,-(sigma • v 2),0,sigma • v 0],
    ![-v 2,sigma • v 1,-(sigma • v 0),0]]

theorem actualSelfDualFrameArray_reconstruct (sigma : ℝ) (F : Fin 4 → Fin 4 → W)
    (hdiag : ∀ i, F i i = 0) (hskew : ∀ i j, F j i = -F i j)
    (h23 : F 2 3 = sigma • F 0 1)
    (h31 : F 3 1 = sigma • F 0 2)
    (h12 : F 1 2 = sigma • F 0 3) :
    F = actualSelfDualFrameArray sigma ![F 0 1,F 0 2,F 0 3] := by
  have h10 := hskew 0 1
  have h20 := hskew 0 2
  have h30 := hskew 0 3
  have h21 := hskew 1 2
  have h13 := hskew 3 1
  have h32 := hskew 2 3
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [actualSelfDualFrameArray,hdiag,h10,h20,h30,h21,h13,h32,h23,h31,h12]

/-- The finite contraction of the original transpose matrix with the
parallel-time test jet. No term of the scalar derivative is discarded. -/
theorem actualParallelTimeSelfDual_jet_contraction
    (sigma : ℝ) (Df : Fin 4 → W) (D : Fin 4 → Fin 3 → W) (i : Fin 4) :
    (∑ r : Fin 4, ∑ d : Fin 4, actualPhysicalCoulombCoefficient sigma r i d •
      ((if r = 0 then (1 : ℝ) else 0) • Df d +
        (2 : ℝ) • actualSelfDualFrameArray sigma (D d) 0 r)) =
      Df i + (2 : ℝ) • ∑ d : Fin 4, actualSelfDualFrameArray sigma (D d) d i := by
  fin_cases i <;>
    simp [actualPhysicalCoulombCoefficient,actualCoulombRealCoefficient,
      actualSelfDualFrameArray,Fin.sum_univ_succ,smul_add,smul_neg,mul_smul,
      two_smul] <;> abel

theorem actualParallelTimeSelfDual_jet_contraction_of_rows
    (sigma : ℝ) (Df : Fin 4 → W) (D : Fin 4 → Fin 4 → Fin 4 → W)
    (hdiag : ∀ d i, D d i i = 0) (hskew : ∀ d i j, D d j i = -D d i j)
    (h23 : ∀ d, D d 2 3 = sigma • D d 0 1)
    (h31 : ∀ d, D d 3 1 = sigma • D d 0 2)
    (h12 : ∀ d, D d 1 2 = sigma • D d 0 3) (i : Fin 4) :
    (∑ r : Fin 4, ∑ d : Fin 4, actualPhysicalCoulombCoefficient sigma r i d •
      ((if r = 0 then (1 : ℝ) else 0) • Df d + (2 : ℝ) • D d 0 r)) =
      Df i + (2 : ℝ) • ∑ d : Fin 4, D d d i := by
  have he (d : Fin 4) := actualSelfDualFrameArray_reconstruct sigma (D d)
    (hdiag d) (hskew d) (h23 d) (h31 d) (h12 d)
  have hh := actualParallelTimeSelfDual_jet_contraction sigma Df
    (fun d => ![D d 0 1,D d 0 2,D d 0 3]) i
  simpa only [← he] using hh
end Algebra

section Pairing
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Twice the time contraction gives exactly the original ORDERED
two-tensor pairing, including both skew orders and all high pairs. -/
theorem actualParallelTimeSelfDual_pairing
    (sigma : ℝ) (hsigma : sigma*sigma=1) (b f : W) (B F : Fin 3 → W) :
    (∑ i : Fin 4,
      inner ℝ ((if i = 0 then (1 : ℝ) else 0) • b +
        (2 : ℝ) • actualSelfDualFrameArray sigma B 0 i)
        ((if i = 0 then (1 : ℝ) else 0) • f +
          (2 : ℝ) • actualSelfDualFrameArray sigma F 0 i)) =
      inner ℝ b f + ∑ d : Fin 4, ∑ i : Fin 4,
        inner ℝ (actualSelfDualFrameArray sigma B d i) (actualSelfDualFrameArray sigma F d i) := by
  simp [actualSelfDualFrameArray,Fin.sum_univ_succ,real_inner_smul_left,
    real_inner_smul_right,inner_neg_left,inner_neg_right,← mul_assoc,hsigma]
  ring

theorem actualParallelTimeSelfDual_pairing_of_rows
    (sigma : ℝ) (hsigma : sigma*sigma=1) (b f : W) (B F : Fin 4 → Fin 4 → W)
    (hBdiag : ∀ i, B i i = 0) (hBskew : ∀ i j, B j i = -B i j)
    (hB23 : B 2 3 = sigma • B 0 1) (hB31 : B 3 1 = sigma • B 0 2)
    (hB12 : B 1 2 = sigma • B 0 3)
    (hFdiag : ∀ i, F i i = 0) (hFskew : ∀ i j, F j i = -F i j)
    (hF23 : F 2 3 = sigma • F 0 1) (hF31 : F 3 1 = sigma • F 0 2)
    (hF12 : F 1 2 = sigma • F 0 3) :
    (∑ i : Fin 4,
      inner ℝ ((if i = 0 then (1 : ℝ) else 0) • b + (2 : ℝ) • B 0 i)
        ((if i = 0 then (1 : ℝ) else 0) • f + (2 : ℝ) • F 0 i)) =
      inner ℝ b f + ∑ d : Fin 4, ∑ i : Fin 4, inner ℝ (B d i) (F d i) := by
  have hB := actualSelfDualFrameArray_reconstruct sigma B hBdiag hBskew hB23 hB31 hB12
  have hF := actualSelfDualFrameArray_reconstruct sigma F hFdiag hFskew hF23 hF31 hF12
  have hh := actualParallelTimeSelfDual_pairing sigma hsigma b f
    ![B 0 1,B 0 2,B 0 3] ![F 0 1,F 0 2,F 0 3]
  simpa only [← hB,← hF] using hh
end Pairing

#print axioms actualSelfDualFrameArray_reconstruct
#print axioms actualParallelTimeSelfDual_jet_contraction
#print axioms actualParallelTimeSelfDual_jet_contraction_of_rows
#print axioms actualParallelTimeSelfDual_pairing
#print axioms actualParallelTimeSelfDual_pairing_of_rows
end KnotHolonomy.ContractRevision20261029.ActualParallelTimeSelfDualAlgebra
end
