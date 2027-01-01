import KnotHolonomy.ContractRevision20261029.ActualCoulombCoordinateSymbol
import KnotHolonomy.ContractRevision20261020.NativeNormalFrozenMetricFrame

/-! Exact finite one-form principal-symbol frame algebra. The ordered
two-form pairs are the original 01,02,03,23,31,12. Both scalar trace and
selfdual target transformation use the same fixed P and its actual
inverse Q. No new geometric structure or varying square-root frame is
introduced. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualOneFormPrincipalFrame
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus

def actualCovectorWedge (x y : Fin 4 → ℝ) (k : Fin 6) : ℝ :=
  x (ASDGeometry.pairFirst k)*y (ASDGeometry.pairSecond k) -
    x (ASDGeometry.pairSecond k)*y (ASDGeometry.pairFirst k)

/-- Pullback commutes with the literal wedge of the original coordinate
covectors, including every original ordered-pair sign. -/
theorem actualCovectorWedge_pullback
    (P : Matrix (Fin 4) (Fin 4) ℝ) (x y : Fin 4 → ℝ) :
    actualTwoFormCoefficientPullback P (actualCovectorWedge x y) =
      actualCovectorWedge (fun i => ∑ a : Fin 4, P a i*x a)
        (fun i => ∑ a : Fin 4, P a i*y a) := by
  funext k
  fin_cases k <;> simp [actualTwoFormCoefficientPullback,actualCovectorWedge,
    ASDGeometry.pairFirst,ASDGeometry.pairSecond,Fin.sum_univ_succ] <;> ring

def actualOneFormPrincipalExterior (Q : Matrix (Fin 4) (Fin 4) ℝ)
    (j d : Fin 4) : Fin 6 → ℝ :=
  actualCovectorWedge (fun i => if i = d then 1 else 0) (Q j)

/-- The inverse fixed one-form transformation gives precisely the
original derivative covector in the P frame and the same component j. -/
theorem actualOneFormPrincipalExterior_pullback
    (P Q : Matrix (Fin 4) (Fin 4) ℝ) (hQP : Q*P = 1) (j d : Fin 4) :
    actualTwoFormCoefficientPullback P (actualOneFormPrincipalExterior Q j d) =
      actualCovectorWedge (fun i => P d i) (fun i => if j = i then 1 else 0) := by
  rw [actualOneFormPrincipalExterior,actualCovectorWedge_pullback]
  congr 1
  · funext i
    simp
  · funext i
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M j i) hQP
    simpa only [Matrix.mul_apply,Matrix.one_apply,mul_comm] using h

/-- The scalar codifferential contraction retains the SAME inverse Gram
matrix. Its frozen value is the same frame coefficient as the selfdual
rows, with its original minus sign supplied by the caller. -/
theorem actualInverseGram_oneForm_contraction
    (Ginv P Q : Matrix (Fin 4) (Fin 4) ℝ)
    (hG : Ginv = P*Pᵀ) (hQP : Q*P = 1) (j d : Fin 4) :
    (∑ b : Fin 4, Ginv d b*Q j b) = P d j := by
  have hmatrix : Ginv*Qᵀ = P := by
    rw [hG,Matrix.mul_assoc,← Matrix.transpose_mul,hQP,Matrix.transpose_one,Matrix.mul_one]
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M d j) hmatrix
  simpa only [Matrix.mul_apply,Matrix.transpose_apply] using h

/-- The same frozen Hodge intertwining gives the full selfdual numerator
after fixed target frame change; the original projection's 1/2 is not
silently removed. This lemma concerns its explicit doubled numerator. -/
theorem actualOneFormPrincipal_selfdual_frame
    (P Q : Matrix (Fin 4) (Fin 4) ℝ)
    (H : Matrix (Fin 6) (Fin 6) ℝ) (sigma : ℝ)
    (hQP : Q*P = 1)
    (hH : nativeExteriorTwoMatrix P*H =
      (sigma • nativeHodgePairMatrix)*nativeExteriorTwoMatrix P)
    (j d : Fin 4) :
    nativeCoefficientMatrixAction (nativeExteriorTwoMatrix P)
      (actualOneFormPrincipalExterior Q j d +
        nativeCoefficientMatrixAction H (actualOneFormPrincipalExterior Q j d)) =
      let w := actualCovectorWedge (fun i => P d i) (fun i => if j = i then 1 else 0)
      w + sigma • (fun k => w (ASDGeometry.complementaryPair k)) := by
  let w := actualCovectorWedge (fun i => P d i) (fun i => if j = i then 1 else 0)
  have hfirst : nativeCoefficientMatrixAction (nativeExteriorTwoMatrix P)
      (actualOneFormPrincipalExterior Q j d) = w :=
    actualOneFormPrincipalExterior_pullback P Q hQP j d
  rw [nativeCoefficientMatrixAction_map_add,← nativeCoefficientMatrixAction_mul,hH,
    nativeCoefficientMatrixAction_mul,nativeCoefficientMatrixAction_smul,hfirst,
    nativeHodgePairMatrix_action]

#print axioms actualCovectorWedge_pullback
#print axioms actualOneFormPrincipalExterior_pullback
#print axioms actualInverseGram_oneForm_contraction
#print axioms actualOneFormPrincipal_selfdual_frame
end KnotHolonomy.ContractRevision20261029.ActualOneFormPrincipalFrame
end
