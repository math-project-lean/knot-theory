import P026ArrowCurvature
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Analysis.Normed.Module.Alternating.Basic

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026ArrowCurvature

universe u v
variable {X : Type u} {V : Type v}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def endCommutator : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) :=
  ContinuousLinearMap.compL ℝ V V V - (ContinuousLinearMap.compL ℝ V V V).flip

def operatorCurvature (A : Coefficients X V) (x : X) :
    X →L[ℝ] X →L[ℝ] (V →L[ℝ] V) :=
  fderiv ℝ A x - (fderiv ℝ A x).flip + endCommutator.bilinearComp (A x) (A x)

theorem operatorCurvature_apply (A : Coefficients X V) (x v w : X) (a : V) :
    operatorCurvature A x v w a = curvatureValue A x v w a := by
  change fderiv ℝ A x v w a - fderiv ℝ A x w v a +
    (A x v (A x w a) - A x w (A x v a)) = _
  unfold curvatureValue
  abel

theorem operatorCurvature_self (A : Coefficients X V) (x v : X) :
    operatorCurvature A x v v = 0 := by
  apply ContinuousLinearMap.ext
  intro a
  simp [operatorCurvature_apply, curvatureValue]

theorem operatorCurvature_swap (A : Coefficients X V) (x v w : X) :
    operatorCurvature A x w v = -operatorCurvature A x v w := by
  apply ContinuousLinearMap.ext
  intro a
  simp only [ContinuousLinearMap.neg_apply, operatorCurvature_apply, curvatureValue]
  abel

theorem curvatureValue_zero (x v w : X) (a : V) :
    curvatureValue (0 : Coefficients X V) x v w a = 0 := by
  simp [curvatureValue]

theorem operatorCurvature_zero (x : X) :
    operatorCurvature (0 : Coefficients X V) x = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  apply ContinuousLinearMap.ext
  intro a
  simpa only [ContinuousLinearMap.zero_apply, operatorCurvature_apply] using curvatureValue_zero x v w a

def direction (A : Coefficients X V) (s : X → V) (x v : X) : V :=
  fderiv ℝ s x v + A x v (s x)

theorem direction_fderiv_apply (A : Coefficients X V) (s : X → V) (x v w : X)
    (hs : ContDiffAt ℝ ∞ s x) (hA : DifferentiableAt ℝ A x) :
    fderiv ℝ (fun y => direction A s y w) x v =
      fderiv ℝ (fderiv ℝ s) x v w +
        fderiv ℝ A x v w (s x) + A x w (fderiv ℝ s x v) := by
  have hs1 := (hs.differentiableAt (by simp)).hasFDerivAt
  have hs2 := ((hs.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hds := (ContinuousLinearMap.apply ℝ V w).hasFDerivAt.comp x hs2
  have hAw : HasFDerivAt (fun y => A y w)
      ((ContinuousLinearMap.apply ℝ (V →L[ℝ] V) w).comp (fderiv ℝ A x)) x := by
    exact HasFDerivAt.comp (𝕜 := ℝ) (f := A)
      (g := (ContinuousLinearMap.apply ℝ (V →L[ℝ] V) w)) x
      (ContinuousLinearMap.apply ℝ (V →L[ℝ] V) w).hasFDerivAt hA.hasFDerivAt
  have h := congrArg (fun L : X →L[ℝ] V => L v) (hds.add (hAw.clm_apply hs1)).fderiv
  change fderiv ℝ (fun y => direction A s y w) x v =
    fderiv ℝ (fderiv ℝ s) x v w +
      (A x w (fderiv ℝ s x v) + fderiv ℝ A x v w (s x)) at h
  exact h.trans (by abel)

/-- The actual connection commutator formula for arbitrary chart coefficient
fibres. It applies literally to the cap fibre as well as retained adjoint model. -/
theorem direction_Cartan (A : Coefficients X V) (s : X → V) (x v w : X)
    (hs : ContDiffAt ℝ ∞ s x) (hA : DifferentiableAt ℝ A x) :
    direction A (fun y => direction A s y w) x v -
      direction A (fun y => direction A s y v) x w =
      operatorCurvature A x v w (s x) := by
  change fderiv ℝ (fun y => direction A s y w) x v + A x v (direction A s x w) -
    (fderiv ℝ (fun y => direction A s y v) x w + A x w (direction A s x v)) = _
  rw [direction_fderiv_apply A s x v w hs hA,
    direction_fderiv_apply A s x w v hs hA, (hs.isSymmSndFDerivAt (by simp)).eq v w,
    operatorCurvature_apply]
  simp only [direction, curvatureValue, map_add]
  abel

/-- Turn an actual alternating bilinear tensor into the precise degree-two
continuous alternating tensor fibre used by the frozen schema. -/
def alternatingOfBilinear (T : X →L[ℝ] X →L[ℝ] V) (hT : ∀ v, T v v = 0) :
    ContinuousAlternatingMap ℝ X V (Fin 2) :=
  ⟨(((continuousMultilinearCurryFin1 ℝ X V).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp T).uncurryLeft,
    by
      intro v i j hij hne
      fin_cases i <;> fin_cases j
      · exact (hne rfl).elim
      · change T (v 0) (v 1) = 0
        change v 0 = v 1 at hij
        rw [hij]
        exact hT _
      · change T (v 0) (v 1) = 0
        change v 1 = v 0 at hij
        rw [hij]
        exact hT _
      · exact (hne rfl).elim⟩

theorem alternatingOfBilinear_apply (T : X →L[ℝ] X →L[ℝ] V) (hT : ∀ v, T v v = 0)
    (v : Fin 2 → X) : alternatingOfBilinear T hT v = T (v 0) (v 1) := rfl

#print axioms direction_Cartan
#print axioms alternatingOfBilinear
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026ArrowCurvature
