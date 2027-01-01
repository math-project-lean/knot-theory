import CutoffMultipliers
import CutoffCoefficientExtension
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Set Function Filter MeasureTheory
open scoped ContDiff Topology BigOperators SchwartzMap
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeWeakJetFaithfulness NativeCompactMultipliers
open P038.NegativeFourierDual P038.NegativeMatrixMultiplier P038.Cutoffs
namespace P038.WeakFirstOrderCommutator

/-- Compact coefficient made from a smooth native coefficient and its actual
outer cutoff. The record keeps the produced carrier and its proof. -/
structure CompactMatrix (d r t : ℕ) where
  value : NativeE d → (NativeE r →L[ℝ] NativeE t)
  smooth : ContDiff ℝ ∞ value
  carrier : Set (NativeE d)
  compact : IsCompact carrier
  support : tsupport value ⊆ carrier

namespace CompactMatrix
variable {d r t : ℕ}

def act (C : CompactMatrix d r t) (f : SchwartzMap (NativeE d) (NativeE r)) :
    SchwartzMap (NativeE d) (NativeE t) :=
  smoothProduct C.value C.smooth C.carrier C.compact C.support f

@[simp] theorem act_apply (C : CompactMatrix d r t)
    (f : SchwartzMap (NativeE d) (NativeE r)) (x : NativeE d) :
    C.act f x = C.value x (f x) := rfl

def adjoint (C : CompactMatrix d r t) : CompactMatrix d t r where
  value := adjointField C.value
  smooth := adjointField_smooth C.value C.smooth
  carrier := C.carrier
  compact := C.compact
  support := adjointField_support C.value C.carrier C.compact.isClosed C.support

end CompactMatrix

section Native
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {i : A.Chart} {K : Set A.Model} {r t : ℕ}

/-- Native coefficient localized in the same original full chart. -/
def nativeCoefficient (c : NativeCutoff A i K)
    (v : A.Model → (NativeE r →L[ℝ] NativeE t))
    (hv : ContDiffOn ℝ ∞ v (A.domain i)) : CompactMatrix A.dimension r t where
  value := coefficientExtension (A.domain i) c.value v
  smooth := (c.coefficientExtension v hv).1
  carrier := c.carrier
  compact := c.compact_carrier
  support := (c.coefficientExtension v hv).2.1

/-- Positive test operator. Its coefficients are the actual formal-adjoint
coefficients, so the transpose is the weak primal. -/
def testOperator (C : Fin A.dimension → CompactMatrix A.dimension t r)
    (Z : CompactMatrix A.dimension t r) (f : SchwartzMap A.Model (NativeE t)) :
    SchwartzMap A.Model (NativeE r) :=
  (∑ j : Fin A.dimension, (C j).act
    ((SchwartzMap.evalCLM ℝ A.Model (NativeE t) (EuclideanSpace.basisFun (Fin A.dimension) ℝ j))
      (SchwartzMap.fderivCLM ℝ A.Model (NativeE t) f))) + Z.act f

@[simp] theorem testOperator_apply (C : Fin A.dimension → CompactMatrix A.dimension t r)
    (Z : CompactMatrix A.dimension t r) (f : SchwartzMap A.Model (NativeE t)) (x : A.Model) :
    testOperator C Z f x =
      (∑ j : Fin A.dimension, (C j).value x
        (fderiv ℝ f x (EuclideanSpace.basisFun (Fin A.dimension) ℝ j))) + Z.value x (f x) := by
  simp only [testOperator,SchwartzMap.add_apply,SchwartzMap.sum_apply,CompactMatrix.act_apply]
  rfl

/-- Exact transpose symbol of the weak commutator; the leading minus sign
comes from χD†−D†χ, so C_j=−A_jᵀ gives Σ(∂_jχ)A_jᵀ. -/
def commutatorTranspose (C : Fin A.dimension → CompactMatrix A.dimension t r)
    (c : NativeCutoff A i K) : CompactMatrix A.dimension t r where
  value := fun x => -(∑ j : Fin A.dimension,
    (fderiv ℝ c.value x (EuclideanSpace.basisFun (Fin A.dimension) ℝ j)) • (C j).value x)
  smooth := by
    apply ContDiff.neg
    apply ContDiff.sum
    intro j hj
    exact ((c.smooth.fderiv_right (by simp)).clm_apply contDiff_const).smul (C j).smooth
  carrier := c.carrier
  compact := c.compact_carrier
  support := by
    apply closure_minimal _ c.compact_carrier.isClosed
    intro x hx
    by_contra hn
    apply hx
    have hd : fderiv ℝ c.value x = 0 :=
      cutoff_zero_of_out ((tsupport_fderiv_subset (𝕜:=ℝ) (f:=c.value)).trans c.support_subset) hn
    simp only [hd,ContinuousLinearMap.zero_apply]
    change -(∑ j : Fin A.dimension, (0:ℝ) • (C j).value x) = 0
    calc
      _ = -(0 : NativeE t →L[ℝ] NativeE r) :=
        congrArg Neg.neg (Finset.sum_eq_zero (fun j _ => zero_smul ℝ ((C j).value x)))
      _ = 0 := neg_zero

/-- Literal Schwartz-test identity, including all boundary/zero extensions.
Only the principal derivative of the same scalar cutoff remains. -/
theorem test_commutator (C : Fin A.dimension → CompactMatrix A.dimension t r)
    (Z : CompactMatrix A.dimension t r) (c : NativeCutoff A i K)
    (f : SchwartzMap A.Model (NativeE t)) :
    c.cutoffTest r (testOperator C Z f) - testOperator C Z (c.cutoffTest t f) =
      (commutatorTranspose C c).act f := by
  apply SchwartzMap.ext
  intro x
  simp only [SchwartzMap.sub_apply,NativeCutoff.cutoffTest_apply,testOperator_apply,
    CompactMatrix.act_apply]
  have hd : fderiv ℝ (c.cutoffTest t f) x =
      (fderiv ℝ c.value x).smulRight (f x) + c.value x • fderiv ℝ f x := by
    rw [show (c.cutoffTest t f : A.Model → NativeE t) = c.value • (f : A.Model → NativeE t) by
      funext y
      exact c.cutoffTest_apply t f y]
    simpa only [add_comm] using
      ((c.smooth.differentiable (by simp) x).hasFDerivAt.smul (f.hasFDerivAt x)).fderiv
  rw [hd]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply,map_add,map_smul,Finset.sum_add_distrib,
    ← Finset.smul_sum,commutatorTranspose,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.sum_apply]
  simp only [smul_add]
  abel

/-- The actual negative-order functional is evaluated on the unchanged
original Schwartz graph insertion. -/
def distribution (m : ℕ) (T : Negative A.dimension r m)
    (f : SchwartzMap A.Model (NativeE r)) : ℝ :=
  T ((show SchwartzGraphCore A.dimension r m from f) : SchwartzGraphCompletion A.dimension r m)

theorem distribution_sub (m : ℕ) (T : Negative A.dimension r m)
    (f g : SchwartzMap A.Model (NativeE r)) :
    distribution m T (f-g) = distribution m T f - distribution m T g := by
  change T ((show SchwartzGraphCore A.dimension r m from f-g) : SchwartzGraphCompletion A.dimension r m) = _
  rw [show ((show SchwartzGraphCore A.dimension r m from f-g) : SchwartzGraphCompletion A.dimension r m) =
      ((show SchwartzGraphCore A.dimension r m from f) : SchwartzGraphCompletion A.dimension r m) -
      ((show SchwartzGraphCore A.dimension r m from g) : SchwartzGraphCompletion A.dimension r m) by
        exact UniformSpace.Completion.coe_sub _ _]
  exact T.map_sub _ _

/-- E13 is really consumed: the commutator is the completed negative matrix
multiplier by the real adjoint of the literal transpose symbol. -/
theorem weak_commutator_E13 (C : Fin A.dimension → CompactMatrix A.dimension t r)
    (Z : CompactMatrix A.dimension t r) (c : NativeCutoff A i K) (m : ℕ)
    (T : Negative A.dimension r m) (f : SchwartzMap A.Model (NativeE t)) :
    distribution m (c.negativeMultiplier r m T) (testOperator C Z f) -
      distribution m T (testOperator C Z (c.cutoffTest t f)) =
    distribution m
      (negativeCompactMatrix (commutatorTranspose C c).adjoint.value
        ((commutatorTranspose C c).adjoint.smooth.of_le (by simp))
        (commutatorTranspose C c).adjoint.carrier (commutatorTranspose C c).adjoint.compact
        (commutatorTranspose C c).adjoint.support T) f := by
  rw [show distribution m (c.negativeMultiplier r m T) (testOperator C Z f) =
      distribution m T (c.cutoffTest r (testOperator C Z f)) from
        c.negativeMultiplier_original r m T (testOperator C Z f)]
  rw [← distribution_sub,test_commutator]
  unfold distribution
  rw [negativeCompactMatrix_distribution (commutatorTranspose C c).adjoint.value
    (commutatorTranspose C c).adjoint.smooth (commutatorTranspose C c).adjoint.carrier
    (commutatorTranspose C c).adjoint.compact (commutatorTranspose C c).adjoint.support T f]
  congr 1
  apply congrArg (fun g : SchwartzMap A.Model (NativeE r) =>
    ((show SchwartzGraphCore A.dimension r m from g) : SchwartzGraphCompletion A.dimension r m))
  apply SchwartzMap.ext
  intro x
  change (commutatorTranspose C c).value x (f x) =
    ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint ((commutatorTranspose C c).value x)) (f x)
  rw [ContinuousLinearMap.adjoint_adjoint]

end Native
end P038.WeakFirstOrderCommutator
