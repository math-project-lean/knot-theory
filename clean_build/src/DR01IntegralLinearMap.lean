import DR01NativeIntegralOperator

/-!
Assembly of the genuine integral into SC01's smooth form carrier. The two
regularity inputs are separate obligations, to be discharged from the proved
smooth homotopy and original chart calculus. No homotopy identity, derivative
exchange, or primitive existence is an input here.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Set Manifold MeasureTheory
open scoped Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

attribute [local instance] tangentNorm tangentNormedSpace fibreFormNorm
  fibreFormRealSpace fibreFormComplexSpace fibreFormComplete

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

/-- Actual integrability at each fixed original tangent fibre. -/
def NativeTimeIntegrable (P : ℝ × M → M) (k : ℕ)
    (a : SC01.PointForms (M := M) I (k + 1)) : Prop :=
  ∀ p, IntervalIntegrable (nativeTimeIntegrand I P k a p) volume 0 1

/-- The original integral, bundled as a complex linear map after its actual
integrability and smoothness have been proved. -/
def nativeIntegralLinearMap (P : ℝ × M → M) (k : ℕ)
    (hsm : ∀ a : SC01.NativeSmooth (M := M) I (k + 1),
      nativeIntegralK I P k a.val ∈ SC01.NativeSmooth (M := M) I k)
    (hi : ∀ a : SC01.NativeSmooth (M := M) I (k + 1),
      NativeTimeIntegrable I P k a.val) :
    SC01.NativeSmooth (M := M) I (k + 1) →ₗ[ℂ] SC01.NativeSmooth (M := M) I k where
  toFun a := ⟨nativeIntegralK I P k a.val, hsm a⟩
  map_add' a b := by
    apply Subtype.ext
    exact nativeIntegralK_add I P k a.val b.val (hi a) (hi b)
  map_smul' c a := by
    apply Subtype.ext
    exact nativeIntegralK_smul I P k c a.val

theorem nativeIntegralLinearMap_underlying (P : ℝ × M → M) (k : ℕ)
    (hsm : ∀ a : SC01.NativeSmooth (M := M) I (k + 1),
      nativeIntegralK I P k a.val ∈ SC01.NativeSmooth (M := M) I k)
    (hi : ∀ a : SC01.NativeSmooth (M := M) I (k + 1),
      NativeTimeIntegrable I P k a.val)
    (a : SC01.NativeSmooth (M := M) I (k + 1)) :
    (nativeIntegralLinearMap I P k hsm hi a).val = nativeIntegralK I P k a.val := rfl

#print axioms nativeIntegralLinearMap
#print axioms nativeIntegralLinearMap_underlying

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
