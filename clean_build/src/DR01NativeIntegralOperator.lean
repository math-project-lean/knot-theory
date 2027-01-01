import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativeCarrier
import DR01CartanAlgebra
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
The actual integral on SC01's original pointwise form carrier.

Time is the first tangent direction.  The interval is closed and oriented
from 0 to 1; the minus sign is required by GC12's H_0=id, H_1=const b.
This raw definition does not assert smoothness, preservation of tangential
trace, or the homotopy identity.  Those are separate proof obligations before
it can be restricted to SC01.NativeSmooth and its actual relative kernel.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Set Manifold MeasureTheory ContinuousAlternatingMap
open scoped Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

-- A fixed fibre is represented by its model E. These local norm instances
-- are used only for Bochner integration in that fixed fibre; they do not
-- assume that the raw coefficient function is continuous as its base varies.
local instance tangentNorm (p : M) : NormedAddCommGroup (TangentSpace I p) :=
  inferInstanceAs (NormedAddCommGroup E)

local instance tangentNormedSpace (p : M) : NormedSpace ℝ (TangentSpace I p) :=
  inferInstanceAs (NormedSpace ℝ E)

local instance fibreFormNorm (p : M) (k : ℕ) :
    NormedAddCommGroup (TangentSpace I p [⋀^Fin k]→L[ℝ] ℂ) :=
  inferInstanceAs (NormedAddCommGroup (E [⋀^Fin k]→L[ℝ] ℂ))

local instance fibreFormRealSpace (p : M) (k : ℕ) :
    NormedSpace ℝ (TangentSpace I p [⋀^Fin k]→L[ℝ] ℂ) :=
  inferInstanceAs (NormedSpace ℝ (E [⋀^Fin k]→L[ℝ] ℂ))

local instance fibreFormComplexSpace (p : M) (k : ℕ) :
    NormedSpace ℂ (TangentSpace I p [⋀^Fin k]→L[ℝ] ℂ) :=
  inferInstanceAs (NormedSpace ℂ (E [⋀^Fin k]→L[ℝ] ℂ))

local instance fibreFormComplete (p : M) (k : ℕ) :
    CompleteSpace (TangentSpace I p [⋀^Fin k]→L[ℝ] ℂ) :=
  inferInstanceAs (CompleteSpace (E [⋀^Fin k]→L[ℝ] ℂ))

/-- Pull back the original covector by the actual within derivative of the
given homotopy, then evaluate its time direction in the first slot. -/
def nativeTimeIntegrand (P : ℝ × M → M) (k : ℕ)
    (a : SC01.PointForms (M := M) I (k + 1)) (p : M) (t : ℝ) :
    TangentSpace I p [⋀^Fin k]→L[ℝ] ℂ :=
  timeComponent k ((a (P (t, p))).compContinuousLinearMap
    (mfderivWithin (𝓘(ℝ, ℝ).prod I) I P
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) (t, p)))

/-- The negative actual Bochner integral for the original GC12 endpoint order. -/
def nativeIntegralK (P : ℝ × M → M) (k : ℕ)
    (a : SC01.PointForms (M := M) I (k + 1)) : SC01.PointForms (M := M) I k :=
  fun p => -∫ t in (0 : ℝ)..1, nativeTimeIntegrand I P k a p t

theorem nativeTimeIntegrand_apply (P : ℝ × M → M) (k : ℕ)
    (a : SC01.PointForms (M := M) I (k + 1)) (p : M) (t : ℝ)
    (v : Fin k → TangentSpace I p) :
    nativeTimeIntegrand I P k a p t v =
      a (P (t, p)) (fun i =>
        (mfderivWithin (𝓘(ℝ, ℝ).prod I) I P
          (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) (t, p))
          (Matrix.vecCons (1, 0) (fun j => (0, v j)) i)) := rfl

theorem nativeTimeIntegrand_add (P : ℝ × M → M) (k : ℕ)
    (a b : SC01.PointForms (M := M) I (k + 1)) (p : M) (t : ℝ) :
    nativeTimeIntegrand I P k (a + b) p t =
      nativeTimeIntegrand I P k a p t + nativeTimeIntegrand I P k b p t := rfl

theorem nativeTimeIntegrand_smul (P : ℝ × M → M) (k : ℕ) (c : ℂ)
    (a : SC01.PointForms (M := M) I (k + 1)) (p : M) (t : ℝ) :
    nativeTimeIntegrand I P k (c • a) p t = c • nativeTimeIntegrand I P k a p t := rfl

@[simp] theorem nativeTimeIntegrand_zero (P : ℝ × M → M) (k : ℕ) (p : M) (t : ℝ) :
    nativeTimeIntegrand I P k 0 p t = 0 := by
  ext v
  rfl

theorem nativeIntegralK_zero (P : ℝ × M → M) (k : ℕ) :
    nativeIntegralK I P k 0 = 0 := by
  funext p
  simp [nativeIntegralK]

theorem nativeIntegralK_add (P : ℝ × M → M) (k : ℕ)
    (a b : SC01.PointForms (M := M) I (k + 1))
    (ha : ∀ p, IntervalIntegrable (nativeTimeIntegrand I P k a p) volume 0 1)
    (hb : ∀ p, IntervalIntegrable (nativeTimeIntegrand I P k b p) volume 0 1) :
    nativeIntegralK I P k (a + b) = nativeIntegralK I P k a + nativeIntegralK I P k b := by
  funext p
  simp only [nativeIntegralK, nativeTimeIntegrand_add, Pi.add_apply]
  rw [intervalIntegral.integral_add (ha p) (hb p), neg_add]

theorem nativeIntegralK_smul (P : ℝ × M → M) (k : ℕ) (c : ℂ)
    (a : SC01.PointForms (M := M) I (k + 1)) :
    nativeIntegralK I P k (c • a) = c • nativeIntegralK I P k a := by
  funext p
  simp only [nativeIntegralK, nativeTimeIntegrand_smul, Pi.smul_apply,
    intervalIntegral.integral_smul, smul_neg]

theorem nativeIntegralK_apply (P : ℝ × M → M) (k : ℕ)
    (a : SC01.PointForms (M := M) I (k + 1)) (p : M)
    (hi : IntervalIntegrable (nativeTimeIntegrand I P k a p) volume 0 1)
    (v : Fin k → TangentSpace I p) :
    nativeIntegralK I P k a p v =
      -∫ t in (0 : ℝ)..1, nativeTimeIntegrand I P k a p t v := by
  change -(ContinuousAlternatingMap.apply ℝ (TangentSpace I p) ℂ v
      (∫ t in (0 : ℝ)..1, nativeTimeIntegrand I P k a p t)) = _
  rw [← (ContinuousAlternatingMap.apply ℝ (TangentSpace I p) ℂ v).intervalIntegral_comp_comm hi]
  rfl

#print axioms nativeIntegralK
#print axioms nativeIntegralK_zero
#print axioms nativeIntegralK_add
#print axioms nativeIntegralK_smul
#print axioms nativeIntegralK_apply

end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR01
