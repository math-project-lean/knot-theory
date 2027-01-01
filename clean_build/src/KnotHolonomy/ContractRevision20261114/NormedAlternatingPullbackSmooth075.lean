import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-!
SOURCE-FIRST / UNBUILT. Child Lean/import/probe/compiler/guard0.

A genuine smooth variable pullback operator on normed real alternating
forms, constructed recursively from fixed continuous linear operators.
At step k+1 the operator is (k+1)^-1 alt o post(Hk J) o pre(J) o curry.
Its diagonal value is EXACTLY alpha.compContinuousLinearMap J: the stock
UNSCALED alt(curry B)=(k+1) times B cancels the polarization coefficient.
Thus the recursive operator is the diagonal of ordinary slot polarization
(1/k! if expanded), NOT a change to exterior-D normalization or physical1/n.
Degree0 has the genuine empty-slot identity and no invalid division.

Smoothness follows from the actual bounded CLM composition/application
API on opaque normed V/W, then specializes to the actual CAM carriers.
No wanted pullback smoothness is a premise, no complete/finite target,
complex Module/character or SOURCE hypothesis is introduced. This is a
calculus producer; actual Gamma charts must still supply its inputs.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261114.NormedAlternatingPullbackSmooth075

universe uE uF uV uW
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Opaque normed coefficient spaces keep the operator dictionaries local
until the actual alternating spaces are substituted. -/
private def operatorStep {V : Type uV} {W : Type uW}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (C : V →L[ℝ] E →L[ℝ] W) (Aop : (E →L[ℝ] W) →L[ℝ] V)
    (U : W →L[ℝ] W) (J : E →L[ℝ] E) : V →L[ℝ] V :=
  Aop.comp ((ContinuousLinearMap.compL ℝ E W W U).comp
    (((ContinuousLinearMap.compL ℝ E E W).flip J).comp C))

private theorem operatorStep_contDiff {V : Type uV} {W : Type uW}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (C : V →L[ℝ] E →L[ℝ] W) (Aop : (E →L[ℝ] W) →L[ℝ] V)
    (H : (E →L[ℝ] E) → W →L[ℝ] W) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (fun J => operatorStep C Aop (H J) J) := by
  let P : (W →L[ℝ] W) →L[ℝ] ((E →L[ℝ] W) →L[ℝ] (E →L[ℝ] W)) :=
    ContinuousLinearMap.compL ℝ E W W
  let Q : (E →L[ℝ] E) →L[ℝ] ((E →L[ℝ] W) →L[ℝ] (E →L[ℝ] W)) :=
    (ContinuousLinearMap.compL ℝ E E W).flip
  have hPGlobal : ContDiff ℝ ∞ P :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := W →L[ℝ] W)
      (F := (E →L[ℝ] W) →L[ℝ] (E →L[ℝ] W)) (n := ∞) P
  have hP : ContDiff ℝ ∞ (fun J => P (H J)) := hPGlobal.comp hH
  have hQ : ContDiff ℝ ∞ Q :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] E)
      (F := (E →L[ℝ] W) →L[ℝ] (E →L[ℝ] W)) (n := ∞) Q
  have hC : ContDiff ℝ ∞ (fun _ : E →L[ℝ] E => C) := contDiff_const
  have hA : ContDiff ℝ ∞ (fun _ : E →L[ℝ] E => Aop) := contDiff_const
  exact hA.clm_comp (hP.clm_comp (hQ.clm_comp hC))

/-- Actual all-degree diagonal polarization operator, built only from
fixed continuous linear constructors. Coefficients return to the SAME
normed CAM; no new form carrier or character action is involved. -/
def alternatingPullbackOperator : (k : ℕ) → (E →L[ℝ] E) →
    ((E [⋀^Fin k]→L[ℝ] F) →L[ℝ] (E [⋀^Fin k]→L[ℝ] F))
  | 0, _ => ContinuousLinearMap.id ℝ (E [⋀^Fin 0]→L[ℝ] F)
  | k + 1, J => ((k + 1 : ℝ)⁻¹) •
      operatorStep
        (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := F) (n := k)).toContinuousLinearMap
        (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ E F)
        (alternatingPullbackOperator k J) J

/-- The diagonal is EXACTLY the original all-slot pullback, unscaled.
The inverse integer factor is only polarization bookkeeping and cancels.
The empty Fin0 case is proved directly. -/
theorem alternatingPullbackOperator_apply (k : ℕ) (J : E →L[ℝ] E) :
    ∀ A : E [⋀^Fin k]→L[ℝ] F,
      alternatingPullbackOperator k J A = A.compContinuousLinearMap J := by
  induction k with
  | zero =>
    intro A
    apply ContinuousAlternatingMap.ext
    intro v
    change A v = A (fun i => J (v i))
    apply congrArg (fun u : Fin 0 → E => A u)
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    intro A
    let B := A.compContinuousLinearMap J
    have hcur : (alternatingPullbackOperator k J).comp (A.curryLeft.comp J) = B.curryLeft := by
      apply ContinuousLinearMap.ext
      intro w
      change alternatingPullbackOperator k J (A.curryLeft (J w)) = B.curryLeft w
      rw [ih]
      exact (ContinuousAlternatingMap.curryLeft_compContinuousLinearMap A J w).symm
    change ((k + 1 : ℝ)⁻¹) •
      ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ E F
        ((alternatingPullbackOperator k J).comp (A.curryLeft.comp J)) = B
    rw [hcur,ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,
      ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft]
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    simp only [Nat.cast_add,Nat.cast_one]
    have hk : (k + 1 : ℝ) ≠ 0 := by positivity
    rw [inv_mul_cancel₀ hk,one_smul]

private theorem alternatingPullbackOperator_contDiff (k : ℕ) :
    ContDiff ℝ ∞ (alternatingPullbackOperator (E := E) (F := F) k) := by
  induction k with
  | zero =>
    change ContDiff ℝ ∞ (fun _ : E →L[ℝ] E => ContinuousLinearMap.id ℝ (E [⋀^Fin 0]→L[ℝ] F))
    exact contDiff_const
  | succ k ih =>
    let C : (E [⋀^Fin (k + 1)]→L[ℝ] F) →L[ℝ] E →L[ℝ] (E [⋀^Fin k]→L[ℝ] F) :=
      (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := F) (n := k)).toContinuousLinearMap
    let Aop : (E →L[ℝ] E [⋀^Fin k]→L[ℝ] F) →L[ℝ] (E [⋀^Fin (k + 1)]→L[ℝ] F) :=
      ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ E F
    change ContDiff ℝ ∞ (fun J => ((k + 1 : ℝ)⁻¹) •
      operatorStep C Aop (alternatingPullbackOperator k J) J)
    exact (operatorStep_contDiff C Aop (alternatingPullbackOperator k) ih).const_smul ((k + 1 : ℝ)⁻¹)

/-- Genuine C-infinity of variable all-slot pullback. The coefficient
form and Jacobian smoothness are input TEST-FUNCTION properties, not new
SOURCE assumptions; actual Gamma chart geometry will derive the latter.
No target completeness, finite-dimensionality, complex basis or character. -/
theorem alternatingPullback_contDiffOn (k : ℕ)
    (A : E → E [⋀^Fin k]→L[ℝ] F) (J : E → E →L[ℝ] E) (U : Set E)
    (hA : ContDiffOn ℝ ∞ A U) (hJ : ContDiffOn ℝ ∞ J U) :
    ContDiffOn ℝ ∞ (fun x => (A x).compContinuousLinearMap (J x)) U := by
  have hOp : ContDiffOn ℝ ∞ (fun x => alternatingPullbackOperator k (J x)) U :=
    (alternatingPullbackOperator_contDiff (E := E) (F := F) k).comp_contDiffOn hJ
  apply (hOp.clm_apply hA).congr
  intro x hx
  exact (alternatingPullbackOperator_apply k (J x) (A x)).symm

end KnotHolonomy.ContractRevision20261114.NormedAlternatingPullbackSmooth075
