import P026TensorAllSlots
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026TensorAllSlots
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {X : Type w} [NormedAddCommGroup X] [NormedSpace ℝ X]

local instance (r : ℕ) : NormedAddCommGroup (Tensor r E V) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance (r : ℕ) : NormedSpace ℝ (Tensor r E V) :=
  ContinuousMultilinearMap.normedSpace
local instance (r : ℕ) : NormedAddCommGroup (E →L[ℝ] Tensor r E V) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance (r : ℕ) : NormedSpace ℝ (E →L[ℝ] Tensor r E V) :=
  ContinuousLinearMap.toNormedSpace

/-- The rank-zero constructor is a genuine continuous linear map. -/
def emptyTensor : V →L[ℝ] Tensor 0 E V :=
  LinearMap.mkContinuous
    { toFun := ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E)
      map_add' := by intro v w; ext a; rfl
      map_smul' := by intro c v; ext a; rfl }
    1 (by intro v; simp [ContinuousMultilinearMap.norm_constOfIsEmpty])

theorem tensor_smoothAt_of_apply [FiniteDimensional ℝ E]
    (r : ℕ) (s : X → Tensor r E V) (z : X)
    (hs : ∀ a, ContDiffAt ℝ ∞ (fun y => s y a) z) :
    ContDiffAt ℝ ∞ s z := by
  induction r with
  | zero =>
    have h := (emptyTensor (E := E) (V := V)).contDiff.contDiffAt.comp z (hs 0)
    convert h using 1
    funext y
    ext a
    change s y a = s y 0
    congr 1
    exact Subsingleton.elim _ _
  | succ r ih =>
    let e : Tensor (r+1) E V ≃ₗᵢ[ℝ] (E →L[ℝ] Tensor r E V) :=
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r+1) => E) V
    apply (ContinuousLinearEquiv.comp_contDiffAt_iff
      (F := Tensor (r+1) E V) (G := E →L[ℝ] Tensor r E V) e.toContinuousLinearEquiv).mp
    rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
    intro a
    apply ContDiffAt.contDiffWithinAt
    apply ih
    intro b
    exact hs (Fin.cons a b)

theorem tensor_apply_smoothAt (r : ℕ) (s : X → Tensor r E V) (a : X → Fin r → E) (z : X)
    (hs : ContDiffAt ℝ ∞ s z) (ha : ∀ j, ContDiffAt ℝ ∞ (fun y => a y j) z) :
    ContDiffAt ℝ ∞ (fun y => s y (a y)) z := by
  induction r with
  | zero =>
    have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) V 0).contDiff.contDiffAt.comp z hs
    convert h using 1
    funext y
    rw [show a y = 0 from Subsingleton.elim _ _]
    rfl
  | succ r ih =>
    have hb : IsBoundedLinearMap ℝ (fun f : Tensor (r+1) E V => f.curryLeft) :=
      { map_add := by intro f h; rfl
        map_smul := by intro a f; rfl
        bound := ⟨1,zero_lt_one,by
          intro f
          rw [ContinuousMultilinearMap.curryLeft_norm,one_mul]⟩ }
    have hc : ContDiffAt ℝ ∞ (fun y => (s y).curryLeft) z :=
      (IsBoundedLinearMap.contDiff (E := Tensor (r+1) E V)
        (F := E →L[ℝ] Tensor r E V) hb).contDiffAt.comp z hs
    have h := ih (fun y => (s y).curryLeft (a y 0)) (fun y => Fin.tail (a y))
      (hc.clm_apply (ha 0)) (fun j => ha j.succ)
    convert h using 1
    funext y
    change s y (a y) = s y (Fin.cons (a y 0) (Fin.tail (a y)))
    rw [Fin.cons_self_tail]

variable [FiniteDimensional ℝ E]

theorem direction_smoothAt {r : ℕ}
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)
    (s : E → Tensor r E V) (z : E)
    (hΓ : ContDiffAt ℝ ∞ Γ z) (hA : ContDiffAt ℝ ∞ A z)
    (hs : ContDiffAt ℝ ∞ s z) :
    ContDiffAt ℝ ∞ (direction Γ A s) z := by
  rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
  intro w
  apply ContDiffAt.contDiffWithinAt
  apply tensor_smoothAt_of_apply
  intro a
  simp_rw [direction_apply]
  apply ContDiffAt.sub
  · apply ContDiffAt.add
    · exact tensor_apply_smoothAt r _ (fun _ => a) z
        ((hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
        (fun _ => contDiffAt_const)
    · exact (hA.clm_apply contDiffAt_const).clm_apply
        (tensor_apply_smoothAt r s (fun _ => a) z hs (fun _ => contDiffAt_const))
  · apply ContDiffAt.sum
    intro j _
    apply tensor_apply_smoothAt r s _ z hs
    intro k
    by_cases hk : k = j
    · subst k
      simpa using (hΓ.clm_apply contDiffAt_const).clm_apply contDiffAt_const
    · simpa [Function.update_of_ne hk] using (contDiffAt_const :
        ContDiffAt ℝ ∞ (fun _ : E => a k) z)

theorem derivative_smoothOn {r : ℕ}
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (A : E → E →L[ℝ] V →L[ℝ] V)
    (s : E → Tensor r E V) (U : Set E) (hU : IsOpen U)
    (hΓ : ContDiffOn ℝ ∞ Γ U) (hA : ContDiffOn ℝ ∞ A U)
    (hs : ContDiffOn ℝ ∞ s U) :
    ContDiffOn ℝ ∞ (derivative Γ A s) U := by
  intro z hz
  have hd := direction_smoothAt Γ A s z
    (hΓ.contDiffAt (hU.mem_nhds hz)) (hA.contDiffAt (hU.mem_nhds hz))
    (hs.contDiffAt (hU.mem_nhds hz))
  exact (((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r+1) => E) V).symm
    ).contDiff.contDiffAt.comp z hd).contDiffWithinAt

#print axioms derivative_smoothOn
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026TensorAllSlots
end
