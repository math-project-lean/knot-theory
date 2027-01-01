import P029HomogeneousTotal
import Mathlib.LinearAlgebra.Pi

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

namespace P029Homogeneous
universe u v
variable (L : Type u) [DecidableEq L]
variable (C : ℕ → Finset L → Type v)
variable [∀ q s, AddCommGroup (C q s)] [∀ q s, Module ℂ (C q s)]

/-- Reassembly takes each original nonempty cell from its unique total
degree q+card(s)-1. All homogeneous summands already vanish on empty cells. -/
def reassemble (f : ∀ N, Total L C N) : Pos L C :=
  ⟨fun q s => (f (q+s.card-1)).val.val q s, by
    intro q
    exact (f (q+(∅ : Finset L).card-1)).val.property q⟩

/-- The full positive product is the product of its homogeneous diagonals;
the forward map is the existing literal cut operation. -/
def homogeneousProductEquiv : Pos L C ≃ₗ[ℂ] (∀ N, Total L C N) where
  toFun a N := ⟨cut L C (N+1) a, cut_mem L C (N+1) a⟩
  invFun := reassemble L C
  left_inv a := by
    apply Subtype.ext
    funext q s
    change (if q+s.card=(q+s.card-1)+1 then a.val q s else 0) = a.val q s
    by_cases hs : s = ∅
    · subst s
      rw [a.property q]
      split <;> rfl
    · have hc := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
      rw [if_pos (by omega)]
  right_inv f := by
    funext N
    apply Subtype.ext
    apply Subtype.ext
    funext q s
    change (if q+s.card=N+1 then (f (q+s.card-1)).val.val q s else 0) =
      (f N).val.val q s
    by_cases h : q+s.card=N+1
    · rw [if_pos h]
      have hn : q+s.card-1=N := by omega
      rw [hn]
    · rw [if_neg h]
      exact ((f N).property q s h).symm
  map_add' a b := by
    funext N
    apply Subtype.ext
    exact (cut L C (N+1)).map_add a b
  map_smul' c a := by
    funext N
    apply Subtype.ext
    exact (cut L C (N+1)).map_smul c a

@[simp] theorem homogeneousProductEquiv_apply (a : Pos L C) (N q : ℕ) (s : Finset L) :
    (homogeneousProductEquiv L C a N).val.val q s =
      if q+s.card=N+1 then a.val q s else 0 := rfl

@[simp] theorem homogeneousProductEquiv_symm_apply
    (f : ∀ N, Total L C N) (q : ℕ) (s : Finset L) :
    ((homogeneousProductEquiv L C).symm f).val q s =
      (f (q+s.card-1)).val.val q s := rfl

/-- The degreewise differential acts on the full product with a zero
degree-zero component, before transport to the original positive cells. -/
def gradedProductD (δ : ∀ N, Total L C N →ₗ[ℂ] Total L C (N+1)) :
    Module.End ℂ (∀ N, Total L C N) where
  toFun f N := match N with
    | 0 => 0
    | N+1 => δ N (f N)
  map_add' f g := by
    funext N
    cases N with
    | zero => exact (zero_add _).symm
    | succ N => exact (δ N).map_add (f N) (g N)
  map_smul' c f := by
    funext N
    cases N with
    | zero => exact (smul_zero c).symm
    | succ N => exact (δ N).map_smul c (f N)

theorem gradedProductD_square
    (δ : ∀ N, Total L C N →ₗ[ℂ] Total L C (N+1))
    (hsq : ∀ N, (δ (N+1)).comp (δ N) = 0) (f : ∀ N, Total L C N) :
    gradedProductD L C δ (gradedProductD L C δ f) = 0 := by
  funext N
  cases N with
  | zero => rfl
  | succ N =>
    cases N with
    | zero => exact (δ 0).map_zero
    | succ N => exact LinearMap.congr_fun (hsq N) (f N)

def differentialFromGraded (δ : ∀ N, Total L C N →ₗ[ℂ] Total L C (N+1)) :
    Module.End ℂ (Pos L C) :=
  (homogeneousProductEquiv L C).symm.toLinearMap.comp
    ((gradedProductD L C δ).comp (homogeneousProductEquiv L C).toLinearMap)

theorem differentialFromGraded_readback
    (δ : ∀ N, Total L C N →ₗ[ℂ] Total L C (N+1)) (a : Pos L C) :
    homogeneousProductEquiv L C (differentialFromGraded L C δ a) =
      gradedProductD L C δ (homogeneousProductEquiv L C a) :=
  (homogeneousProductEquiv L C).apply_symm_apply _

theorem differentialFromGraded_square
    (δ : ∀ N, Total L C N →ₗ[ℂ] Total L C (N+1))
    (hsq : ∀ N, (δ (N+1)).comp (δ N) = 0) (a : Pos L C) :
    differentialFromGraded L C δ (differentialFromGraded L C δ a) = 0 := by
  apply (homogeneousProductEquiv L C).injective
  rw [differentialFromGraded_readback, differentialFromGraded_readback,
    gradedProductD_square L C δ hsq, map_zero]

end P029Homogeneous
