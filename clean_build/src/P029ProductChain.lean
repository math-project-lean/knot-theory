import P029GradedComparison

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false
namespace P029Homogeneous
universe u v w
variable (L : Type u) [DecidableEq L]
variable (C : ℕ → Finset L → Type v) (E : ℕ → Finset L → Type w)
variable [∀ q s, AddCommGroup (C q s)] [∀ q s, Module ℂ (C q s)]
variable [∀ q s, AddCommGroup (E q s)] [∀ q s, Module ℂ (E q s)]
variable (f : ∀ q s, C q s →ₗ[ℂ] E q s)
variable (DA : Module.End ℂ (Pos L C)) (DB : Module.End ℂ (Pos L E))
variable (cutA : CutChain L C DA) (cutB : CutChain L E DB)

/-- Equality in every actual homogeneous total is equality on the full
positive product; no infinite sum or continuity hypothesis is needed. -/
theorem chain_of_graded
    (h : ∀ N (a : Total L C N),
      gradedD L E DB (raises_of_cut L E DB cutB) N (gradedMap L C E f N a) =
        gradedMap L C E f (N+1) (gradedD L C DA (raises_of_cut L C DA cutA) N a)) :
    ∀ a, DB (cellMap L C E f a) = cellMap L C E f (DA a) := by
  intro a
  have ht : ∀ t, cut L E t (DB (cellMap L C E f a)) =
      cut L E t (cellMap L C E f (DA a)) := by
    intro t
    cases t with
    | zero => rw [cut_zero,cut_zero]
    | succ t =>
      cases t with
      | zero =>
        calc
          cut L E 1 (DB (cellMap L C E f a)) =
              DB (cut L E 0 (cellMap L C E f a)) := (cutB 0 _).symm
          _ = 0 := by rw [cut_zero,map_zero]
          _ = cellMap L C E f (DA (cut L C 0 a)) := by rw [cut_zero,map_zero,map_zero]
          _ = cut L E 1 (cellMap L C E f (DA a)) := by rw [cutA,cellMap_cut]
      | succ N =>
        have he := congrArg Subtype.val (h N ⟨cut L C (N+1) a,cut_mem L C (N+1) a⟩)
        change DB (cellMap L C E f (cut L C (N+1) a)) =
          cellMap L C E f (DA (cut L C (N+1) a)) at he
        rw [cellMap_cut,cutB,cutA,cellMap_cut] at he
        exact he
  apply Subtype.ext
  funext q s
  have he := congrArg (fun z : Pos L E => z.val q s) (ht (q+s.card))
  simpa only [cut_apply,if_pos rfl,ite_true] using he

end P029Homogeneous
