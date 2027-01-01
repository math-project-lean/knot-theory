import P029HomogeneousProduct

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

theorem homogeneousProductEquiv_cut (t N : ℕ) (a : Pos L C) :
    homogeneousProductEquiv L C (cut L C t a) N =
      if N+1=t then homogeneousProductEquiv L C a N else 0 := by
  apply Subtype.ext
  apply Subtype.ext
  funext q s
  by_cases h : N+1=t
  · rw [if_pos h]
    change (if q+s.card=N+1 then (if q+s.card=t then a.val q s else 0) else 0) =
      (if q+s.card=N+1 then a.val q s else 0)
    rw [← h]
    split <;> simp_all only [ite_true,ite_false]
  · rw [if_neg h]
    change (if q+s.card=N+1 then (if q+s.card=t then a.val q s else 0) else 0) = 0
    split
    · have ht : q+s.card ≠ t := by omega
      rw [if_neg ht]
    · rfl

theorem differentialFromGraded_cut
    (δ : ∀ N, Total L C N →ₗ[ℂ] Total L C (N+1)) (t : ℕ) (a : Pos L C) :
    differentialFromGraded L C δ (cut L C t a) =
      cut L C (t+1) (differentialFromGraded L C δ a) := by
  apply (homogeneousProductEquiv L C).injective
  rw [differentialFromGraded_readback]
  funext N
  rw [homogeneousProductEquiv_cut, differentialFromGraded_readback]
  cases N with
  | zero =>
    change 0 = if 0+1=t+1 then 0 else 0
    split <;> rfl
  | succ N =>
    change δ N (homogeneousProductEquiv L C (cut L C t a) N) =
      if (N+1)+1=t+1 then δ N (homogeneousProductEquiv L C a N) else 0
    rw [homogeneousProductEquiv_cut]
    by_cases h : N+1=t
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega), map_zero]

theorem differentialFromGraded_raises
    (δ : ∀ N, Total L C N →ₗ[ℂ] Total L C (N+1))
    (t : ℕ) (a : Pos L C) (ha : a ∈ pure L C t) :
    differentialFromGraded L C δ a ∈ pure L C (t+1) := by
  have hc := differentialFromGraded_cut L C δ t a
  rw [cut_eq L C a ha] at hc
  rw [hc]
  exact cut_mem L C (t+1) (differentialFromGraded L C δ a)

theorem differentialFromGraded_gradedD_apply
    (δ : ∀ N, Total L C N →ₗ[ℂ] Total L C (N+1))
    (N : ℕ) (a : Total L C N) :
    gradedD L C (differentialFromGraded L C δ)
      (differentialFromGraded_raises L C δ) N a = δ N a := by
  have hin : homogeneousProductEquiv L C a.val N = a :=
    Subtype.ext (cut_eq L C a.val a.property)
  have hout :
      homogeneousProductEquiv L C (differentialFromGraded L C δ a.val) (N+1) =
      gradedD L C (differentialFromGraded L C δ)
        (differentialFromGraded_raises L C δ) N a :=
    Subtype.ext (cut_eq L C _
      (differentialFromGraded_raises L C δ (N+1) a.val a.property))
  rw [← hout]
  have h := congrFun (differentialFromGraded_readback L C δ a.val) (N+1)
  change _ = δ N (homogeneousProductEquiv L C a.val N) at h
  rw [hin] at h
  exact h

theorem differentialFromGraded_gradedD
    (δ : ∀ N, Total L C N →ₗ[ℂ] Total L C (N+1)) (N : ℕ) :
    gradedD L C (differentialFromGraded L C δ)
      (differentialFromGraded_raises L C δ) N = δ N := by
  apply LinearMap.ext
  exact differentialFromGraded_gradedD_apply L C δ N

/-- A concrete cell of total weight N+2 reads the native degree-N
differential of the unique homogeneous input diagonal. -/
theorem differentialFromGraded_component
    (δ : ∀ N, Total L C N →ₗ[ℂ] Total L C (N+1))
    (a : Pos L C) (N q : ℕ) (s : Finset L) (h : q+s.card=N+2) :
    (differentialFromGraded L C δ a).val q s =
      (δ N (homogeneousProductEquiv L C a N)).val.val q s := by
  change (gradedProductD L C δ (homogeneousProductEquiv L C a)
    (q+s.card-1)).val.val q s = _
  have he : q+s.card-1=N+1 := by omega
  rw [he]
  rfl

theorem differentialFromGraded_degree_one
    (δ : ∀ N, Total L C N →ₗ[ℂ] Total L C (N+1))
    (a : Pos L C) (q : ℕ) (s : Finset L) (h : q+s.card=1) :
    (differentialFromGraded L C δ a).val q s = 0 := by
  change (gradedProductD L C δ (homogeneousProductEquiv L C a)
    (q+s.card-1)).val.val q s = _
  have he : q+s.card-1=0 := by omega
  rw [he]
  rfl

end P029Homogeneous
