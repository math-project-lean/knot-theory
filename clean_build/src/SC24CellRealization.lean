import SC24PrismHomotopy

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open CategoryTheory
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24.Universal

/-- An ordered product simplex in the product of the original ordered
m-simplex with itself. Both vertex projections are monotone. -/
def Valid (m k : ℕ) (c : Cell) : Prop :=
  c.length = k+1 ∧ (∀ v ∈ c, v ≤ (m,m)) ∧ c.Pairwise (· ≤ ·)

instance validDecidable (m k : ℕ) (c : Cell) : Decidable (Valid m k c) := by
  unfold Valid
  infer_instance

def coord (right : Bool) (v : Vertex) : ℕ := if right then v.2 else v.1

theorem coord_le (right : Bool) {v w : Vertex} (h : v ≤ w) :
    coord right v ≤ coord right w := by
  cases right
  · exact h.1
  · exact h.2

/-- The literal original simplex-category morphism of either projection. -/
def cellMap (m k : ℕ) (c : Cell) (hc : Valid m k c) (right : Bool) : ⦋k⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.mkHom
    { toFun := fun i => ⟨coord right (c[i.val]'(by rw [hc.1]; exact i.isLt)), by
        have hv := hc.2.1 _ (List.getElem_mem (by rw [hc.1]; exact i.isLt))
        have h := coord_le right hv
        have hm : coord right (m,m) = m := by cases right <;> rfl
        rw [hm] at h
        exact Nat.lt_succ_of_le h⟩
      monotone' := by
        intro i j hij
        have hv := hc.2.2.rel_get_of_le
          (a := ⟨i.val, by rw [hc.1]; exact i.isLt⟩)
          (b := ⟨j.val, by rw [hc.1]; exact j.isLt⟩) hij
        exact coord_le right hv }

def realizeCell (S : SSet.{0}) (m k : ℕ) (s : S _⦋m⦌)
    (c : Cell) (hc : Valid m k c) (right : Bool) : S _⦋k⦌ :=
  S.map (cellMap m k c hc right).op s

theorem valid_eraseIdx (m k : ℕ) (c : Cell) (hc : Valid m (k+1) c) (i : Fin (k+2)) :
    Valid m k (c.eraseIdx i.val) := by
  refine ⟨?_, ?_, List.Pairwise.sublist (c.eraseIdx_sublist i.val) hc.2.2⟩
  · rw [List.length_eraseIdx, if_pos (by rw [hc.1]; exact i.isLt), hc.1]
    omega
  · intro v hv
    exact hc.2.1 v ((c.eraseIdx_sublist i.val).subset hv)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24.Universal
