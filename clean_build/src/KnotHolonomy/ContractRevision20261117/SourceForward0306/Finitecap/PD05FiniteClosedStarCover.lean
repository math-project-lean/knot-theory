import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD05FiniteSupportInduction
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04RationalEmptySupport
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
open PD04
variable {X : Type} [TopologicalSpace X] {I : Type} [DecidableEq I]

theorem emptySupportFold (d : ℕ) (ori : ∀ p : X, supportH d ({p} : Set X)) :
    FiniteSupportFold d ori ∅ := by
  have h (n : ℕ) : Subsingleton (supportH n (∅ : Set X)) := by
    change Subsingleton (((DG01.RationalCap.qSubsetPair (∅ : Set X)ᶜ).chainComplex DG01.coeff).homology n)
    rw [compl_empty]
    exact empty_rational_homology X n
  refine FiniteSupportFold.leaf _ isClosed_empty (fun k _ => h k) ?_ ⟨0,?_⟩
  · intro a b _
    exact (h d).elim a b
  · intro p
    exact False.elim p.property

def closedStarIntersection (K : I → Set X) (a : Finset I) : Set X :=
  {x | ∀ i ∈ a, x ∈ K i}

def closedStarFiniteUnion (K : I → Set X) (a b : Finset I) : Set X :=
  {x | ∃ i ∈ a, x ∈ closedStarIntersection K (insert i b)}

theorem closedStarIntersection_insert (K : I → Set X) (i : I) (b : Finset I) :
    closedStarIntersection K (insert i b) = K i ∩ closedStarIntersection K b := by
  ext x
  simp [closedStarIntersection,Finset.mem_insert]

theorem closedStarFiniteUnion_insert (K : I → Set X) (i : I) (a b : Finset I) :
    closedStarFiniteUnion K (insert i a) b =
      closedStarIntersection K (insert i b) ∪ closedStarFiniteUnion K a b := by
  ext x
  simp only [closedStarFiniteUnion,mem_ofPred_eq,Finset.mem_insert,mem_union]
  constructor
  · rintro ⟨j,hj,hx⟩
    rcases hj with rfl|hj
    · exact Or.inl hx
    · exact Or.inr ⟨j,hj,hx⟩
  · rintro (hx|⟨j,hj,hx⟩)
    · exact ⟨i,Or.inl rfl,hx⟩
    · exact ⟨j,Or.inr hj,hx⟩

theorem closedStarFiniteUnion_overlap (K : I → Set X) (i : I) (a b : Finset I) :
    closedStarIntersection K (insert i b) ∩ closedStarFiniteUnion K a b =
      closedStarFiniteUnion K a (insert i b) := by
  ext x
  simp only [mem_inter_iff,closedStarFiniteUnion,mem_ofPred_eq,closedStarIntersection_insert]
  constructor
  · rintro ⟨⟨hi,hb⟩,j,hj,hjK,_⟩
    exact ⟨j,hj,hjK,hi,hb⟩
  · rintro ⟨j,hj,hjK,hi,hb⟩
    exact ⟨⟨hi,hb⟩,j,hj,hjK,hb⟩

/-- Actual finite cover recursion keeps exactly the finite intersections, not
a hypothesis that arbitrary two unions are chart stars. -/
theorem closedStar_coverFold (d : ℕ) (ori : ∀ p : X, supportH d ({p} : Set X))
    (K : I → Set X)
    (leaf : ∀ a : Finset I, a.Nonempty → FiniteSupportFold d ori (closedStarIntersection K a))
    (a b : Finset I) : FiniteSupportFold d ori (closedStarFiniteUnion K a b) := by
  induction a using Finset.induction_on generalizing b with
  | empty =>
    have h : closedStarFiniteUnion K ∅ b = ∅ := by ext x; simp [closedStarFiniteUnion]
    rw [h]
    exact emptySupportFold d ori
  | insert i a _ ih =>
    rw [closedStarFiniteUnion_insert]
    refine FiniteSupportFold.join _ _
      (leaf (insert i b) ⟨i,Finset.mem_insert_self _ _⟩) (ih b) ?_
    rw [closedStarFiniteUnion_overlap]
    exact ih (insert i b)

theorem actualClosedStar_supportFold (d : ℕ) (ori : ∀ p : X, supportH d ({p} : Set X))
    (K : I → Set X)
    (leaf : ∀ a : Finset I, a.Nonempty → FiniteSupportFold d ori (closedStarIntersection K a))
    (a : Finset I) : FiniteSupportFold d ori (⋃ i ∈ a, K i) := by
  have h : closedStarFiniteUnion K a ∅ = ⋃ i ∈ a, K i := by
    ext x
    simp [closedStarFiniteUnion,closedStarIntersection,mem_iUnion]
  rw [←h]
  exact closedStar_coverFold d ori K leaf a ∅

#print axioms emptySupportFold
#print axioms actualClosedStar_supportFold
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD05
