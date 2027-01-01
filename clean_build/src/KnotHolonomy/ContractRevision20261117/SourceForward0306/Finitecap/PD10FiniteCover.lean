import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD10ClosedFourCover

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
open Set

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD10

/-- The finite-cover induction retains all intersections of the same
native family. The gluing premise is discharged by the signed five-term
comparison in the actual cap application. -/
theorem finite_cover_intersection_induction {X ι : Type*}
    (P : Set X → Prop) (empty : P ∅)
    (glue : ∀ U V, P U → P V → P (U ∩ V) → P (U ∪ V))
    (s : Finset ι) (U : ι → Set X)
    (base : ∀ J : Set ι, J.Nonempty → P (⋂ i ∈ J, U i)) :
    P (⋃ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty => simpa using empty
  | @insert a s ha ih =>
    have pa : P (U a) := by simpa using base {a} (singleton_nonempty a)
    have ps : P (⋃ i ∈ s, U i) := ih U base
    have pi : P (U a ∩ ⋃ i ∈ s, U i) := by
      have b : ∀ J : Set ι, J.Nonempty → P (⋂ i ∈ J, (U a ∩ U i)) := by
        intro J hJ
        have he : (⋂ i ∈ J, (U a ∩ U i)) = ⋂ i ∈ insert a J, U i := by
          ext x
          simp only [mem_iInter, mem_inter_iff]
          constructor
          · intro h i hi
            rcases hi with rfl | hi
            · obtain ⟨j,hj⟩ := hJ
              exact (h j hj).1
            · exact (h i hi).2
          · intro h i hi
            exact ⟨h a (mem_insert a J),h i (mem_insert_of_mem a hi)⟩
        rw [he]
        exact base (insert a J) (insert_nonempty a J)
      have h := ih (fun i => U a ∩ U i) b
      have he : (⋃ i ∈ s, (U a ∩ U i)) = U a ∩ ⋃ i ∈ s, U i := by
        ext x
        simp only [mem_iUnion, mem_inter_iff]
        constructor
        · rintro ⟨i,hi,hax,hix⟩
          exact ⟨hax,i,hi,hix⟩
        · rintro ⟨hax,i,hi,hix⟩
          exact ⟨i,hi,hax,hix⟩
      rwa [he] at h
    simpa using glue (U a) (⋃ i ∈ s, U i) pa ps pi

#print axioms finite_cover_intersection_induction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD10
