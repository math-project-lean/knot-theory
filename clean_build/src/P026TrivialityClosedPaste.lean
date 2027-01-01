import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.ContinuousOn

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
variable (S T : Set X) (hS : IsClosed S) (hT : IsClosed T)
  (cover : S ∪ T = univ) (F : C(S, Z)) (G : C(T, Z))
  (same : ∀ (x : X) (hs : x ∈ S) (ht : x ∈ T), F ⟨x,hs⟩ = G ⟨x,ht⟩)

def closedPasteValue (x : X) : Z := by
  classical
  exact if hs : x ∈ S then F ⟨x,hs⟩ else
    G ⟨x, (show x ∈ S ∪ T by rw [cover]; trivial).resolve_left hs⟩

theorem closedPasteValue_left (x : S) :
    closedPasteValue S T cover F G x = F x := by
  classical
  simp only [closedPasteValue, dite_eq_left x.property]

include same in
theorem closedPasteValue_right (x : T) :
    closedPasteValue S T cover F G x = G x := by
  classical
  by_cases hs : x.val ∈ S
  · simpa only [closedPasteValue, dite_eq_left hs] using same x hs x.property
  · simp only [closedPasteValue, dite_eq_right hs]

include hS hT same in
theorem closedPasteValue_continuous :
    Continuous (closedPasteValue S T cover F G) := by
  have hf : ContinuousOn (closedPasteValue S T cover F G) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : S.domRestrict (closedPasteValue S T cover F G) = F := by
      funext x
      exact closedPasteValue_left S T cover F G x
    rw [he]
    exact F.continuous
  have hg : ContinuousOn (closedPasteValue S T cover F G) T := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : T.domRestrict (closedPasteValue S T cover F G) = G := by
      funext x
      exact closedPasteValue_right S T cover F G same x
    rw [he]
    exact G.continuous
  have h := hf.union_of_isClosed hg hS hT
  rw [cover] at h
  exact continuousOn_univ.mp h

/-- Exact closed-set gluing of continuous fields; values on both original
pieces are preserved, including the full common boundary. -/
def closedPaste : C(X,Z) :=
  ⟨closedPasteValue S T cover F G,
    closedPasteValue_continuous S T hS hT cover F G same⟩

@[simp] theorem closedPaste_left (x : S) :
    closedPaste S T hS hT cover F G same x = F x :=
  closedPasteValue_left S T cover F G x

@[simp] theorem closedPaste_right (x : T) :
    closedPaste S T hS hT cover F G same x = G x :=
  closedPasteValue_right S T cover F G same x

#print axioms closedPaste
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Triviality
