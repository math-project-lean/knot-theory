import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01TaylorGlue
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Two closed regions covering the ambient space glue actual Taylor data.
This is a proved gluing tool, not an assumed reflection extension. -/
theorem taylorSeries_local_closed_cover
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U A B : Set E} (hU : IsOpen U) (hA : IsClosed A) (hB : IsClosed B) (hcover : A ∪ B = Set.univ)
    {n : ℕ∞} {f : E → F} {P : E → FormalMultilinearSeries ℝ E F}
    (hfA : HasFTaylorSeriesUpToOn (n : WithTop ℕ∞) f P (U ∩ A))
    (hfB : HasFTaylorSeriesUpToOn (n : WithTop ℕ∞) f P (U ∩ B)) :
    HasFTaylorSeriesUpToOn (n : WithTop ℕ∞) f P U := by
  have hpoint : ∀ x, x ∈ A ∨ x ∈ B := by
    intro x
    have h : x ∈ A ∪ B := hcover.symm ▸ mem_univ x
    exact h
  have hAcB : Aᶜ ⊆ B := fun x hx => (hpoint x).resolve_left hx
  have hBcA : Bᶜ ⊆ A := fun x hx => (hpoint x).resolve_right hx
  refine ⟨?_, ?_, ?_⟩
  · intro x hxU
    rcases hpoint x with hx | hx
    · exact hfA.zero_eq x ⟨hxU,hx⟩
    · exact hfB.zero_eq x ⟨hxU,hx⟩
  · intro m hm x hxU
    by_cases hxA : x ∈ A
    · by_cases hxB : x ∈ B
      · have hu := (hfA.fderivWithin m hm x ⟨hxU,hxA⟩).union (hfB.fderivWithin m hm x ⟨hxU,hxB⟩)
        have heq : (U ∩ A) ∪ (U ∩ B) = U := by
          ext z
          constructor
          · rintro (hz | hz) <;> exact hz.1
          · intro hz
            rcases hpoint z with ha | hb
            · exact Or.inl ⟨hz,ha⟩
            · exact Or.inr ⟨hz,hb⟩
        rw [heq] at hu
        exact hu
      · have hAn : A ∈ nhds x := mem_of_superset (hB.isOpen_compl.mem_nhds hxB) hBcA
        exact ((hfA.fderivWithin m hm x ⟨hxU,hxA⟩).hasFDerivAt (inter_mem (hU.mem_nhds hxU) hAn)).hasFDerivWithinAt
    · have hxB := (hpoint x).resolve_left hxA
      have hBn : B ∈ nhds x := mem_of_superset (hA.isOpen_compl.mem_nhds hxA) hAcB
      exact ((hfB.fderivWithin m hm x ⟨hxU,hxB⟩).hasFDerivAt (inter_mem (hU.mem_nhds hxU) hBn)).hasFDerivWithinAt
  · intro m hm
    classical
    have hcA : ContinuousOn (fun x => P x m) (U ∩ closure A) :=
      (hfA.cont m hm).mono (by intro x hx; simpa only [hA.closure_eq] using hx)
    have hcB : ContinuousOn (fun x => P x m) (U ∩ closure Aᶜ) :=
      (hfB.cont m hm).mono (fun x hx => ⟨hx.1,(closure_minimal hAcB hB) hx.2⟩)
    have hc := ContinuousOn.piecewise (t := A) (s := U)
      (f := fun x => P x m) (g := fun x => P x m) (fun _ _ => rfl) hcA hcB
    simpa only [Set.piecewise_same] using hc

#print axioms taylorSeries_local_closed_cover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
