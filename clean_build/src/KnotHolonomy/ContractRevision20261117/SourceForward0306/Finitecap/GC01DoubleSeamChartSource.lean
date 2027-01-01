import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01DoubleSeamCharts
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Exact source of the signed Euclidean seam chart, on both original copies.
The only tangential condition is membership in the actual boundary chart. -/
theorem collarDoubleEuclideanSeam_source_copy {M : Type*} [TopologicalSpace M]
    (B U : Set M) (ε : ℝ) (hU : IsOpen U)
    (e : BoundedHalfProduct B ε ≃ₜ U)
    (he : ∀ z, e z ∈ subsetBoundary B U ↔ z ∈ boundedHalfBoundary B ε)
    (b0 : B) (c : OpenPartialHomeomorph B (Fin 3 → ℝ))
    (side : Bool) (z : BoundedHalfProduct B ε) :
    (collarDoubleHomeomorph B U ε hU e he
      (inclusion (boundedHalfBoundary B ε) side z)).val ∈
        (collarDoubleEuclideanSeam B U ε hU e he b0 c).source ↔ z.1 ∈ c.source := by
  let w := collarDoubleHomeomorph B U ε hU e he
    (inclusion (boundedHalfBoundary B ε) side z)
  change (w.val ∈ range (doubleSubsetMap B U) ∧
    collarDoublePartialSeam B U ε hU e he b0 w.val ∈
      (c.prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph).source) ↔ _
  have hr : collarDoublePartialSeam B U ε hU e he b0 w.val =
      (z.1,signedNormal side z.2.val) :=
    collarDoublePartialSeam_readback B U ε hU e he b0 side z
  rw [hr]
  constructor
  · intro h; exact h.2.1
  · intro h; exact ⟨w.property,h,Set.mem_univ _⟩

#print axioms collarDoubleEuclideanSeam_source_copy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
