import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01DoubleSeamChartSource
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Every seam-chart source lies over the actual original collar region. -/
theorem collarDoubleEuclideanSeam_projection_region {M : Type*} [TopologicalSpace M]
    (B U : Set M) (ε : ℝ) (hU : IsOpen U)
    (e : BoundedHalfProduct B ε ≃ₜ U)
    (he : ∀ z, e z ∈ subsetBoundary B U ↔ z ∈ boundedHalfBoundary B ε)
    (p : B) (c : OpenPartialHomeomorph B (Fin 3 → ℝ)) (w : Double B)
    (hw : w ∈ (collarDoubleEuclideanSeam B U ε hU e he p c).source) :
    projection B w ∈ U := by
  have hr : w ∈ range (doubleSubsetMap B U) := hw.1
  rwa [doubleSubsetMap_range] at hr

/-- For an arbitrary point of the actual original collar region, the seam
chart reads precisely its actual collar inverse, with the original copy's
signed normal. This is the dictionary needed in mixed chart overlaps. -/
theorem collarDoubleEuclideanSeam_region_copy {M : Type*} [TopologicalSpace M]
    (B U : Set M) (ε : ℝ) (hU : IsOpen U)
    (e : BoundedHalfProduct B ε ≃ₜ U)
    (he : ∀ z, e z ∈ subsetBoundary B U ↔ z ∈ boundedHalfBoundary B ε)
    (p : B) (c : OpenPartialHomeomorph B (Fin 3 → ℝ)) (side : Bool) (y : U) :
    (inclusion B side y.val ∈ (collarDoubleEuclideanSeam B U ε hU e he p c).source ↔
      (e.symm y).1 ∈ c.source) ∧
    collarDoubleEuclideanSeam B U ε hU e he p c (inclusion B side y.val) =
      (c (e.symm y).1,signedNormal side (e.symm y).2.val) := by
  have hw : (collarDoubleHomeomorph B U ε hU e he
      (inclusion (boundedHalfBoundary B ε) side (e.symm y))).val = inclusion B side y.val := by
    rw [collarDoubleHomeomorph_copy,e.apply_symm_apply]
  rw [← hw]
  exact ⟨collarDoubleEuclideanSeam_source_copy B U ε hU e he p c side (e.symm y),
    collarDoubleEuclideanSeam_readback B U ε hU e he p c side (e.symm y)⟩

#print axioms collarDoubleEuclideanSeam_projection_region
#print axioms collarDoubleEuclideanSeam_region_copy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
