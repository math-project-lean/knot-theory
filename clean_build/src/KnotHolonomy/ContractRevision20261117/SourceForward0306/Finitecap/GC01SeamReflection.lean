import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01SeamRegionReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01DoubleEuclideanModel
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- The actual quotient reflection fixes tangential coordinates and reverses
exactly the signed collar coordinate. This is not yet a full-F orientation
claim: it is the literal chart equation needed by that remaining proof. -/
theorem collarDoubleEuclideanSeam_reflection {M : Type*} [TopologicalSpace M]
    (B U : Set M) (ε : ℝ) (hU : IsOpen U)
    (e : BoundedHalfProduct B ε ≃ₜ U)
    (he : ∀ z, e z ∈ subsetBoundary B U ↔ z ∈ boundedHalfBoundary B ε)
    (p : B) (c : OpenPartialHomeomorph B (Fin 3 → ℝ)) (w : Double B) :
    let C := collarDoubleEuclideanSeam B U ε hU e he p c
    w ∈ C.source → reflection B w ∈ C.source ∧
      C (reflection B w) = ((C w).1,-(C w).2) := by
  let C := collarDoubleEuclideanSeam B U ε hU e he p c
  dsimp only
  intro hw
  obtain ⟨side,b,rfl⟩ := every_point_on_original_copy B w
  have hb : b ∈ U := by
    have hr := collarDoubleEuclideanSeam_projection_region B U ε hU e he p c
      (inclusion B side b) hw
    simpa only [projection_inclusion] using hr
  have h1 := collarDoubleEuclideanSeam_region_copy B U ε hU e he p c side ⟨b,hb⟩
  have h2 := collarDoubleEuclideanSeam_region_copy B U ε hU e he p c (!side) ⟨b,hb⟩
  refine ⟨h2.1.mpr (h1.1.mp hw),?_⟩
  change C (inclusion B (!side) b) = ((C (inclusion B side b)).1,-(C (inclusion B side b)).2)
  rw [h2.2,h1.2]
  cases side <;> simp [signedNormal]

theorem collarDoubleEuclideanSeam_reflection_coordinates {M : Type*} [TopologicalSpace M]
    (B U : Set M) (ε : ℝ) (hU : IsOpen U)
    (e : BoundedHalfProduct B ε ≃ₜ U)
    (he : ∀ z, e z ∈ subsetBoundary B U ↔ z ∈ boundedHalfBoundary B ε)
    (p : B) (c : OpenPartialHomeomorph B (Fin 3 → ℝ)) :
    let C := collarDoubleEuclideanSeam B U ε hU e he p c
    ContDiffOn ℝ ∞ (fun u => C (reflection B (C.symm u))) C.target := by
  let C := collarDoubleEuclideanSeam B U ε hU e he p c
  have hlin : ContDiffOn ℝ ∞ (fun u : (Fin 3 → ℝ) × ℝ => (u.1,-u.2)) C.target :=
    contDiff_fst.contDiffOn.prodMk contDiff_snd.contDiffOn.neg
  apply hlin.congr
  intro u hu
  have h := (collarDoubleEuclideanSeam_reflection B U ε hU e he p c
    (C.symm u) (C.map_target hu)).2
  rwa [C.right_inv hu] at h

#print axioms collarDoubleEuclideanSeam_reflection
#print axioms collarDoubleEuclideanSeam_reflection_coordinates
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
