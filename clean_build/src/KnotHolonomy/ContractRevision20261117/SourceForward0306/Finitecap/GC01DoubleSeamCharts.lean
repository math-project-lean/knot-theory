import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CollarDoubleSeam
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundaryCoordinateReadback
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Open partial seam chart on the literal double, with explicit off-domain
defaults. Its on-domain map is exactly the constructed signed collar map. -/
def collarDoublePartialSeam {M : Type*} [TopologicalSpace M]
    (B U : Set M) (ε : ℝ) (hU : IsOpen U)
    (e : BoundedHalfProduct B ε ≃ₜ U)
    (he : ∀ z, e z ∈ subsetBoundary B U ↔ z ∈ boundedHalfBoundary B ε)
    (b0 : B) : OpenPartialHomeomorph (Double B) (B × ℝ) :=
  openSubsetChart (range (doubleSubsetMap B U)) (range (boundedSeamForward B ε))
    (doubleOpenSubset_range_open B U hU) (boundedSeam_range_open B ε)
    (collarDoubleSeam B U ε hU e he) (inclusion B true b0.val) (b0,0)

def collarDoubleEuclideanSeam {M : Type*} [TopologicalSpace M]
    (B U : Set M) (ε : ℝ) (hU : IsOpen U)
    (e : BoundedHalfProduct B ε ≃ₜ U)
    (he : ∀ z, e z ∈ subsetBoundary B U ↔ z ∈ boundedHalfBoundary B ε)
    (b0 : B) (c : OpenPartialHomeomorph B (Fin 3 → ℝ)) :
    OpenPartialHomeomorph (Double B) ((Fin 3 → ℝ) × ℝ) :=
  (collarDoublePartialSeam B U ε hU e he b0).trans
    (c.prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph)

theorem collarDoublePartialSeam_readback {M : Type*} [TopologicalSpace M]
    (B U : Set M) (ε : ℝ) (hU : IsOpen U)
    (e : BoundedHalfProduct B ε ≃ₜ U)
    (he : ∀ z, e z ∈ subsetBoundary B U ↔ z ∈ boundedHalfBoundary B ε)
    (b0 : B) (side : Bool) (z : BoundedHalfProduct B ε) :
    collarDoublePartialSeam B U ε hU e he b0
      (collarDoubleHomeomorph B U ε hU e he
        (inclusion (boundedHalfBoundary B ε) side z)).val =
      (z.1,signedNormal side z.2.val) := by
  unfold collarDoublePartialSeam
  rw [openSubsetChart_apply _ _ _ _ _ _ _ _
    (collarDoubleHomeomorph B U ε hU e he
      (inclusion (boundedHalfBoundary B ε) side z)).property]
  exact collarDoubleSeam_copy B U ε hU e he side z

theorem collarDoubleEuclideanSeam_readback {M : Type*} [TopologicalSpace M]
    (B U : Set M) (ε : ℝ) (hU : IsOpen U)
    (e : BoundedHalfProduct B ε ≃ₜ U)
    (he : ∀ z, e z ∈ subsetBoundary B U ↔ z ∈ boundedHalfBoundary B ε)
    (b0 : B) (c : OpenPartialHomeomorph B (Fin 3 → ℝ))
    (side : Bool) (z : BoundedHalfProduct B ε) :
    collarDoubleEuclideanSeam B U ε hU e he b0 c
      (collarDoubleHomeomorph B U ε hU e he
        (inclusion (boundedHalfBoundary B ε) side z)).val =
      (c z.1,signedNormal side z.2.val) := by
  change (c.prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph)
    (collarDoublePartialSeam B U ε hU e he b0
      (collarDoubleHomeomorph B U ε hU e he
        (inclusion (boundedHalfBoundary B ε) side z)).val) = _
  rw [collarDoublePartialSeam_readback]
  rfl

#print axioms collarDoubleEuclideanSeam
#print axioms collarDoublePartialSeam_readback
#print axioms collarDoubleEuclideanSeam_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
