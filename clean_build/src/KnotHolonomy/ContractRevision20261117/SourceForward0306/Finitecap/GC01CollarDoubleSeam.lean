import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CollarProductReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01BoundedSeamHomeomorph
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- A boundary-preserving collar product gives the actual open part of the
literal double. The map is not an unspecified isomorphism: on each copy it is
the original collar followed by the original quotient inclusion. -/
def collarDoubleHomeomorph {M : Type*} [TopologicalSpace M]
    (B U : Set M) (ε : ℝ) (hU : IsOpen U)
    (e : BoundedHalfProduct B ε ≃ₜ U)
    (he : ∀ z, e z ∈ subsetBoundary B U ↔ z ∈ boundedHalfBoundary B ε) :
    Double (boundedHalfBoundary B ε) ≃ₜ range (doubleSubsetMap B U) :=
  (mapHomeomorph (boundedHalfBoundary B ε) (subsetBoundary B U) e he).trans
    (doubleOpenSubsetHomeomorph B U hU)

theorem collarDoubleHomeomorph_copy {M : Type*} [TopologicalSpace M]
    (B U : Set M) (ε : ℝ) (hU : IsOpen U)
    (e : BoundedHalfProduct B ε ≃ₜ U)
    (he : ∀ z, e z ∈ subsetBoundary B U ↔ z ∈ boundedHalfBoundary B ε)
    (side : Bool) (z : BoundedHalfProduct B ε) :
    (collarDoubleHomeomorph B U ε hU e he
      (inclusion (boundedHalfBoundary B ε) side z)).val =
        inclusion B side (e z).val := rfl

/-- Signed finite-radius seam coordinates on the literal doubled collar. -/
def collarDoubleSeam {M : Type*} [TopologicalSpace M]
    (B U : Set M) (ε : ℝ) (hU : IsOpen U)
    (e : BoundedHalfProduct B ε ≃ₜ U)
    (he : ∀ z, e z ∈ subsetBoundary B U ↔ z ∈ boundedHalfBoundary B ε) :
    range (doubleSubsetMap B U) ≃ₜ range (boundedSeamForward B ε) :=
  (collarDoubleHomeomorph B U ε hU e he).symm.trans (boundedSeamHomeomorph B ε)

theorem collarDoubleSeam_copy {M : Type*} [TopologicalSpace M]
    (B U : Set M) (ε : ℝ) (hU : IsOpen U)
    (e : BoundedHalfProduct B ε ≃ₜ U)
    (he : ∀ z, e z ∈ subsetBoundary B U ↔ z ∈ boundedHalfBoundary B ε)
    (side : Bool) (z : BoundedHalfProduct B ε) :
    (collarDoubleSeam B U ε hU e he
      (collarDoubleHomeomorph B U ε hU e he
        (inclusion (boundedHalfBoundary B ε) side z))).val =
      (z.1,signedNormal side z.2.val) := by
  change ((boundedSeamHomeomorph B ε)
    ((collarDoubleHomeomorph B U ε hU e he).symm
      ((collarDoubleHomeomorph B U ε hU e he)
        (inclusion (boundedHalfBoundary B ε) side z)))).val = _
  rw [Homeomorph.symm_apply_apply, boundedSeamHomeomorph_readback,
    boundedSeamForward_inclusion]

#print axioms collarDoubleHomeomorph
#print axioms collarDoubleHomeomorph_copy
#print axioms collarDoubleSeam
#print axioms collarDoubleSeam_copy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
