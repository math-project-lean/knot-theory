import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01FirstCopySingularPullback

/-!
The concrete comparison of pairs comes from the literal quotient construction
and does not require an atlas certificate. It must not be mistaken for a
production of the GC01 atlas or a proof that restriction is an isomorphism.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open CategoryTheory Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier
open GC01

variable {x : TargetSpectralPoint} {d : SourceWorkingDisk x} {n : ℕ} {hn : 0 < n}

def actualSecondCopy : Set (ActualAuxiliaryDouble x d n hn) :=
  range (inclusion (actualBoundary x d n hn) false)

theorem inclusion_true_mem_actualSecondCopy_iff (z : CapFilledCarrier x d n) :
    inclusion (actualBoundary x d n hn) true z ∈ actualSecondCopy (x := x) (d := d) (n := n) (hn := hn) ↔
      z ∈ actualBoundary x d n hn := by
  constructor
  · rintro ⟨w, hw⟩
    exact ((seam_eq_iff (actualBoundary x d n hn) z w).mp hw.symm).2
  · intro hz
    exact ⟨z, ((seam_eq_iff (actualBoundary x d n hn) z z).mpr ⟨rfl, hz⟩).symm⟩

def firstCopyBoundaryTop :
    TopCat.of (actualBoundary x d n hn) ⟶
      TopCat.of (actualSecondCopy (x := x) (d := d) (n := n) (hn := hn)) :=
  TopCat.ofHom ⟨fun z => ⟨inclusion (actualBoundary x d n hn) true z.val,
    (inclusion_true_mem_actualSecondCopy_iff (hn := hn) z.val).mpr z.property⟩,
    ((inclusion_continuous (actualBoundary x d n hn) true).comp continuous_subtype_val).subtype_mk _⟩

def subsetTop {X : Type} [TopologicalSpace X] (A : Set X) :
    TopCat.of A ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

theorem firstCopyBoundaryTop_comm :
    subsetTop (actualBoundary x d n hn) ≫ firstCopyTop x d n hn =
      firstCopyBoundaryTop (x := x) (d := d) (n := n) (hn := hn) ≫ subsetTop actualSecondCopy :=
  rfl

#print axioms firstCopyBoundaryTop_comm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01
