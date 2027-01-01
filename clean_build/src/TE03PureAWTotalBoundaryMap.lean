import TE03PureAWTotalGraded

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW

/-- The sources of the two actual tensor differential arrows entering
a given bidegree of the original graded direct sum. -/
def leftSourceIndex {n : ℕ} (b : Bidegree n) : Bidegree (n+1) :=
  ⟨(b.1.1+1,b.1.2), by
    have h := b.property
    change b.1.1+1+b.1.2 = n+1
    omega⟩

def rightSourceIndex {n : ℕ} (b : Bidegree n) : Bidegree (n+1) :=
  ⟨(b.1.1,b.1.2+1), by
    have h := b.property
    change b.1.1+(b.1.2+1) = n+1
    omega⟩

/-- Actual output component of the tensor differential: the original
left differential plus the original right differential with Koszul sign.
No identification with normalized or alternate factor complexes. -/
def awTotalBoundaryComponent (X Y : TopCat.{0}) (n : ℕ) (b : Bidegree n) :
    awTotal X Y (n+1) →ₗ[ℚ] awSummand X Y b :=
  ((leftTensorBoundary X Y b.1.1 b.1.2).hom).comp
    (DirectSum.component ℚ (Bidegree (n+1)) (fun a : Bidegree (n+1) => awSummand X Y a) (leftSourceIndex b)) +
  ((-1:ℤ)^b.1.1) •
    (((rightTensorBoundary X Y b.1.1 b.1.2).hom).comp
      (DirectSum.component ℚ (Bidegree (n+1)) (fun a : Bidegree (n+1) => awSummand X Y a) (rightSourceIndex b)))

/-- Assemble the finitely many actual differential components into the
literal direct sum; the finite-coordinate equivalence is linear and uses
this very same bidegree index and summands. -/
def awTotalBoundary (X Y : TopCat.{0}) (n : ℕ) :
    awTotal X Y (n+1) ⟶ awTotal X Y n :=
  ModuleCat.ofHom
    ((DirectSum.linearEquivFunOnFintype ℚ (Bidegree n) (fun b : Bidegree n => awSummand X Y b)).symm.toLinearMap.comp
      (LinearMap.pi (awTotalBoundaryComponent X Y n)))

theorem awTotalBoundary_component (X Y : TopCat.{0}) (n : ℕ)
    (b : Bidegree n) (z : awTotal X Y (n+1)) :
    DirectSum.component ℚ (Bidegree n) (fun a : Bidegree n => awSummand X Y a) b
        (awTotalBoundary X Y n z) =
      awTotalBoundaryComponent X Y n b z := by
  let e := DirectSum.linearEquivFunOnFintype ℚ (Bidegree n) (fun b : Bidegree n => awSummand X Y b)
  change (e (e.symm (fun a => awTotalBoundaryComponent X Y n a z))) b = _
  rw [e.apply_symm_apply]

#print axioms awTotalBoundary_component
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
