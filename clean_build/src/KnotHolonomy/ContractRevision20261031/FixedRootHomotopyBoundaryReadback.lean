import KnotHolonomy.ContractRevision20261031.FixedRootPathSubdivision
import KnotHolonomy.ContractRevision20261031.FixedRootEndpointHomotopyGrid

/-!
Only the finite boundary-row readback needed by the genuine actual path
quotient. The induction is performed on arbitrary finite endpoint maps,
with no physical Raw, chosen phase atlas or homotopy witness in its type.
The actual caller supplies the already constructed grid and its literal
bottom/top boundary identities. No new geometric or physical premise is
introduced in that caller. SOURCE_ONLY until native validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function
open scoped unitInterval

namespace KnotHolonomy.ContractRevision20261031.FixedRootHomotopyBoundaryReadback
open FixedRootEndpointTransport FixedRootEndpointGrid
open FixedRootEndpointHomotopyGrid FixedRootPathSubdivision

universe u v
variable {X : Type u} {J : Type v}

/-- A cell cover supplies the cover of any one literal horizontal row. -/
theorem rootCoverBoundary_cover
    (f : I × I → X) (t : ℕ → I) (cell : ℕ → ℕ → J) (U : J → Set X)
    (ht : Monotone t)
    (hcell : ∀ i j, MapsTo f
      (Icc (t i) (t (i+1)) ×ˢ Icc (t j) (t (j+1))) (U (cell i j)))
    (j : ℕ) (gamma : I → X) (hrow : ∀ s, f (s,t j) = gamma s) :
    ∀ i, MapsTo gamma (Icc (t i) (t (i+1))) (U (cell i j)) := by
  intro i s hs
  rw [← hrow s]
  exact @hcell i j (s,t j) ⟨hs,⟨le_rfl,ht (Nat.le_succ j)⟩⟩

/-- The same row is exactly the finite subdivision transport. No
induction over an actual physical datum is needed in downstream calls. -/
theorem rootCoverBoundary_transport
    (f : I × I → X) (t : ℕ → I) (cell : ℕ → ℕ → J)
    (psi : J → X → ℝ) (F : J → Fin 3 → X → ℝ)
    (j : ℕ) (gamma : I → X) (hrow : ∀ s, f (s,t j) = gamma s) (n : ℕ) :
    rootGridRow (rootCoverHorizontal f t cell psi F) j n =
      rootSubdivisionTransport gamma t (fun i => cell i j) psi F n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext v
    change rootCoverHorizontal f t cell psi F n j
        (rootGridRow (rootCoverHorizontal f t cell psi F) j n v) = _
    rw [ih]
    simp only [rootCoverHorizontal,hrow,rootSubdivisionTransport,rootGridRow]

#print axioms rootCoverBoundary_cover
#print axioms rootCoverBoundary_transport
end KnotHolonomy.ContractRevision20261031.FixedRootHomotopyBoundaryReadback
end
