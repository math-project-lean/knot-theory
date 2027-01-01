import KnotHolonomy.ContractRevision20261031.FixedRootEndpointTransport

/-!
Only the finite rectangular-grid algebra needed for endpoint-relative
homotopy descent. A cell read in one supplied root-potential chart commutes
by the original chronological endpoint composition. Finite row and column
induction then compares the two boundary rows when the endpoint columns
are constant. No trace, ODE existence, global representation, or infinite
product is introduced. The actual open-cover grid and actual overlap-edge
identification must be supplied internally by the geometric consumer;
they are not new original physical assumptions. SOURCE_ONLY.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Function

namespace KnotHolonomy.ContractRevision20261031.FixedRootEndpointGrid
open FixedRootEndpointTransport

universe u
variable {X : Type u}

/-- A single actual local-potential chart gives both chronological routes
across a cell. Only its four endpoint values occur. -/
theorem rootEndpointTransport_cell
    (psi : X → ℝ) (F : Fin 3 → X → ℝ)
    (x00 x10 x01 x11 : X) (v : Fin 3 → ℝ) :
    rootEndpointTransport psi F x10 x11 (rootEndpointTransport psi F x00 x10 v) =
      rootEndpointTransport psi F x01 x11 (rootEndpointTransport psi F x00 x01 v) := by
  rw [rootEndpointTransport_comp,rootEndpointTransport_comp]

/-- Chronological transport through n horizontal edges of row j. -/
def rootGridRow (horizontal : ℕ → ℕ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (j : ℕ) : ℕ → (Fin 3 → ℝ) → (Fin 3 → ℝ)
  | 0 => id
  | n+1 => fun v => horizontal n j (rootGridRow horizontal j n v)

/-- Chronological transport through m vertical edges of column i. -/
def rootGridColumn (vertical : ℕ → ℕ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (i : ℕ) : ℕ → (Fin 3 → ℝ) → (Fin 3 → ℝ)
  | 0 => id
  | m+1 => fun v => vertical i m (rootGridColumn vertical i m v)

theorem rootGrid_strip
    (horizontal vertical : ℕ → ℕ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hcell : ∀ i j v,
      vertical (i+1) j (horizontal i j v) = horizontal i (j+1) (vertical i j v))
    (j n : ℕ) (v : Fin 3 → ℝ) :
    vertical n j (rootGridRow horizontal j n v) =
      rootGridRow horizontal (j+1) n (vertical 0 j v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rootGridRow]
    rw [hcell n j,ih]

theorem rootGrid_rectangle
    (horizontal vertical : ℕ → ℕ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hcell : ∀ i j v,
      vertical (i+1) j (horizontal i j v) = horizontal i (j+1) (vertical i j v))
    (n m : ℕ) (v : Fin 3 → ℝ) :
    rootGridColumn vertical n m (rootGridRow horizontal 0 n v) =
      rootGridRow horizontal m n (rootGridColumn vertical 0 m v) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [rootGridColumn]
    rw [ih,rootGrid_strip horizontal vertical hcell]

/-- The exact fixed-endpoint consequence needed for a genuine path
homotopy, after its finite grid has been supplied from the actual cover. -/
theorem rootGrid_fixedEndpoints
    (horizontal vertical : ℕ → ℕ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (hcell : ∀ i j v,
      vertical (i+1) j (horizontal i j v) = horizontal i (j+1) (vertical i j v))
    (n m : ℕ)
    (hleft : ∀ j v, vertical 0 j v = v)
    (hright : ∀ j v, vertical n j v = v) :
    rootGridRow horizontal m n = rootGridRow horizontal 0 n := by
  have hcolumn (i : ℕ) (hi : ∀ j v, vertical i j v = v)
      (k : ℕ) (v : Fin 3 → ℝ) : rootGridColumn vertical i k v = v := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [rootGridColumn,hi,ih]
  funext v
  have h := rootGrid_rectangle horizontal vertical hcell n m v
  rw [hcolumn n hright,hcolumn 0 hleft] at h
  exact h.symm

#print axioms rootEndpointTransport_cell
#print axioms rootGrid_strip
#print axioms rootGrid_rectangle
#print axioms rootGrid_fixedEndpoints
end KnotHolonomy.ContractRevision20261031.FixedRootEndpointGrid
end
