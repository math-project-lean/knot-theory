import KnotHolonomy.ContractRevision20261114.ActualCapComplexLinearDifferential030

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
universe u
variable {V W : ℕ → Type u}
variable [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
variable [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]

abbrev Cycles (D : ∀ k, V k →ₗ[ℂ] V (k+1)) (k : ℕ) := LinearMap.ker (D k)

def dToCycles (D : ∀ k, V k →ₗ[ℂ] V (k+1))
    (h : ∀ k, (D (k+1)).comp (D k) = 0) (k : ℕ) : V k →ₗ[ℂ] Cycles D (k+1) :=
  (D k).codRestrict (Cycles D (k+1)) (fun v => by
    exact LinearMap.congr_fun (h k) v)

def Boundaries (D : ∀ k, V k →ₗ[ℂ] V (k+1))
    (h : ∀ k, (D (k+1)).comp (D k) = 0) : (k : ℕ) → Submodule ℂ (Cycles D k)
  | 0 => ⊥
  | k+1 => LinearMap.range (dToCycles D h k)

abbrev Cohomology (D : ∀ k, V k →ₗ[ℂ] V (k+1))
    (h : ∀ k, (D (k+1)).comp (D k) = 0) (k : ℕ) :=
  (Cycles D k) ⧸ Boundaries D h k

def cycleMap (D : ∀ k, V k →ₗ[ℂ] V (k+1)) (E : ∀ k, W k →ₗ[ℂ] W (k+1))
    (f : ∀ k, V k →ₗ[ℂ] W k) (hf : ∀ k, (E k).comp (f k) = (f (k+1)).comp (D k))
    (k : ℕ) : Cycles D k →ₗ[ℂ] Cycles E k :=
  ((f k).comp (Cycles D k).subtype).codRestrict (Cycles E k) (fun v => by
    change E k (f k v.val) = 0
    rw [show E k (f k v.val) = f (k+1) (D k v.val) from LinearMap.congr_fun (hf k) v.val]
    have hv : D k v.val = 0 := v.property
    rw [hv, map_zero])

theorem cycleMap_boundaries (D : ∀ k, V k →ₗ[ℂ] V (k+1))
    (E : ∀ k, W k →ₗ[ℂ] W (k+1))
    (hD : ∀ k, (D (k+1)).comp (D k) = 0)
    (hE : ∀ k, (E (k+1)).comp (E k) = 0)
    (f : ∀ k, V k →ₗ[ℂ] W k) (hf : ∀ k, (E k).comp (f k) = (f (k+1)).comp (D k))
    (k : ℕ) : Boundaries D hD k ≤ (Boundaries E hE k).comap (cycleMap D E f hf k) := by
  cases k with
  | zero => exact bot_le
  | succ k =>
    intro v hv
    change ∃ a, dToCycles D hD k a = v at hv
    rcases hv with ⟨a, rfl⟩
    change ∃ b, dToCycles E hE k b = cycleMap D E f hf (k+1) (dToCycles D hD k a)
    exact ⟨f k a, Subtype.ext (LinearMap.congr_fun (hf k) a)⟩

def inducedCohomologyMap (D : ∀ k, V k →ₗ[ℂ] V (k+1))
    (E : ∀ k, W k →ₗ[ℂ] W (k+1))
    (hD : ∀ k, (D (k+1)).comp (D k) = 0)
    (hE : ∀ k, (E (k+1)).comp (E k) = 0)
    (f : ∀ k, V k →ₗ[ℂ] W k) (hf : ∀ k, (E k).comp (f k) = (f (k+1)).comp (D k))
    (k : ℕ) : Cohomology D hD k →ₗ[ℂ] Cohomology E hE k :=
  Submodule.mapQ _ _ (cycleMap D E f hf k) (cycleMap_boundaries D E hD hE f hf k)

#print axioms inducedCohomologyMap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
