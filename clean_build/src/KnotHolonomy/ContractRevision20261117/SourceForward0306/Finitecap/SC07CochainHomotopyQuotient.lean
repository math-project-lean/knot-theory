import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01LinearQuotients
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 240000
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
open SC01
universe u
variable {V W : ℕ → Type u}
variable [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
variable [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
variable (D : ∀ k, V k →ₗ[ℂ] V (k+1)) (E : ∀ k, W k →ₗ[ℂ] W (k+1))
variable (hD : ∀ k, (D (k+1)).comp (D k) = 0) (hE : ∀ k, (E (k+1)).comp (E k) = 0)
variable (f g : ∀ k, V k →ₗ[ℂ] W k)
variable (hf : ∀ k, (E k).comp (f k) = (f (k+1)).comp (D k))
variable (hg : ∀ k, (E k).comp (g k) = (g (k+1)).comp (D k))

/-- In degree zero there is no negative-degree summand. The orientation is
endpoint minus start in both equations. -/
structure EndpointCochainHomotopy where
  lower : ∀ k, V (k+1) →ₗ[ℂ] W k
  degreeZero : f 0 - g 0 = (lower 0).comp (D 0)
  degreeSucc : ∀ k, f (k+1) - g (k+1) =
    (E k).comp (lower k) + (lower (k+1)).comp (D (k+1))

theorem homotopicCycle_boundary (K : EndpointCochainHomotopy D E f g)
    (k : ℕ) (c : Cycles D k) :
    cycleMap D E f hf k c - cycleMap D E g hg k c ∈ Boundaries E hE k := by
  cases k with
  | zero =>
    change cycleMap D E f hf 0 c - cycleMap D E g hg 0 c ∈ (⊥ : Submodule ℂ (Cycles E 0))
    rw [Submodule.mem_bot]
    apply Subtype.ext
    have he := LinearMap.congr_fun K.degreeZero c.val
    have hc : D 0 c.val = 0 := c.property
    change f 0 c.val - g 0 c.val = K.lower 0 (D 0 c.val) at he
    change f 0 c.val - g 0 c.val = 0
    simpa only [hc,map_zero] using he
  | succ k =>
    change ∃ b, dToCycles E hE k b =
      cycleMap D E f hf (k+1) c - cycleMap D E g hg (k+1) c
    refine ⟨K.lower k c.val, Subtype.ext ?_⟩
    have he := LinearMap.congr_fun (K.degreeSucc k) c.val
    have hc : D (k+1) c.val = 0 := c.property
    change f (k+1) c.val - g (k+1) c.val =
      E k (K.lower k c.val) + K.lower (k+1) (D (k+1) c.val) at he
    change E k (K.lower k c.val) = f (k+1) c.val - g (k+1) c.val
    simpa only [hc,map_zero,add_zero] using he.symm

theorem homotopic_induced_equal (K : EndpointCochainHomotopy D E f g) (k : ℕ) :
    inducedCohomologyMap D E hD hE f hf k = inducedCohomologyMap D E hD hE g hg k := by
  apply LinearMap.ext
  intro c
  refine Submodule.Quotient.induction_on (Boundaries D hD k) c ?_
  intro a
  change (Boundaries E hE k).mkQ (cycleMap D E f hf k a) =
    (Boundaries E hE k).mkQ (cycleMap D E g hg k a)
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply LinearMap.mem_ker.mp
  rw [Submodule.ker_mkQ]
  exact homotopicCycle_boundary D E hE f g hf hg K k a

#print axioms homotopic_induced_equal
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
