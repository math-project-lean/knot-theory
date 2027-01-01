import KnotHolonomy.ContractRevision20261031.FixedRootEndpointGrid
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Connected.PathConnected

/-!
The finite geometric consumer for a genuine continuous homotopy square.
The mesh and cell charts come from the existing open-cover partition
theorem. Shared edges are genuine continuous paths obtained by convex
combination in the unit interval, so the already derived path-overlap
identity identifies their endpoint transports. Only then is finite grid
cancellation applied. SOURCE_ONLY; no global path quotient is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function
open scoped Topology unitInterval

namespace KnotHolonomy.ContractRevision20261031.FixedRootEndpointHomotopyGrid
open FixedRootEndpointTransport FixedRootEndpointGrid

universe u v
variable {X : Type u} [TopologicalSpace X] {J : Type v}

/-- Horizontal parameter comes first. The output is independent of any
unknown field or potential; it only uses the original open cover. -/
theorem exists_rootEndpointCoverGrid
    (f : I × I → X) (hf : Continuous f) (U : J → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ z, ∃ i, f z ∈ U i) :
    ∃ t : ℕ → I, t 0 = 0 ∧ Monotone t ∧
      ∃ N : ℕ, t N = 1 ∧ ∃ cell : ℕ → ℕ → J,
        ∀ i j, MapsTo f (Icc (t i) (t (i+1)) ×ˢ Icc (t j) (t (j+1))) (U (cell i j)) := by
  obtain ⟨t,hzero,hmono,⟨N,hend⟩,hcell⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval_prod_self
      (c := fun i => f ⁻¹' U i) (fun i => (hU i).preimage hf)
      (fun z _ => mem_iUnion.mpr (hcover z))
  choose cell hcell using hcell
  exact ⟨t,hzero,hmono,N,hend N le_rfl,cell,hcell⟩

def rootCoverHorizontal (f : I × I → X) (t : ℕ → I) (cell : ℕ → ℕ → J)
    (psi : J → X → ℝ) (F : J → Fin 3 → X → ℝ)
    (i j : ℕ) : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  rootEndpointTransport (psi (cell i j)) (F (cell i j))
    (f (t i,t j)) (f (t (i+1),t j))

def rootCoverVertical (f : I × I → X) (t : ℕ → I) (cell : ℕ → ℕ → J)
    (psi : J → X → ℝ) (F : J → Fin 3 → X → ℝ)
    (i j : ℕ) : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  rootEndpointTransport (psi (cell i j)) (F (cell i j))
    (f (t i,t j)) (f (t i,t (j+1)))

/-- The cell and shared-edge conditions are consumed here. In the actual
caller they are supplied from the original phase/eta data, not assumed as
new physical input. No global connectedness of an overlap is required. -/
theorem rootEndpointCoverGrid_fixedEnds
    (f : I × I → X) (hf : Continuous f) (U : J → Set X)
    (psi : J → X → ℝ) (F : J → Fin 3 → X → ℝ)
    (hcompat : ∀ i j x y, JoinedIn (U i ∩ U j) x y →
      rootEndpointTransport (psi i) (F i) x y = rootEndpointTransport (psi j) (F j) x y)
    (t : ℕ → I) (hzero : t 0 = 0) (hmono : Monotone t)
    (N : ℕ) (hend : t N = 1) (cell : ℕ → ℕ → J)
    (hcover : ∀ i j, MapsTo f
      (Icc (t i) (t (i+1)) ×ˢ Icc (t j) (t (j+1))) (U (cell i j)))
    (hleft : ∀ s : I, f (0,s) = f (0,0))
    (hright : ∀ s : I, f (1,s) = f (1,0)) :
    rootGridRow (rootCoverHorizontal f t cell psi F) N N =
      rootGridRow (rootCoverHorizontal f t cell psi F) 0 N := by
  have hcell : ∀ i j v,
      rootCoverVertical f t cell psi F (i+1) j
        (rootCoverHorizontal f t cell psi F i j v) =
      rootCoverHorizontal f t cell psi F i (j+1)
        (rootCoverVertical f t cell psi F i j v) := by
    intro i j v
    have hi : t i ≤ t (i+1) := hmono (Nat.le_succ i)
    have hj : t j ≤ t (j+1) := hmono (Nat.le_succ j)
    let edgeV : Path (f (t (i+1),t j)) (f (t (i+1),t (j+1))) :=
      { toFun s := f (t (i+1),Icc.convexComb (t j) (t (j+1)) s)
        continuous_toFun := hf.comp (continuous_const.prodMk (Icc.continuous_convexComb _ _))
        source' := by simp
        target' := by simp }
    have hVpath : JoinedIn (U (cell (i+1) j) ∩ U (cell i j))
        (f (t (i+1),t j)) (f (t (i+1),t (j+1))) := by
      refine ⟨edgeV,?_⟩
      intro s
      have hs : Icc.convexComb (t j) (t (j+1)) s ∈ Icc (t j) (t (j+1)) :=
        ⟨Icc.le_convexComb hj s,Icc.convexComb_le hj s⟩
      exact ⟨hcover (i+1) j ⟨⟨le_rfl,hmono (Nat.le_succ (i+1))⟩,hs⟩,
        hcover i j ⟨⟨hi,le_rfl⟩,hs⟩⟩
    let edgeH : Path (f (t i,t (j+1))) (f (t (i+1),t (j+1))) :=
      { toFun s := f (Icc.convexComb (t i) (t (i+1)) s,t (j+1))
        continuous_toFun := hf.comp ((Icc.continuous_convexComb _ _).prodMk continuous_const)
        source' := by simp
        target' := by simp }
    have hHpath : JoinedIn (U (cell i (j+1)) ∩ U (cell i j))
        (f (t i,t (j+1))) (f (t (i+1),t (j+1))) := by
      refine ⟨edgeH,?_⟩
      intro s
      have hs : Icc.convexComb (t i) (t (i+1)) s ∈ Icc (t i) (t (i+1)) :=
        ⟨Icc.le_convexComb hi s,Icc.convexComb_le hi s⟩
      exact ⟨hcover i (j+1) ⟨hs,⟨le_rfl,hmono (Nat.le_succ (j+1))⟩⟩,
        hcover i j ⟨hs,⟨hj,le_rfl⟩⟩⟩
    have hV := hcompat (cell (i+1) j) (cell i j) _ _ hVpath
    have hH := hcompat (cell i (j+1)) (cell i j) _ _ hHpath
    simp only [rootCoverVertical,rootCoverHorizontal]
    rw [hV,hH]
    exact rootEndpointTransport_cell (psi (cell i j)) (F (cell i j))
      (f (t i,t j)) (f (t (i+1),t j))
      (f (t i,t (j+1))) (f (t (i+1),t (j+1))) v
  apply rootGrid_fixedEndpoints (rootCoverHorizontal f t cell psi F)
    (rootCoverVertical f t cell psi F) hcell N N
  · intro j v
    simp only [rootCoverVertical,hzero,hleft]
    exact rootEndpointTransport_refl _ _ _ v
  · intro j v
    simp only [rootCoverVertical,hend,hright]
    exact rootEndpointTransport_refl _ _ _ v

#print axioms exists_rootEndpointCoverGrid
#print axioms rootEndpointCoverGrid_fixedEnds
end KnotHolonomy.ContractRevision20261031.FixedRootEndpointHomotopyGrid
end
