import KnotHolonomy.ContractRevision20261114.SmoothScalarEndpointGrid075
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Connected.PathConnected

/-!
Scalar finite-grid refinement for a genuine continuous homotopy square.
The mesh/cell labels are supplied internally from its compact open cover.
Shared-edge compatibility is used only on an actual continuous edge lying
in the intersection of the two cell patches. No whole chart intersection
is assumed connected or convex. The actual smooth-patch increment theorem
must supply this generic compatibility before the final SOURCE application.
No weak eta, phase representation or affine-potential factory is imported.
SOURCE_ONLY/UNBUILT until parent kernel/axiom validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function
open scoped Topology unitInterval BigOperators

namespace KnotHolonomy.ContractRevision20261114.SmoothScalarOpenCoverGrid075
open SmoothScalarEndpointGrid075

universe u v
variable {X : Type u} [TopologicalSpace X] {J : Type v}

/-- Pure compact-square open-cover subdivision. Horizontal parameter is
first; all patch and mesh choices are independent of any unknown field. -/
theorem exists_scalarOpenCoverGrid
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

def scalarCoverHorizontal (f : I × I → X) (t : ℕ → I) (cell : ℕ → ℕ → J)
    (psi : J → X → ℝ) (i j : ℕ) : ℝ :=
  psi (cell i j) (f (t (i+1),t j))-psi (cell i j) (f (t i,t j))

def scalarCoverVertical (f : I × I → X) (t : ℕ → I) (cell : ℕ → ℕ → J)
    (psi : J → X → ℝ) (i j : ℕ) : ℝ :=
  psi (cell i j) (f (t i,t (j+1)))-psi (cell i j) (f (t i,t j))

/-- Actual edge paths, not connectedness of an entire patch intersection,
identify the shared increments. This supplies every cell equation used
by the pure scalar telescoping theorem. -/
theorem scalarOpenCoverGrid_fixedEnds
    (f : I × I → X) (hf : Continuous f) (U : J → Set X)
    (psi : J → X → ℝ)
    (hcompat : ∀ a b x y, JoinedIn (U a ∩ U b) x y →
      psi a y-psi a x = psi b y-psi b x)
    (t : ℕ → I) (hzero : t 0 = 0) (hmono : Monotone t)
    (N : ℕ) (hend : t N = 1) (cell : ℕ → ℕ → J)
    (hcover : ∀ i j, MapsTo f
      (Icc (t i) (t (i+1)) ×ˢ Icc (t j) (t (j+1))) (U (cell i j)))
    (hleft : ∀ s : I, f (0,s) = f (0,0))
    (hright : ∀ s : I, f (1,s) = f (1,0)) :
    (∑ i ∈ Finset.range N, scalarCoverHorizontal f t cell psi i N) =
      ∑ i ∈ Finset.range N, scalarCoverHorizontal f t cell psi i 0 := by
  have hcell : ∀ i < N, ∀ j < N,
      scalarCoverHorizontal f t cell psi i j+scalarCoverVertical f t cell psi (i+1) j =
        scalarCoverVertical f t cell psi i j+scalarCoverHorizontal f t cell psi i (j+1) := by
    intro i hiN j hjN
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
    simp only [scalarCoverHorizontal,scalarCoverVertical]
    rw [hV,hH]
    exact scalarCell_flat (psi (cell i j) (f (t i,t j)))
      (psi (cell i j) (f (t (i+1),t j)))
      (psi (cell i j) (f (t i,t (j+1))))
      (psi (cell i j) (f (t (i+1),t (j+1))))
  apply scalarGrid_fixedEnds (scalarCoverHorizontal f t cell psi)
    (scalarCoverVertical f t cell psi) N N hcell
  · intro j hj
    simp only [scalarCoverVertical,hzero,hleft,sub_self]
  · intro j hj
    simp only [scalarCoverVertical,hend,hright,sub_self]

/-- Internally chosen mesh/cell cover and fixed-end scalar boundary
invariance. Only the actual locally compatible phase atlas is consumed;
cell supply and a global connected-overlap hypothesis are not inputs. -/
theorem exists_scalarOpenCoverGrid_fixedEnds
    (f : I × I → X) (hf : Continuous f) (U : J → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ z, ∃ i, f z ∈ U i)
    (psi : J → X → ℝ)
    (hcompat : ∀ a b x y, JoinedIn (U a ∩ U b) x y →
      psi a y-psi a x = psi b y-psi b x)
    (hleft : ∀ s : I, f (0,s) = f (0,0))
    (hright : ∀ s : I, f (1,s) = f (1,0)) :
    ∃ t : ℕ → I, t 0 = 0 ∧ Monotone t ∧
      ∃ N : ℕ, t N = 1 ∧ ∃ cell : ℕ → ℕ → J,
        (∀ i j, MapsTo f (Icc (t i) (t (i+1)) ×ˢ Icc (t j) (t (j+1))) (U (cell i j))) ∧
        (∑ i ∈ Finset.range N, scalarCoverHorizontal f t cell psi i N) =
          ∑ i ∈ Finset.range N, scalarCoverHorizontal f t cell psi i 0 := by
  obtain ⟨t,ht0,ht,N,htN,cell,hcell⟩ := exists_scalarOpenCoverGrid f hf U hU hcover
  exact ⟨t,ht0,ht,N,htN,cell,hcell,
    scalarOpenCoverGrid_fixedEnds f hf U psi hcompat t ht0 ht N htN cell hcell hleft hright⟩

end KnotHolonomy.ContractRevision20261114.SmoothScalarOpenCoverGrid075
end
