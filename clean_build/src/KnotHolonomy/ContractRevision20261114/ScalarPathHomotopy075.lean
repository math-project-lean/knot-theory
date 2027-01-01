import KnotHolonomy.ContractRevision20261114.ScalarPathValue075
import KnotHolonomy.ContractRevision20261114.SmoothScalarOpenCoverGrid075
import Mathlib.Topology.Homotopy.Path

/-!
A genuine endpoint-relative continuous path homotopy preserves the real
scalar value. Its own compact image supplies the mesh and every cell.
Shared-edge compatibility is used only along actual continuous edges.
The generic cover-grid kernel is the same one consumed by actual source111;
no entire-overlap connectedness or SOURCE grid assumption is introduced.
SOURCE_ONLY/UNBUILT. Real line-integral comparison is deliberately separate.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function
open scoped Topology unitInterval BigOperators

namespace KnotHolonomy.ContractRevision20261114.ScalarPathHomotopy075
open ScalarPathSubdivision075 ScalarPathValue075 SmoothScalarOpenCoverGrid075

universe u v
variable {X : Type u} [TopologicalSpace X] {J : Type v}

/-- Invariance on the actual endpoint-relative Path.Homotopy relation. -/
theorem scalarPathValue_homotopy
    (U : J → Set X) (hU : ∀ j, IsOpen (U j)) (hcover : ∀ x, ∃ j, x ∈ U j)
    (psi : J → X → ℝ)
    (hcompat : ∀ a b x y, JoinedIn (U a ∩ U b) x y →
      psi a y-psi a x = psi b y-psi b x)
    {x y : X} (p q : Path x y) (H : Path.Homotopy p q) :
    scalarPathValue U hU hcover psi hcompat p p.continuous =
      scalarPathValue U hU hcover psi hcompat q q.continuous := by
  let f : I × I → X := fun z => H (z.2,z.1)
  have hf : Continuous f := H.toHomotopy.continuous.comp continuous_swap
  obtain ⟨t,ht0,ht,N,htN,cell,hcell⟩ :=
    exists_scalarOpenCoverGrid f hf U hU (fun z => hcover (f z))
  have hboundary := scalarOpenCoverGrid_fixedEnds f hf U psi hcompat t ht0 ht N htN cell hcell
    (by intro s; simp only [f,Path.Homotopy.source])
    (by intro s; simp only [f,Path.Homotopy.target])
  have hpread (s : I) : f (s,t 0) = p s := by
    change H (t 0,s) = p s
    rw [ht0,H.apply_zero]
    rfl
  have hqread (s : I) : f (s,t N) = q s := by
    change H (t N,s) = q s
    rw [htN,H.apply_one]
    rfl
  have hpcover : ∀ i < N, MapsTo p (Icc (t i) (t (i+1))) (U (cell i 0)) := by
    intro i hi s hs
    have hmem : (s,t 0) ∈ Icc (t i) (t (i+1)) ×ˢ Icc (t 0) (t (0+1)) :=
      ⟨hs,⟨le_rfl,ht (Nat.le_succ 0)⟩⟩
    have h : f (s,t 0) ∈ U (cell i 0) := hcell i 0 hmem
    rw [hpread] at h
    exact h
  have hqcover : ∀ i < N, MapsTo q (Icc (t i) (t (i+1))) (U (cell i N)) := by
    intro i hi s hs
    have hmem : (s,t N) ∈ Icc (t i) (t (i+1)) ×ˢ Icc (t N) (t (N+1)) :=
      ⟨hs,⟨le_rfl,ht (Nat.le_succ N)⟩⟩
    have h : f (s,t N) ∈ U (cell i N) := hcell i N hmem
    rw [hqread] at h
    exact h
  rw [scalarPathValue_eq_sum U hU hcover psi hcompat p p.continuous
    t ht0 ht N htN (fun i => cell i 0) hpcover,
    scalarPathValue_eq_sum U hU hcover psi hcompat q q.continuous
    t ht0 ht N htN (fun i => cell i N) hqcover]
  simpa only [scalarSubdivisionSum,scalarCoverHorizontal,hpread,hqread] using hboundary.symm

end KnotHolonomy.ContractRevision20261114.ScalarPathHomotopy075
end
