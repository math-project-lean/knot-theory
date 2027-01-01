import KnotHolonomy.ContractRevision20261031.FixedRootEndpointGrid
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Connected.PathConnected

/-!
The needed one-chart direction of common-refinement independence.
Any admissible finite subdivision of a genuine continuous path contained
in one patch gives the same original endpoint transport, even when its
individual subsegments use different overlapping patches. The subsegment
paths are constructed internally by convex combination; their chart
changes use the already derived JoinedIn compatibility.

This is not an assumption of arbitrary global subdivision independence.
It supplies precisely the block-collapse step used on a common refinement.
SOURCE_ONLY until native and recursive-axiom validation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function
open scoped Topology unitInterval

namespace KnotHolonomy.ContractRevision20261031.FixedRootPathSubdivision
open FixedRootEndpointTransport FixedRootEndpointGrid

universe u v
variable {X : Type u} [TopologicalSpace X] {J : Type v}

theorem exists_rootPathCoverSubdivision
    (gamma : I → X) (hgamma : Continuous gamma) (U : J → Set X)
    (hU : ∀ j, IsOpen (U j)) (hcover : ∀ s, ∃ j, gamma s ∈ U j) :
    ∃ t : ℕ → I, t 0 = 0 ∧ Monotone t ∧
      ∃ N : ℕ, t N = 1 ∧ ∃ chart : ℕ → J,
        ∀ i < N, MapsTo gamma (Icc (t i) (t (i+1))) (U (chart i)) := by
  obtain ⟨t,hzero,hmono,⟨N,hend⟩,hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun j => gamma ⁻¹' U j) (fun j => (hU j).preimage hgamma)
      (fun s _ => mem_iUnion.mpr (hcover s))
  choose chart hsub using hsub
  exact ⟨t,hzero,hmono,N,hend N le_rfl,chart,fun i _ => hsub i⟩

def rootSubdivisionTransport (gamma : I → X) (t : ℕ → I) (chart : ℕ → J)
    (psi : J → X → ℝ) (F : J → Fin 3 → X → ℝ) (N : ℕ) :
    (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  rootGridRow (fun i _ => rootEndpointTransport (psi (chart i)) (F (chart i))
    (gamma (t i)) (gamma (t (i+1)))) 0 N

/-- Refinement plus patch changes inside one original patch. Only the
finitely many subsegment-cover conditions with i<N are required. -/
theorem rootSubdivisionTransport_eq_oneChart
    (gamma : I → X) (hgamma : Continuous gamma) (U : J → Set X)
    (psi : J → X → ℝ) (F : J → Fin 3 → X → ℝ)
    (hcompat : ∀ i j x y, JoinedIn (U i ∩ U j) x y →
      rootEndpointTransport (psi i) (F i) x y = rootEndpointTransport (psi j) (F j) x y)
    (j0 : J) (hcoarse : ∀ s, gamma s ∈ U j0)
    (t : ℕ → I) (hzero : t 0 = 0) (hmono : Monotone t)
    (N : ℕ) (hend : t N = 1) (chart : ℕ → J)
    (hcover : ∀ i < N, MapsTo gamma (Icc (t i) (t (i+1))) (U (chart i))) :
    rootSubdivisionTransport gamma t chart psi F N =
      rootEndpointTransport (psi j0) (F j0) (gamma 0) (gamma 1) := by
  have hedge (i : ℕ) (hi : i < N) :
      rootEndpointTransport (psi (chart i)) (F (chart i))
          (gamma (t i)) (gamma (t (i+1))) =
        rootEndpointTransport (psi j0) (F j0)
          (gamma (t i)) (gamma (t (i+1))) := by
    let edge : Path (gamma (t i)) (gamma (t (i+1))) :=
      { toFun s := gamma (Icc.convexComb (t i) (t (i+1)) s)
        continuous_toFun := hgamma.comp (Icc.continuous_convexComb _ _)
        source' := by simp
        target' := by simp }
    apply hcompat (chart i) j0
    refine ⟨edge,?_⟩
    intro s
    have ht : t i ≤ t (i+1) := hmono (Nat.le_succ i)
    exact ⟨hcover i hi ⟨Icc.le_convexComb ht s,Icc.convexComb_le ht s⟩,
      hcoarse (Icc.convexComb (t i) (t (i+1)) s)⟩
  have hcollapse : ∀ n, n ≤ N → ∀ v : Fin 3 → ℝ,
      rootSubdivisionTransport gamma t chart psi F n v =
        rootEndpointTransport (psi j0) (F j0) (gamma (t 0)) (gamma (t n)) v := by
    intro n
    induction n with
    | zero =>
      intro hn v
      exact (rootEndpointTransport_refl _ _ _ v).symm
    | succ n ih =>
      intro hn v
      change rootEndpointTransport (psi (chart n)) (F (chart n))
          (gamma (t n)) (gamma (t (n+1)))
          (rootSubdivisionTransport gamma t chart psi F n v) = _
      rw [hedge n (Nat.lt_of_succ_le hn),ih (Nat.le_of_succ_le hn),rootEndpointTransport_comp]
  funext v
  have h := hcollapse N le_rfl v
  simpa only [hzero,hend] using h

#print axioms exists_rootPathCoverSubdivision
#print axioms rootSubdivisionTransport_eq_oneChart
end KnotHolonomy.ContractRevision20261031.FixedRootPathSubdivision
end
