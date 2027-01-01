import KnotHolonomy.ContractRevision20261114.SmoothScalarEndpointGrid075
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Connected.PathConnected

/-!
Real scalar path subdivision, independent of weak fields and exponentials.
Two arbitrary adapted monotone partitions are compared by their min-grid:
each nontrivial cell is their actual interval intersection, and the genuine
continuous subpath in that intersection supplies the shared increment.
This is a common-refinement calculation without assuming whole overlaps
connected. Generic compatibility is a lemma input; the actual S instance
must derive it from its smooth phase patches. SOURCE_ONLY/UNBUILT.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function
open scoped Topology unitInterval BigOperators

namespace KnotHolonomy.ContractRevision20261114.ScalarPathSubdivision075
open SmoothScalarEndpointGrid075

universe u v
variable {X : Type u} [TopologicalSpace X] {J : Type v}

theorem exists_scalarPathCoverSubdivision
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

def scalarSubdivisionSum (gamma : I → X) (t : ℕ → I) (chart : ℕ → J)
    (psi : J → X → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, (psi (chart i) (gamma (t (i+1)))-psi (chart i) (gamma (t i)))

private theorem scalar_min_cell
    (a b c d : I) (hab : a ≤ b) (hcd : c ≤ d) (F G : I → ℝ)
    (hcompat : ∀ x ∈ Icc a b ∩ Icc c d, ∀ y ∈ Icc a b ∩ Icc c d, x ≤ y →
      F y-F x = G y-G x) :
    (F (min b c)-F (min a c))+(G (min b d)-G (min b c)) =
      (G (min a d)-G (min a c))+(F (min b d)-F (min a d)) := by
  by_cases hbc : b ≤ c
  · have hac := hab.trans hbc
    have hbd := hbc.trans hcd
    have had := hac.trans hcd
    simp only [min_eq_left hbc,min_eq_left hac,min_eq_left hbd,min_eq_left had]
    ring
  by_cases hda : d ≤ a
  · have hca := hcd.trans hda
    have hcb := hca.trans hab
    have hdb := hda.trans hab
    simp only [min_eq_right hcb,min_eq_right hca,min_eq_right hdb,min_eq_right hda]
    ring
  have hcb : c ≤ b := le_of_lt (lt_of_not_ge hbc)
  have had : a ≤ d := le_of_lt (lt_of_not_ge hda)
  rcases le_total a c with hac | hca
  · rcases le_total b d with hbd | hdb
    · have h := hcompat c ⟨⟨hac,hcb⟩,⟨le_rfl,hcd⟩⟩
        b ⟨⟨hab,le_rfl⟩,⟨hcb,hbd⟩⟩ hcb
      simp only [min_eq_right hcb,min_eq_left had,min_eq_left hac,min_eq_left hbd]
      linarith
    · have h := hcompat c ⟨⟨hac,hcb⟩,⟨le_rfl,hcd⟩⟩
        d ⟨⟨had,hdb⟩,⟨hcd,le_rfl⟩⟩ hcd
      simp only [min_eq_right hcb,min_eq_left had,min_eq_left hac,min_eq_right hdb]
      linarith
  · rcases le_total b d with hbd | hdb
    · have h := hcompat a ⟨⟨le_rfl,hab⟩,⟨hca,had⟩⟩
        b ⟨⟨hab,le_rfl⟩,⟨hcb,hbd⟩⟩ hab
      simp only [min_eq_right hcb,min_eq_left had,min_eq_right hca,min_eq_left hbd]
      linarith
    · have h := hcompat a ⟨⟨le_rfl,hab⟩,⟨hca,had⟩⟩
        d ⟨⟨had,hdb⟩,⟨hcd,le_rfl⟩⟩ had
      simp only [min_eq_right hcb,min_eq_left had,min_eq_right hca,min_eq_right hdb]
      linarith

/-- Arbitrary adapted partitions, patch labels and their degeneracies
produce exactly the same real sum. The min-grid is the common refinement. -/
theorem scalarSubdivisionSum_independent
    (gamma : I → X) (hgamma : Continuous gamma) (U : J → Set X)
    (psi : J → X → ℝ)
    (hcompat : ∀ a b x y, JoinedIn (U a ∩ U b) x y →
      psi a y-psi a x = psi b y-psi b x)
    (t : ℕ → I) (ht0 : t 0 = 0) (ht : Monotone t)
    (N : ℕ) (htN : t N = 1) (A : ℕ → J)
    (hA : ∀ i < N, MapsTo gamma (Icc (t i) (t (i+1))) (U (A i)))
    (s : ℕ → I) (hs0 : s 0 = 0) (hs : Monotone s)
    (M : ℕ) (hsM : s M = 1) (B : ℕ → J)
    (hB : ∀ j < M, MapsTo gamma (Icc (s j) (s (j+1))) (U (B j))) :
    scalarSubdivisionSum gamma t A psi N = scalarSubdivisionSum gamma s B psi M := by
  let H : ℕ → ℕ → ℝ := fun i j =>
    psi (A i) (gamma (min (t (i+1)) (s j)))-psi (A i) (gamma (min (t i) (s j)))
  let V : ℕ → ℕ → ℝ := fun i j =>
    psi (B j) (gamma (min (t i) (s (j+1))))-psi (B j) (gamma (min (t i) (s j)))
  have hcell : ∀ i < N, ∀ j < M, H i j+V (i+1) j = V i j+H i (j+1) := by
    intro i hi j hj
    apply scalar_min_cell (t i) (t (i+1)) (s j) (s (j+1))
      (ht (Nat.le_succ i)) (hs (Nat.le_succ j))
      (fun z => psi (A i) (gamma z)) (fun z => psi (B j) (gamma z))
    intro x hx y hy hxy
    let edge : Path (gamma x) (gamma y) :=
      { toFun r := gamma (Icc.convexComb x y r)
        continuous_toFun := hgamma.comp (Icc.continuous_convexComb _ _)
        source' := by simp
        target' := by simp }
    apply hcompat (A i) (B j) (gamma x) (gamma y)
    refine ⟨edge,?_⟩
    intro r
    have hl : x ≤ Icc.convexComb x y r := Icc.le_convexComb hxy r
    have hr : Icc.convexComb x y r ≤ y := Icc.convexComb_le hxy r
    exact ⟨hA i hi ⟨hx.1.1.trans hl,hr.trans hy.1.2⟩,
      hB j hj ⟨hx.2.1.trans hl,hr.trans hy.2.2⟩⟩
  have hmin1 (x : I) : min x 1 = x := min_eq_left x.property.2
  have hmin0 (x : I) : min x 0 = 0 := min_eq_right x.property.1
  have hmin1l (x : I) : min 1 x = x := min_eq_right x.property.2
  have hmin0l (x : I) : min 0 x = 0 := min_eq_left x.property.1
  have hboundary := scalarGrid_boundary H V N M hcell
  simpa [H,V,scalarSubdivisionSum,ht0,htN,hs0,hsM,hmin1,hmin0,hmin1l,hmin0l]
    using hboundary

end KnotHolonomy.ContractRevision20261114.ScalarPathSubdivision075
end
