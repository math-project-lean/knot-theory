import KnotHolonomy.ContractRevision20261114.ScalarPathSubdivision075

/-!
The real scalar transport value is selected from its unique adapted
partition sum. It is not a coefficient character or parallel holonomy.
All choices of mesh and chart labels give that same real number by the
actual shared-edge calculation of ScalarPathSubdivision075. This generic
interface is instantiated only with internally supplied actual phases.
SOURCE_ONLY/UNBUILT; no weak eta or legacy phase representation imported.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function
open scoped Topology unitInterval BigOperators

namespace KnotHolonomy.ContractRevision20261114.ScalarPathValue075
open ScalarPathSubdivision075

universe u v
variable {X : Type u} [TopologicalSpace X] {J : Type v}

/-- Existence and uniqueness of the common real subdivision sum. The
cover and compatibility are generic lemma data, not new SOURCE fields. -/
theorem exists_unique_scalarPathValue
    (U : J → Set X) (hU : ∀ j, IsOpen (U j)) (hcover : ∀ x, ∃ j, x ∈ U j)
    (psi : J → X → ℝ)
    (hcompat : ∀ a b x y, JoinedIn (U a ∩ U b) x y →
      psi a y-psi a x = psi b y-psi b x)
    (gamma : I → X) (hgamma : Continuous gamma) :
    ∃! value : ℝ, ∀ (t : ℕ → I), t 0 = 0 → Monotone t →
      ∀ N : ℕ, t N = 1 → ∀ chart : ℕ → J,
        (∀ i < N, MapsTo gamma (Icc (t i) (t (i+1))) (U (chart i))) →
        scalarSubdivisionSum gamma t chart psi N = value := by
  obtain ⟨t,ht0,ht,N,htN,chart,hchart⟩ :=
    exists_scalarPathCoverSubdivision gamma hgamma U hU (fun s => hcover (gamma s))
  refine ⟨scalarSubdivisionSum gamma t chart psi N,?_,?_⟩
  · intro s hs0 hs M hsM B hB
    exact scalarSubdivisionSum_independent gamma hgamma U psi hcompat
      s hs0 hs M hsM B hB t ht0 ht N htN chart hchart
  · intro value hvalue
    exact (hvalue t ht0 ht N htN chart hchart).symm

noncomputable def scalarPathValue
    (U : J → Set X) (hU : ∀ j, IsOpen (U j)) (hcover : ∀ x, ∃ j, x ∈ U j)
    (psi : J → X → ℝ)
    (hcompat : ∀ a b x y, JoinedIn (U a ∩ U b) x y →
      psi a y-psi a x = psi b y-psi b x)
    (gamma : I → X) (hgamma : Continuous gamma) : ℝ :=
  (exists_unique_scalarPathValue U hU hcover psi hcompat gamma hgamma).choose

/-- Readback against any genuine adapted partition, not a selected one. -/
theorem scalarPathValue_eq_sum
    (U : J → Set X) (hU : ∀ j, IsOpen (U j)) (hcover : ∀ x, ∃ j, x ∈ U j)
    (psi : J → X → ℝ)
    (hcompat : ∀ a b x y, JoinedIn (U a ∩ U b) x y →
      psi a y-psi a x = psi b y-psi b x)
    (gamma : I → X) (hgamma : Continuous gamma)
    (t : ℕ → I) (ht0 : t 0 = 0) (ht : Monotone t)
    (N : ℕ) (htN : t N = 1) (chart : ℕ → J)
    (hchart : ∀ i < N, MapsTo gamma (Icc (t i) (t (i+1))) (U (chart i))) :
    scalarPathValue U hU hcover psi hcompat gamma hgamma =
      scalarSubdivisionSum gamma t chart psi N := by
  exact ((exists_unique_scalarPathValue U hU hcover psi hcompat gamma hgamma).choose_spec.1
    t ht0 ht N htN chart hchart).symm

/-- Constant paths have zero real transport, independently of all patch
labels and repeated points in an adapted partition. -/
theorem scalarPathValue_const
    (U : J → Set X) (hU : ∀ j, IsOpen (U j)) (hcover : ∀ x, ∃ j, x ∈ U j)
    (psi : J → X → ℝ)
    (hcompat : ∀ a b x y, JoinedIn (U a ∩ U b) x y →
      psi a y-psi a x = psi b y-psi b x)
    (x : X) :
    scalarPathValue U hU hcover psi hcompat (fun _ : I => x) continuous_const = 0 := by
  obtain ⟨t,ht0,ht,N,htN,chart,hchart⟩ :=
    exists_scalarPathCoverSubdivision (fun _ : I => x) continuous_const U hU
      (fun _ => hcover x)
  rw [scalarPathValue_eq_sum U hU hcover psi hcompat _ continuous_const
    t ht0 ht N htN chart hchart]
  simp only [scalarSubdivisionSum,sub_self,Finset.sum_const_zero]

end KnotHolonomy.ContractRevision20261114.ScalarPathValue075
end
