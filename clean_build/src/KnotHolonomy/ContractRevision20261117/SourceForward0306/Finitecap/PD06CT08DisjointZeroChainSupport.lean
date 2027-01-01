import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08DisjointBoundaryChains
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
open Set DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open KnotHolonomy.FullContracts20261013.ExceptionalPairing

/-- Degree-zero chains supported in disjoint actual geometric carriers cannot
cancel nontrivially. The conclusion concerns literal singular chains. -/
theorem literal_zero_chain_disjoint_support_unique {X : Type} [TopologicalSpace X]
    (A B : Set X) (hAB : Disjoint A B) (z : Chain 0 X)
    (ha : SupportedIn 0 A z) (hb : SupportedIn 0 B z) : z = 0 := by
  change z ∈ LinearMap.range ((integralSingularChainMap (singularSubspaceInclusion A)).f 0).hom at ha
  change z ∈ LinearMap.range ((integralSingularChainMap (singularSubspaceInclusion B)).f 0).hom at hb
  rw [← integralSingularChainsIn_eq_range,integralSingularChainsIn_mem_iff] at ha hb
  apply (integralSingularChainRepr 0 X).injective
  ext σ
  rw [map_zero,Finsupp.zero_apply]
  by_contra hn
  let p : Convexity.StdSimplex ℝ (Fin (0+1)) :=
    ⟨Finsupp.single 0 1, by intro i; fin_cases i; simp, by simp⟩
  exact Set.disjoint_left.mp hAB (ha σ hn ⟨p,rfl⟩) (hb σ hn ⟨p,rfl⟩)

#print axioms literal_zero_chain_disjoint_support_unique
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
