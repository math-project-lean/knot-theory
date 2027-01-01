import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD04RelativeCoefficientTorsion
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
variable (X : Type) [TopologicalSpace X]
theorem empty_integral_chains (n : ℕ) : Subsingleton ((integralRelativeChains (univ : Set X)).X n) := by
  let i := singularSubspaceInclusion (univ : Set X)
  let j : C(X,↥(univ : Set X)) := ⟨fun x => ⟨x,mem_univ _⟩,continuous_id.subtype_mk _⟩
  let g := integralSingularChainMap i
  let f := integralSingularChainMap j
  have gf : f ≫ g = 𝟙 _ := by
    rw [show f ≫ g = _ from (integralSingularChainMap_comp j i).symm]
    exact integralSingularChainMap_id
  have h (v : (integralRelativeChains (univ:Set X)).X n) : v = 0 := by
    obtain ⟨b,rfl⟩ := chainCokernelπ_surjective g n v
    have hgf := ConcreteCategory.congr_hom (congrArg (fun q => HomologicalComplex.Hom.f q n) gf) b
    change (g.f n).hom ((f.f n).hom b) = b at hgf
    have zero := ConcreteCategory.congr_hom (congrArg (fun q => HomologicalComplex.Hom.f q n) (cokernel.condition g)) ((f.f n).hom b)
    change ((cokernel.π g).f n).hom ((g.f n).hom ((f.f n).hom b)) = 0 at zero
    rwa [hgf] at zero
  exact ⟨fun x y => (h x).trans (h y).symm⟩
theorem empty_integral_homology (n : ℕ) : Subsingleton (integralRelativeHomology n (univ : Set X)) := by
  let S := (integralRelativeChains (univ : Set X)).sc n
  haveI : Subsingleton S.X₂ := empty_integral_chains X n
  exact (moduleHomologyClass_surjective S).subsingleton
#print axioms empty_integral_homology
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD04
