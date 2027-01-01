import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08DisjointZeroChainSupport
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open KnotHolonomy.FullContracts20261013.ExceptionalPairing

private theorem ct08_inc_chain_zero_inj {X : Type} [TopologicalSpace X] (A : Set X) :
    Injective (((integralSingularChainMap (singularSubspaceInclusion A)).f 0).hom) := by
  let f := (integralRelativeChainSequence A).f
  letI : Mono f := (integralRelativeChainSequence_shortExact A).mono_f
  exact (ModuleCat.mono_iff_injective (f.f 0)).mp inferInstance

private theorem ct08_degree1_full_support {X : Type} [TopologicalSpace X] (z : Chain 1 X) :
    SupportedIn 1 univ z := by
  let j : C(X,↥(univ : Set X)) := ⟨fun p => ⟨p,mem_univ _⟩,continuous_id.subtype_mk _⟩
  let i := singularSubspaceInclusion (univ : Set X)
  have e : i.comp j = ContinuousMap.id X := by apply ContinuousMap.ext; intro p; rfl
  refine ⟨(integralSingularChainMap j).f 1 z,?_⟩
  have d := ConcreteCategory.congr_hom
    (congrArg (fun k => HomologicalComplex.Hom.f k 1) (integralSingularChainMap_comp j i)) z
  rw [e,integralSingularChainMap_id] at d
  exact d.symm

/-- Literal integer singular 1-cycles split as individually closed
cycles on disjoint open pieces, using actual simplex supports. -/
theorem ct08_integral_cycle_split_disjoint_cover {X : Type} [TopologicalSpace X]
    (A B : Set X) (ao : IsOpen A) (bo : IsOpen B) (sep : Disjoint A B) (cov : A ∪ B = univ)
    (z : Chain 1 X) (hz : (integralSingularChains X).d 1 0 z = 0) :
    ∃ a : Chain 1 A, ∃ b : Chain 1 B,
      (integralSingularChains A).d 1 0 a = 0 ∧ (integralSingularChains B).d 1 0 b = 0 ∧
      ((integralSingularChainMap (singularSubspaceInclusion A)).f 1).hom a +
      ((integralSingularChainMap (singularSubspaceInclusion B)).f 1).hom b = z := by
  have supp : SupportedIn 1 (A ∪ B) z := by
    rw [cov]
    exact ct08_degree1_full_support z
  obtain ⟨a,b,ab⟩ := literal_integral_chain_split_two_open_seams 1 A B ao bo sep z supp
  let u := (integralSingularChains A).d 1 0 a
  let v := (integralSingularChains B).d 1 0 b
  let m := integralSingularChainMap (singularSubspaceInclusion A)
  let n := integralSingularChainMap (singularSubspaceInclusion B)
  have ga := ConcreteCategory.congr_hom (m.comm 1 0) a
  have gb := ConcreteCategory.congr_hom (n.comm 1 0) b
  change (integralSingularChains X).d 1 0 ((m.f 1).hom a) = (m.f 0).hom u at ga
  change (integralSingularChains X).d 1 0 ((n.f 1).hom b) = (n.f 0).hom v at gb
  have zero := congrArg ((integralSingularChains X).d 1 0).hom ab
  rw [map_add,ga,gb] at zero
  have pair : (m.f 0).hom u + (n.f 0).hom v = 0 := zero.trans hz
  have zA : (m.f 0).hom u = 0 := by
    have e : (m.f 0).hom u = (n.f 0).hom (-v) := by
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left pair
    exact literal_zero_chain_disjoint_support_unique A B sep ((m.f 0).hom u) ⟨u,rfl⟩ ⟨-v,e.symm⟩
  have zB : (n.f 0).hom v = 0 := by simpa only [zA,zero_add] using pair
  refine ⟨a,b,?_,?_,ab⟩
  · exact ct08_inc_chain_zero_inj A (zA.trans (map_zero (m.f 0).hom).symm)
  · exact ct08_inc_chain_zero_inj B (zB.trans (map_zero (n.f 0).hom).symm)

#print axioms ct08_integral_cycle_split_disjoint_cover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
