import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08DisjointZeroChainSupport
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism

private theorem included_chain_injective {X : Type} [TopologicalSpace X] (A : Set X) (k : ℕ) :
    Function.Injective (((integralSingularChainMap (singularSubspaceInclusion A)).f k).hom) := by
  let f := (integralRelativeChainSequence A).f
  letI : Mono f := (integralRelativeChainSequence_shortExact A).mono_f
  exact (ModuleCat.mono_iff_injective (f.f k)).mp (by infer_instance)

private theorem included_chain_boundary {X : Type} [TopologicalSpace X]
    (A : Set X) (b : Chain 1 A) :
    (integralSingularChains X).d 1 0 ((integralSingularChainMap (singularSubspaceInclusion A)).f 1 b) =
    (integralSingularChainMap (singularSubspaceInclusion A)).f 0 ((integralSingularChains A).d 1 0 b) :=
  ConcreteCategory.congr_hom ((integralSingularChainMap (singularSubspaceInclusion A)).comm 1 0) b

/-- The given original source cycle has two individually closed literal
intrinsic-end chains. No angular or physical seam substitution is made. -/
theorem original_source_boundary_exact_two_end_cycles {K : Representative} (d : ImmersedDisk K)
    (z : Chain 2 (PuncturedSource d)) (orig : SourceFundamentalCycle d z) :
    let D := OriginalAnnulusIntrinsicBoundary d
    let Z := originalAnnulusBoundaryZeroEnd d
    let O := originalAnnulusBoundaryOneEnd d
    let j := singularSubspaceInclusion D
    ∃ b₀ : Chain 1 Z, ∃ b₁ : Chain 1 O,
      (integralSingularChains Z).d 1 0 b₀ = 0 ∧ (integralSingularChains O).d 1 0 b₁ = 0 ∧
      (integralSingularChainMap (j.comp (singularSubspaceInclusion Z))).f 1 b₀ +
      (integralSingularChainMap (j.comp (singularSubspaceInclusion O))).f 1 b₁ =
        (integralSingularChains (PuncturedSource d)).d 2 1 z := by
  dsimp only
  let X := PuncturedSource d
  let D := OriginalAnnulusIntrinsicBoundary d
  let Z := originalAnnulusBoundaryZeroEnd d
  let O := originalAnnulusBoundaryOneEnd d
  let j := singularSubspaceInclusion D
  let h := integralSingularChainMap j
  let m := integralSingularChainMap (singularSubspaceInclusion Z)
  let n := integralSingularChainMap (singularSubspaceInclusion O)
  obtain ⟨b₀,b₁,hs⟩ := original_source_boundary_exact_two_end_chains d z orig
  have ec (A : Set D) (b : Chain 1 A) :
      (integralSingularChainMap (j.comp (singularSubspaceInclusion A))).f 1 b =
        h.f 1 ((integralSingularChainMap (singularSubspaceInclusion A)).f 1 b) :=
    ConcreteCategory.congr_hom
      (congrArg (fun k => HomologicalComplex.Hom.f k 1)
        (integralSingularChainMap_comp (singularSubspaceInclusion A) j)) b
  have both : h.f 1 (m.f 1 b₀ + n.f 1 b₁) = (integralSingularChains X).d 2 1 z := by
    change (h.f 1).hom _ = _
    rw [map_add,←ec Z b₀,← ec O b₁]
    exact hs
  let u := (integralSingularChains Z).d 1 0 b₀
  let v := (integralSingularChains O).d 1 0 b₁
  have twice : (integralSingularChains X).d 1 0 ((integralSingularChains X).d 2 1 z) = 0 :=
    ConcreteCategory.congr_hom ((integralSingularChains X).d_comp_d 2 1 0) z
  have zero : m.f 0 u + n.f 0 v = 0 := by
    apply included_chain_injective D 0
    change (h.f 0).hom (m.f 0 u + n.f 0 v) = (h.f 0).hom 0
    rw [map_zero]
    have e : (integralSingularChains D).d 1 0 (m.f 1 b₀ + n.f 1 b₁) =
        m.f 0 u + n.f 0 v := by
      change ((integralSingularChains D).d 1 0).hom _ = _
      rw [map_add]
      exact congrArg₂ (· + ·) (included_chain_boundary Z b₀) (included_chain_boundary O b₁)
    rw [←e,← included_chain_boundary D,both]
    exact twice
  have hz : m.f 0 u = 0 := by
    have eq : m.f 0 u = n.f 0 (-v) := by
      change _ = (n.f 0).hom _
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left zero
    exact literal_zero_chain_disjoint_support_unique Z O (originalAnnulusBoundary_endPartition d).2.2.1
      (m.f 0 u) ⟨u,rfl⟩ ⟨-v,eq.symm⟩
  have ho : n.f 0 v = 0 := by simpa only [hz,zero_add] using zero
  refine ⟨b₀,b₁,?_,?_,hs⟩
  · apply included_chain_injective Z 0
    exact hz.trans (map_zero (m.f 0).hom).symm
  · apply included_chain_injective O 0
    exact ho.trans (map_zero (n.f 0).hom).symm

#print axioms original_source_boundary_exact_two_end_cycles
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
