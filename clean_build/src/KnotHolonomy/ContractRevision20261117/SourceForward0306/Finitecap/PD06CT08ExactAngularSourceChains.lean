import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ExactOriginalAngularSlices
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open PD06
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def ct08OriginalSourceCircleMap (side : Bool) : C(Circle,PuncturedSource d.disk) :=
  ⟨fun θ => (actual_CT08_source_end_circle x d side θ).val,
    continuous_subtype_val.comp (actual_CT08_source_end_circle x d side).continuous⟩

private theorem ct08_new_end_chain (side : Bool) (b : Chain 1 (ct08IntrinsicEndSet x d side))
    (db : (integralSingularChains (ct08IntrinsicEndSet x d side)).d 1 0 b = 0) :
    ∃ a : Chain 1 Circle, (integralSingularChains Circle).d 1 0 a = 0 ∧
      (integralSingularChainMap (ct08OriginalSourceCircleMap x d side)).f 1 a =
      (integralSingularChainMap
        ((singularSubspaceInclusion (OriginalAnnulusIntrinsicBoundary d.disk)).comp
          (singularSubspaceInclusion (ct08IntrinsicEndSet x d side)))).f 1 b := by
  let E := ct08_original_angular_end_homeo x d side
  let e : C(ct08IntrinsicEndSet x d side,Circle) := ⟨E.symm,E.symm.continuous⟩
  let q := integralSingularChainMap e
  refine ⟨q.f 1 b,?_,?_⟩
  · have h := ConcreteCategory.congr_hom (q.comm 1 0) b
    change (integralSingularChains Circle).d 1 0 (q.f 1 b) =
      (q.f 0).hom ((integralSingularChains (ct08IntrinsicEndSet x d side)).d 1 0 b) at h
    rw [h,db,map_zero]
  · let F := ct08OriginalSourceCircleMap x d side
    let j := (singularSubspaceInclusion (OriginalAnnulusIntrinsicBoundary d.disk)).comp
      (singularSubspaceInclusion (ct08IntrinsicEndSet x d side))
    have h : F.comp e = j := by
      apply ContinuousMap.ext
      intro p
      exact congrArg (fun q : ct08IntrinsicEndSet x d side => q.val.val) (E.apply_symm_apply p)
    have eq := ConcreteCategory.congr_hom
      (congrArg (fun k => HomologicalComplex.Hom.f k 1)
        (integralSingularChainMap_comp e F)) b
    rw [h] at eq
    exact eq.symm

/-- This is the actual arbitrary ORIGINAL chain, with its exact
differential in the ORIGINAL source, written using the very same
physical two boundary circles that enter completion and both caps. -/
theorem original_CT08_boundary_exact_physical_angular_cycles
    (z : Chain 2 (PuncturedSource d.disk)) (h : SourceFundamentalCycle d.disk z) :
    ∃ a₀ a₁ : Chain 1 Circle,
      (integralSingularChains Circle).d 1 0 a₀ = 0 ∧
      (integralSingularChains Circle).d 1 0 a₁ = 0 ∧
      (integralSingularChains (PuncturedSource d.disk)).d 2 1 z =
        (integralSingularChainMap (ct08OriginalSourceCircleMap x d false)).f 1 a₀ +
        (integralSingularChainMap (ct08OriginalSourceCircleMap x d true)).f 1 a₁ := by
  obtain ⟨b₀,b₁,h₀,h₁,e⟩ := original_source_boundary_exact_two_end_cycles d.disk z h
  obtain ⟨a₀,cycle₀,read₀⟩ := ct08_new_end_chain x d false b₀ h₀
  obtain ⟨a₁,cycle₁,read₁⟩ := ct08_new_end_chain x d true b₁ h₁
  exact ⟨a₀,a₁,cycle₀,cycle₁,e.symm.trans (congrArg₂ (· + ·) read₀.symm read₁.symm)⟩

#print axioms original_CT08_boundary_exact_physical_angular_cycles
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
