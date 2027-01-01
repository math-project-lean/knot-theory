import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08LiteralBoundaryClockPrism
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Set DifferentialGeometry.Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalRelativePrismNaturality

/-- Exact integer sign for the actual native prism on any literal closed
one-chain, not only for a parametrized generator or a homology class. -/
theorem actual_CT08_prism_boundary_clock_with_geometric_support {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    (H : C(unitInterval × X,Y)) (b : Chain 1 X)
    (db : (integralSingularChains X).d 1 0 b = 0) :
    ∃ c : Chain 2 Y, SupportedIn 2 (range H) c ∧
      (integralSingularChains Y).d 2 1 c =
      (integralSingularChainMap (H.comp (ct08PrismEndpoint X 1))).f 1 b -
      (integralSingularChainMap (H.comp (ct08PrismEndpoint X 0))).f 1 b := by
  let p := actualOriginalIntervalPrism X 1 b
  let Q := integralSingularChainMap H
  let L : C(unitInterval × X,range H) :=
    ⟨fun q => ⟨H q,mem_range_self q⟩,H.continuous.subtype_mk _⟩
  let inc := singularSubspaceInclusion (range H)
  have fi : inc.comp L = H := rfl
  refine ⟨Q.f 2 p,⟨(integralSingularChainMap L).f 2 p,?_⟩,?_⟩
  · have k := ConcreteCategory.congr_hom (congrArg (fun m => HomologicalComplex.Hom.f m 2)
      (integralSingularChainMap_comp L inc)) p
    rw [fi] at k
    exact k.symm

  · have h := actualOriginalIntervalPrism_boundary X 0 b
    change (integralSingularChains (unitInterval × X)).d 2 1 p +
      (actualOriginalIntervalPrism X 0) ((integralSingularChains X).d 1 0 b) =
      (integralSingularChainMap (ct08PrismEndpoint X 1)).f 1 b -
      (integralSingularChainMap (ct08PrismEndpoint X 0)).f 1 b at h
    rw [db,map_zero,add_zero] at h
    have v := ConcreteCategory.congr_hom (Q.comm 2 1) p
    change (integralSingularChains Y).d 2 1 (Q.f 2 p) =
      (Q.f 1).hom ((integralSingularChains (unitInterval × X)).d 2 1 p) at v
    rw [v,h,map_sub]
    have e (s : unitInterval) :=
      ConcreteCategory.congr_hom (congrArg (fun m => HomologicalComplex.Hom.f m 1)
        (integralSingularChainMap_comp (ct08PrismEndpoint X s) H)) b
    exact congrArg₂ (· - ·) (e 1).symm (e 0).symm

#print axioms actual_CT08_prism_boundary_clock_with_geometric_support
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
