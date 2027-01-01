import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualRetainedClockHomotopy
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

def ct08PrismEndpoint (X : Type) [TopologicalSpace X] (s : unitInterval) : C(X,unitInterval × X) :=
  ⟨fun x => (s,x),continuous_const.prodMk continuous_id⟩

/-- Exact integer sign for the actual native prism on any literal closed
one-chain, not only for a parametrized generator or a homology class. -/
theorem actual_CT08_prism_boundary_clock_transport {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    (H : C(unitInterval × X,Y)) (b : Chain 1 X)
    (db : (integralSingularChains X).d 1 0 b = 0) :
    ∃ c : Chain 2 Y, (integralSingularChains Y).d 2 1 c =
      (integralSingularChainMap (H.comp (ct08PrismEndpoint X 1))).f 1 b -
      (integralSingularChainMap (H.comp (ct08PrismEndpoint X 0))).f 1 b := by
  let p := actualOriginalIntervalPrism X 1 b
  let Q := integralSingularChainMap H
  refine ⟨Q.f 2 p,?_⟩
  have h := actualOriginalIntervalPrism_boundary X 0 b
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

#print axioms actual_CT08_prism_boundary_clock_transport
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
