import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ActualGlobalBoundaryLocalizes
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06RationalOutwardOnChosenStar
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.defProp false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open GC01 DG01 PD05
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
private theorem onPointOfSameCut {S G L K V H : ModuleCat ℚ}
    (δg : S ⟶ G) (lp : G ⟶ L) (inc : L ⟶ H) (restrict : S ⟶ K) (δk : K ⟶ V) (loc : V ⟶ H)
    (square : δg ≫ lp ≫ inc = restrict ≫ δk ≫ loc)
    (u : S) (v : K) (b : V) (hv : restrict.hom u=v) (hb : δk.hom v=b) :
    inc.hom (lp.hom (δg.hom u)) = loc.hom b := by
  have eq := ConcreteCategory.congr_hom square u
  exact eq.trans (congrArg loc.hom ((congrArg δk.hom hv).trans hb))
def actualCap_global_delta_readOnSameCut (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (cut : Set (doubleTop x d n hn)) (p : actualBoundary x d n hn) :=
  onPointOfSameCut _ _ _ _ _ _ (globalConnectingOnLocalCut x d n hn cut p)
#print axioms actualCap_global_delta_readOnSameCut
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
