import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06GlobalOutwardReadOnSameCut
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06IdentifyOriginalGlobalHalfOnStar
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06SelectedCutSignedRationalPoint
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.defProp false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open DG01 DG01.RationalCap PD05 GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
private theorem pointOnRestrictedValue {S G L K V H : ModuleCat ℚ}
    (δg : S ⟶ G) (lp : G ⟶ L) (inc : L ⟶ H) (restrict : S ⟶ K) (δk : K ⟶ V) (loc : V ⟶ H)
    (sq : δg ≫ lp ≫ inc = restrict ≫ δk ≫ loc)
    (u : S) (v : K) (hv : restrict.hom u=v) (h : H) (read : loc.hom (δk.hom v)=h) :
    inc.hom (lp.hom (δg.hom u))=h := by
  have b := ConcreteCategory.congr_hom sq u
  exact b.trans ((congrArg (fun z => loc.hom (δk.hom z)) hv).trans read)
def originalGlobalCutPointNormalized (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (cut : Set (doubleTop x d n hn)) (p : actualBoundary x d n hn) :=
  pointOnRestrictedValue _ _ _ _ _ _ (globalConnectingOnLocalCut x d n hn cut p)
#print axioms originalGlobalCutPointNormalized
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
