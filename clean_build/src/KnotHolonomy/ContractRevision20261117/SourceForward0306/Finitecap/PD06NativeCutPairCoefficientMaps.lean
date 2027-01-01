import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06GlobalCapEqualsSignedUpperOnCut
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open DG01 DG01.RationalCap GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local notation "B" => actualBoundary x d n hn
local notation "N" => actualSecondCopy (x:=x) (d:=d) (n:=n) (hn:=hn)
variable (T : Set (doubleTop x d n hn))
theorem actualShadowPair_sameCoefficientMap : supportToSmall (N) T = qSignedShadowMap (B) T := by
  apply TopPair.hom_ext_of_fst;rfl
theorem actualUpperPair_sameCoefficientMap : firstCopySmallCut x d n hn T = qSignedUpperMap (B) T := by
  apply TopPair.hom_ext_of_fst;rfl
#print axioms actualShadowPair_sameCoefficientMap
#print axioms actualUpperPair_sameCoefficientMap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
