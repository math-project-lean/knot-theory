import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06ActualAllCutExcision
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06BoundaryCutLocallyBoundary
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
open GC01 PD05 DG01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
local notation "B" => actualBoundary x d n hn
local notation "F" => range (inclusion (B) true)
variable (C : Set (doubleTop x d n hn))
/-- The genuine global relative connecting morphism localized at a physical boundary point
is already determined in a single cut. Neither a boundary orientation nor a class is assumed. -/
theorem globalConnectingOnLocalCut (p : B) : 
    (actualCapPair x d n hn).singularHomologyδ coeff 4 3 rfl ≫
      (supportPair ({p} : Set (B))).singularHomologyπ coeff 3 ≫
      TopPair.singularHomologyMap (cutLocalInclusion (B) ((inclusion (B) true) ⁻¹' C) p) coeff 3 =
    TopPair.singularHomologyMap (leftToSmall (firstCopyTop x d n hn) (B) C) coeff 4 ≫
      (smallLeftPair (firstCopyTop x d n hn) (B) C).singularHomologyδ coeff 4 3 rfl ≫
      (supportPair ({boundaryInCut (B) ((inclusion (B) true) ⁻¹' C) p} : Set (cutDenom (B) ((inclusion (B) true) ⁻¹' C)))).singularHomologyπ coeff 3 := by
  have dn := TopPair.singularHomologyδ_naturality coeff (leftToSmall (firstCopyTop x d n hn) (B) C) 4 3 rfl
  rw [←TopPair.singularHomologyπ_naturality,←Category.assoc,←Category.assoc]
  exact congrArg (fun a => a ≫ (supportPair ({boundaryInCut (B) ((inclusion (B) true) ⁻¹' C) p} : Set (cutDenom (B) ((inclusion (B) true) ⁻¹' C)))).singularHomologyπ coeff 3) dn
#print axioms globalConnectingOnLocalCut
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06
