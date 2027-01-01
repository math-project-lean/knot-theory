import MP01ActualArchiveSphereReceiver
import SC20951AllFields
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08961
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapIntrinsicCollar
open MP01Port MP01Physical
/-- Joint actual sphere/complex-class supplier, not a generic substitute sphere. -/
theorem original_class (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)
    (w : ℝ) (hw : 0<w) (h : w<capCollarWidth x d) (j : Fin (p+1)) (i : Fin 2) :
    archiveComplexSphereValue x d p w hw h j i = actualAdjacentMembrane x d p j i :=
  archiveComplexSphereValue_actual x d p w hw h j i
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08961
