import DG10C993Downstream
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R996Base
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapIntrinsicCollar
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism

theorem actual_original_pair (x:TargetSpectralPoint) (d:SourceWorkingDisk x)
 (p:ℕ) (w:ℝ) (hw:0<w) (h:w<capCollarWidth x d) : DG10C993.OriginalFamilyOutput x d p :=
 DG10.actual.actualPairs x d p w hw h

theorem actual_physical_volume (v:Fin 4→E4) :
 physicalFourVolume v=Matrix.det (fun i j:Fin 4=>(v j).ofLp i) :=
 physicalFourVolume_apply v
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R996Base
