import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03ActualSigmaThreeFrameCalibrations
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD06CT08ActualThreePieceChains
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Manifold CategoryTheory
open scoped Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualCapInteriorCollar SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
open Geometry.GP01 Geometry.GP02
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
local notation "I2" => 𝓡 2
local notation "Ih" => modelWithCornersEuclideanHalfSpace 2

/-- The genuine open part of the original punctured source that maps to
the retained portion, not a new model of the punctured annulus. -/
def sigmaCT08RetainedSourceOpen : TopologicalSpace.Opens (PuncturedSource d.disk) := by
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact ⟨surfaceCore d.disk ⁻¹' (originalSurfacePortion x d G : Set (Surface d.disk)),
    (originalSurfacePortion x d G).isOpen.preimage G.surfaceCore_smooth.continuous⟩

def sigmaCT08RetainedSourceLift (p : sigmaCT08RetainedSourceOpen x d G) : originalSurfacePortion x d G :=
  ⟨surfaceCore d.disk p.val,p.property⟩

/-- The genuine original source frame pushes forward into the physical
positive Σ ray on the retained open piece. The outgoing sign is not used. -/
theorem sigmaCT08_actual_source_positive_ray (P : GP01Data x d G)
    (p : sigmaCT08RetainedSourceOpen x d G)
    (v : Fin 2 → TangentSpace (Ih) p.val) (hv : PositiveSourceFrame d.disk p.val v) :
    letI := G.surfaceCharts
    letI := originalSigmaChartedSpace x d G
    let q := sigmaCT08RetainedSourceLift x d G p
    actualSigmaRay x d G P (retainedInDivisor x d G q)
      (fun i => mfderiv (I2) (I2) (retainedInDivisor x d G) q
        (mfderiv (Ih) (I2) (surfaceCore d.disk) p.val (v i))) := by
  letI := G.surfaceCharts
  letI := originalSigmaChartedSpace x d G
  let q := sigmaCT08RetainedSourceLift x d G p
  exact (actualSigmaRetainedCalibration x d G P q _).mpr (G.surfaceOrientation_core p.val v hv)

#print axioms sigmaCT08_actual_source_positive_ray
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP03
