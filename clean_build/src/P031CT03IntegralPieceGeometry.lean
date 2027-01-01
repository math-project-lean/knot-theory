import P031CT03PieceGeometry

noncomputable section
set_option autoImplicit false
set_option warningAsError false
open Set CategoryTheory CategoryTheory.Limits AlgebraicTopology
open DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open GP031045V2 CT01CurrentActualAmbientOpenCover
namespace P031CT03Pieces

abbrev ZCoefficient : ModuleCat ℤ := ModuleCat.of ℤ (ULift ℤ)
abbrev ZHFun (m : ℕ) : TopCat ⥤ ModuleCat ℤ :=
  (singularHomologyFunctor (ModuleCat ℤ) m).obj ZCoefficient

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)

def retainedZHiso (m : ℕ) :
    letI := actualAmbientTopology x d G
    integralSingularHomology m (GlobalBlowup d.disk) ≅
      integralSingularHomology m (ambientRetainedOpen x d G) := by
  letI := actualAmbientTopology x d G
  exact (retainedEquiv x d G).singularHomologyIso ZCoefficient m

def overlapZHiso (m : ℕ) :
    letI := actualAmbientTopology x d G
    integralSingularHomology m (UnitS3 ⊕ UnitS3) ≅
      integralSingularHomology m ↥(ambientRetainedOpen x d G ∩ ambientCapsOpen x d G) := by
  letI := actualAmbientTopology x d G
  exact (overlapEquiv x d G).singularHomologyIso ZCoefficient m

def capsZHiso (m : ℕ) :
    letI := actualAmbientTopology x d G
    integralSingularHomology m (ambientCapsOpen x d G) ≅
      integralSingularHomology m ((Metric.ball (0 : E4) 1) ⊕ (Metric.ball (0 : E4) 1)) := by
  letI := actualAmbientTopology x d G
  exact (ZHFun m).mapIso
    (TopCat.isoOfHomeo (CT01CurrentAmbientCapsOpenSDRV2.ct01CurrentCapsOpenChart x d G).symm)

theorem retainedZHfinite (m : ℕ)
    [Module.Finite ℤ (integralSingularHomology m (GlobalBlowup d.disk))] :
    letI := actualAmbientTopology x d G
    Module.Finite ℤ (integralSingularHomology m (ambientRetainedOpen x d G)) := by
  letI := actualAmbientTopology x d G
  let e := (retainedZHiso x d G m).toLinearEquiv
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

#print axioms retainedZHiso
#print axioms overlapZHiso
end P031CT03Pieces
end KnotHolonomy.ContractRevision20261117.SourceForward0306
