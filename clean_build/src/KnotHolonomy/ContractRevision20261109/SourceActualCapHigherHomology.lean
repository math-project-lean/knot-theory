import KnotHolonomy.ContractRevision20261109.SourceGraphHigherHomology
import KnotHolonomy.ContractRevision20261109.SourceActualCapHomology

/-! Actual H2 vanishing for the SAME original positive surface, actual cap
and actual radial curtain, for arbitrary abelian coefficient objects.
This is not a branched four-manifold H2/intersection computation. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicTopology
universe v u
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapHigherHomology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry
open SourceEndpointContracts SourceGraphHigherHomology SourceActualCapHomology
open SourceActualCapRadialCurtain SourceActualCurtainCoordinates SourceActualCurtainRetraction

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C)

theorem sourceGraph_homologyTwo_isZero :
    IsZero (homology R SeifertPositiveSurfaceSpine.Graph 2) :=
  graph_homologyTwo_isZero R SeifertPositiveSurfaceSpine.source
    SeifertPositiveSurfaceSpine.target SeifertPositiveSurfaceSpine.bouquetTree PUnit.unit

theorem sourceSurface_homologyTwo_isZero (x : TargetSpectralPoint) :
    IsZero (homology R (CurtainSurface x) 2) :=
  ((SeifertPositiveSurfaceSpine.surfaceGraphEquiv x.m (sourceHomologyPositive x)).singularHomologyIso
    R 2).isZero_iff.mpr (sourceGraph_homologyTwo_isZero R)

theorem sourceCap_homologyTwo_isZero (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    IsZero (homology R (ActualCapSpace x d) 2) :=
  ((sourceCapCoordinates x d).toHomotopyEquiv.singularHomologyIso R 2).isZero_iff.mp
    (sourceSurface_homologyTwo_isZero R x)

theorem sourceCurtain_homologyTwo_isZero (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    IsZero (homology R (CurtainSpace x d) 2) :=
  ((curtainSurfaceHomotopyEquiv x d).singularHomologyIso R 2).isZero_iff.mpr
    (sourceSurface_homologyTwo_isZero R x)

#print axioms sourceCap_homologyTwo_isZero
#print axioms sourceCurtain_homologyTwo_isZero
end KnotHolonomy.ContractRevision20261109.SourceActualCapHigherHomology
